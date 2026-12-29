From Candidate Require Import ProofBatch0088 ProofBatch0036 ProofBatch0026 ProofBatch0054 ProofBatch0023 ProofBatch0087 ProofBatch0077 ProofBatch0142 ProofBatch0039 ProofBatch0056 ProofBatch0025 ProofBatch0047 ProofBatch0069 ProofBatch0053 ProofBatch0006 ProofBatch0034 ProofBatch0070 ProofBatch0068 ProofBatch0057 ProofBatch0051 ProofBatch0044 ProofBatch0067 ProofBatch0040 ProofBatch0011 ProofBatch0000 ProofBatch0055 ProofBatch0013 ProofBatch0012 ProofBatch0007 ProofBatch0028 ProofBatch0074 ProofBatch0076 ProofBatch0003 ProofBatch0024 ProofBatch0002 ProofBatch0035 ProofBatch0080 ProofBatch0085 ProofBatch0089 ProofBatch0093 ProofBatch0090 ProofBatch0125 ProofBatch0095 ProofBatch0052 ProofBatch0134 ProofBatch0118 ProofBatch0001 ProofBatch0065 ProofBatch0075 ProofBatch0046 ProofBatch0059 ProofBatch0020 ProofBatch0029 ProofBatch0021 ProofBatch0045 ProofBatch0086 ProofBatch0037 ProofBatch0041 ProofBatch0104 ProofBatch0103 ProofBatch0078 ProofBatch0072 ProofBatch0018 ProofBatch0063 ProofBatch0135 ProofBatch0129 ProofBatch0014 ProofBatch0022 ProofBatch0019 ProofBatch0004 ProofBatch0120 ProofBatch0058 ProofBatch0127 ProofBatch0131 ProofBatch0073 ProofBatch0032 ProofBatch0121 ProofBatch0114 ProofBatch0083 ProofBatch0108 ProofBatch0082 ProofBatch0092 ProofBatch0091 ProofBatch0101 ProofBatch0102 ProofBatch0084 ProofBatch0126 ProofBatch0066 ProofBatch0130 ProofBatch0097 ProofBatch0010 ProofBatch0124 ProofBatch0081 ProofBatch0100 ProofBatch0123 ProofBatch0133 ProofBatch0116 ProofBatch0106 ProofBatch0098 ProofBatch0128 ProofBatch0122 ProofBatch0062 ProofBatch0096 ProofBatch0111 ProofBatch0094 ProofBatch0105 ProofBatch0005 ProofBatch0136 ProofBatch0117 ProofBatch0064 ProofBatch0079 ProofBatch0119 ProofBatch0132 ProofBatch0060 ProofBatch0049 ProofBatch0099 ProofBatch0071 ProofBatch0043 ProofBatch0061 ProofBatch0038 ProofBatch0137 ProofBatch0115.
From Galette.HOL.src.list.src Require list extra.
From Galette.cakeml.pancake.semantics Require pan_commonProps panSem panProps.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require SourceSemantics Parameters SourceAllocation.
From Galette.cakeml.pancake Require panLang.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.

Module Qcvh.
Import QbJv QAN Qce QaF Qbn Qrq QbJp QbJx QK0 QzG Qb3E QGY Qcvg Qb3G Qf8 QtT QEp QacF QbJu Qcvf Qao.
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
Import Qaz Qcc Qcr QeQ QY Qan.
Open Scope N_scope.

Import alignment.
Import Qez Qb1 Qar Qe9 Qh5 Qcj Qb9 Qas QbA Qbb Qmt Qic Qbs QaW Qem Qkp Qes Qcl Qnl QkX Qaq QeR Qad QaI Qyk QaA QaQ Qkk QB1 QlP QNM Qa5 QU Qaa QQ QN QT Qaf QJ QaH QY QaO QbQ QbR Qje QdV Qbj QaR QaC QgO Qdf Qbd Qbt QcF Qdc QmQ Qd7 QiC Qb2w QcJ Qb2y QCR QTd Qab Qac QZa Qb3l QVL QiI Qb3m QFr QEP QiX QsI QdA QbG QZ Qae.
Import panLang.
Import QYg Qbg Qeu QB9 QVj Qag Qbp QZ.

Import QJ5 QiD Qb6 QcM Ql7 Qol QhF Qir QcvW Qn7 Q3X QfJ Qcq Qah QdC QbKu QqP QcL.
Import HostMemory.
Import Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.

Import Qchs QcG9 Qh4 Q1e Qaj Qcd Qd0 Qai QG.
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
Import QGY QG QT QN QU QQ QJ Qaf Qaa Qaj Qau QnS Qca Qa9 Qby Qgx Qbk Qkd QaT QbV Qao Qbv QgG QaL Qfc Qh4 QcR Q30 Qb3J QiD QgZ Qa8 QdI Qam QdW QaR QeH QfH QaA Qaq Qad QfP QbG Qar QZ QY Qab Qb1 Qbs Qaz QgE QcJ QaU Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qbb Qaq Qas QaQ QU Qad QsI Qb9 Qbt Qcj QbA.

Import Qcvc Qcvb Qchz Q30 Qb3J Qa8 Q9B QTd Qa5 Qap Qae QDn Qcvd QS7 QxU Qao Qbq Qcw Qb3f Qci0 Qb3k QaW Qbd.
Import extra.
Import Qc6 QaQ Qas QbJn QbJq Qgj QxU Qb2 Qcl QaW Qbd QcF Qbt QaH QoK Qak Qby Qah QbJr QbJo Qcve.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).



Theorem code_mark_data x z body ls rt r:
(forall b len,base b len ->owns b len) ->YH ev ->
mapped start ->reached QG.entry_call start(Yku transaction_code)x ->installed_key_address x ->
QJ.entry_call x(strlit "htab_set")(Ym2 transaction_code)body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yaf r ->P call ->P z.
Proof.
intros Sub Rec M At KeyAt En call Eval Flow Seed.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YcF x z(strlit "htab_set") (Ym2 transaction_code)body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)En Eval Flow)as[v ->].
pose proof(proj1(proj1(proj1 Seed)))as(h&os&fs&ws0&Ptr&Al&Max&Bl&Tr&FenceStart&Fit&End&Bs&Ts&_).
destruct(Yz6 x transaction_code body ls rt(proj1 Mx)En)as(-> &holder&dst&actual& (Hg&Dom&Slot&Dst&Key&Val) &Actual).
change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as<-.
refine(mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses
call z(Some false) (Build_record_table 40 52 56 8)dst actual(n2w 1)v Mx Rec Sub
ltac:(unfold YzU,tx_rows;cbn[List.In];tauto)ltac:(split;discriminate)Slot Dst Key Val Eval _ Seed).
intros R Inc Scan.
exact(proj1(Yfpc start x z _ ls rt _ bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R
(fun b len Own=>Inc b len(Sub b len Own))M At KeyAt En Eval Flow Scan)).
Qed.

Theorem address_mark_data x z field body ls rt r:
(forall b len,base b len ->owns b len) ->YH ev ->mapped x ->
(field=Qgj.Ysi \/field=block_reads) ->
(exists key,Ya x(strlit "addr")key/\Yb5 20 owns key) ->
QJ.entry_call x(strlit "htab_set")(Ym2 field)body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yaf r ->P call ->P z.
Proof.
intros Sub Rec M Cases(key&Name&Fit&Query)En call Eval Flow Seed.
assert(Post:forall R:word 64->N->Prop,(forall b len,owns b len ->R b len) ->
let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first R/\Yby s msg in
scan call ->scan z).
{ intros R Inc scan((Old&Cat) &Sep).
assert(Q:Yb5 20 R key).
{ split;[exact Fit|intros a W;destruct(Query a W)as(b&len&O&C);exists b,len;split;[now apply Inc|exact C]]. }
destruct(YfpW x z field body ls rt r bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R
(fun b len Own=>Inc b len(Sub b len Own))M Cases(ex_intro _ key(conj Name Q))En Eval Flow
(conj(conj Old Cat)Sep))as(((New&Catalog) &Ix) &_).
exact(conj(conj New Catalog)Ix). }
destruct(YcF x z(strlit "htab_set") (Ym2 field)body ls rt r(proj1 M)ltac:(vm_compute;reflexivity)En Eval Flow)as[v ->].
pose proof(proj1(proj1(proj1 Seed)))as(h&os&fs&ws0&Ptr&Al&Max&Bl&Tr&FenceStart&First&End&Bs&Ts&_).
destruct(Yz6 x field body ls rt(proj1 M)En)as(-> &holder&dst&actual&Fields&Actual).
destruct Cases as[->| ->];destruct Fields as(Hg&Dom&Slot&D&K&V).
- change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as<-.
exact(mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses
call z(Some false) (Build_record_table 8 20 24 32)dst actual(n2w 1)v M Rec Sub
ltac:(left;reflexivity)ltac:(split;discriminate)Slot D K V Eval Post Seed).
- change(FLOOKUP(globals call)(strlit "bs")=Some(ValWord holder))in Hg;rewrite Bs in Hg;injection Hg as<-.
exact(mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses
call z(Some true)YaF dst actual(n2w 1)v M Rec Sub
ltac:(apply in_or_app;right;now left)I Slot D K V Eval Post Seed).
Qed.

Theorem read_phase_query(en u a:S)q f args p ls rt tab:
mapped en ->YF en ev ->YH ev ->Yj en ev 112=Word msg ->
YrF en msg bs ->dispatch_phase msg addresses ev en owns q f u ->
(forall b len,base b len ->owns b len) ->
YxH f=true ->f<>strlit "compute_jumpdests" ->YN q f args ->
reached YaI en q u ->QJ.entry_call u f args p ls rt ->
reached p(set_locals ls(dec_clock u))(Yku tab)a ->
(tab=Qgj.Ysi \/tab=block_reads) ->
exists key,Ya a(strlit "addr")key/\Yb5 20 owns key.
Proof.
intros M A Rec Link Cells[(_&Outer)|(key&top&mid&Ext&Mark&Path&At&Word&Al&Size&_)]Sub Writer Other Here V Enter Inside Read.
- assert(Dom:memaddrs en(ev+n2w 112)%w)by(apply(Ycf en ev _ M Rec);[lia|reflexivity]).
pose proof(Yfpu en u ev msg bs q f args(proj1 M)A Dom Link Cells V Here)as Cold.
change(Yepz q=false)in Cold;unfold Y0Q in Outer;rewrite Writer,Cold in Outer.
destruct(bool_decide(f=strlit "compute_jumpdests"))eqn:J;[apply bool_decide_spec in J;contradiction|].
assert(Primary:YX6 q=true)by(destruct(YX6 q);auto;discriminate).
destruct(YfpZ en u a ev msg bs q f args p ls rt tab(proj1 M)A Dom Link Cells V Here Primary Enter Inside Read)
as(key&Named&Lo&Hi).
exists key;split;[exact Named|refine(YfpV bs key owns _ Lo Hi)].
apply Sub;left;apply Yka.
- rewrite Ext;exists key;exact(Yfq8 mid u a q f args p ls rt key top addresses tab
(proj1(path_mapped _ _ _ _ M Path))Al Size Word At Writer Mark Here Enter Inside Read).
Qed.

Theorem warm_phase_data(en u z:S)q args p ls rt o lower:
mapped en ->YH ev ->dispatch_phase msg addresses ev en owns q(strlit "warm_address")u ->
(forall b len,base b len ->owns b len) ->
YxH(strlit "warm_address")=true ->YN q(strlit "warm_address")args ->
reached YaI en q u ->QJ.entry_call u(strlit "warm_address")args p ls rt ->
let call:=set_locals ls(dec_clock u)in evaluate(p,call)=(o,z) ->Yaf o ->
lower<=clock z ->YF call ev ->P call ->
YF en ev ->P z.
Proof.
intros M Rec Phase Sub W Here V Enter call Run Flow Time Ac Seed Active.
destruct Phase as[(_&Outer)|(key&top&mid&Eq&Mark&Path&At&Name&Al&Size&Copied)].
{ exfalso;exact(Yfq9 q _ args W Outer Here eq_refl). }
unfold YMg in Mark;rewrite W in Mark;cbn in Mark.
apply orb_true_iff in Mark as[Bad|Warm].
{ destruct(Yfq7 q _ args Bad Here)as[BadF _];discriminate BadF. }
destruct(Yfq6 q _ args Warm Here)as[_ ->].
assert(Region:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
refine(proj1(Yfpl mid u z q key ev p ls rt o lower P(fun _=>False)
(proj1(path_mapped _ _ _ _ M Path))Name At Warm Enter Ac Run Flow Time Seed _(path_mapped _ _ _ _ M V)_)).
- intros s t Ms Same.
exact(depth_data_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s t Rec Region Ms
(f_equal(@globals _ _)Same) (f_equal(@memaddrs _ _)Same) (f_equal(@be _ _)Same)
(fun a _ _=>f_equal(fun m=>m a)(f_equal(@memory _ _)Same:memory t=memory s))).
- intros s t dst ret Hit Same Slot T K Val Exec Cut Old;split;[|intros a Bad;contradiction].
refine(warm_body_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses
s t dst key ret Sub Rec(path_mapped p call _ _(path_mapped _ _ _ _ M V)Hit)T K Val Exec Old _ _).
+assert(EvMid:YF mid ev).
{ unfold YF;rewrite(proj2(Yak _ _(proj1 active_writer_table)_ _ _ _(proj1 M)dispatch_keeps_ev Path));exact Active. }
exact(Yfpo mid u s q ev msg dst(proj1(path_mapped _ _ _ _ M Path))
EvMid Rec At Warm Same Copied Slot).
+rewrite Eq;split;[pose proof(w2n_lt top);lia|exact(YrN key top addresses Al Size)].
Qed.
End Storage.

End ClearArea.
End Qcvh.

Module Qcvi.
Import Qfc Qag Qnc Qda Qao.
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
Import Qaz Qcc Qcr QeQ QY Qan.
Open Scope N_scope.

Import alignment.
Import Qez Qb1 Qar Qe9 Qh5 Qcj Qb9 Qas QbA Qbb Qmt Qic Qbs QaW Qem Qkp Qes Qcl Qnl QkX Qaq QeR Qad QaI Qyk QaA QaQ Qkk QB1 QlP QNM Qa5 QU Qaa QQ QN QT Qaf QJ QaH QY QaO QbQ QbR Qje QdV Qbj QaR QaC QgO Qdf Qbd Qbt QcF Qdc QmQ Qd7 QiC Qb2w QcJ Qb2y QCR QTd Qab Qac QZa Qb3l QVL QiI Qb3m QFr QEP QiX QsI QdA QbG QZ Qae.
Import panLang.
Import QYg Qbg Qeu QB9 QVj Qag Qbp QZ.

Import QJ5 QiD Qb6 QcM Ql7 Qol QhF Qir QcvW Qn7 Q3X QfJ Qcq Qah QdC QbKu QqP QcL.
Import HostMemory.
Import Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.

Import Qchs QcG9 Qh4 Q1e Qaj Qcd Qd0 Qai QG.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import QN.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QcG7 QaV QA4 QbI Qau Qb3j Q1e QR7 Qh4 QcJ QT QG QQ QJ Qaf Qab Qad QgE Qaq Qar QaA QbG.
Open Scope N_scope.

Import SourceSemantics.
Import Qb3O Qb3N Qcw Qai Qd0 Qan QaR Qgo QcB Qf7 Qgg Qaa Qao Qbq QU Qae Qb1.
Import panProps.

Import Qb3M Qaj QiD.
Import finite_map.
Import string.
Import mlstring.
Import Qbs QCR Qb3l QdA QsI QcI Qbp.
Import panLang.
Import QgI QS7 Q8Q QNR QdP Qbw Qb3k QYg QTd Qas Qa5.
Local Opaque evaluate Yi guestAst.

Import QcG9 QYg QbKu QcGA.

Import Qcvc Qcvb QcvV Qb9I QeH Qb3L Qa8 Qf8 QbHx QaF3 Qe3 Qdk Qap Qae Q9B Qb3k QZ Qd0.
Section Witness.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).

Theorem witness_data input ctxt s0 k lower after depth en(s t:S)r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
wrapper_packet_origin start lower Yax after msg packet ->
reached QG.entry_call start Yax after ->opened_child_layout after ev ->
reached Yax after YaY depth ->Yy depth=Yy after ->
reached YaY depth YaI en ->reached YaI en after_block_read s ->
(forall b len,base b len ->owns b len) ->
w2n bs+80<=w2n arr+128 ->w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->
evaluate(after_block_read,s)=(r,t) ->YaW r ->lower<=clock t ->P s ->P t.
Proof.
intros D Init U Pa Origin Root(Rec&_&rec0&Cur&Ahead)At Same Entry Visit Sub BA AF AB BT Run Flow Cut
((Gr&Ix) & (Cold&Cache) & (Q&Link&Src&Dst)).
subst start.
pose proof(evaluate_decls_functions _ guestAst s0 D:code(set_clock k s0)=Yi)as C.
pose proof(Yn _ _ _ _ _ _ Root At)as To.
pose proof(Yn _ _ _ _ _ _ To Entry)as Dispatch.
pose proof(Yn _ _ _ _ _ _ Dispatch Visit)as Hit.
pose proof(YP _ _ C _ _ Hit)as Code.
destruct(Y2b s t r Code Run Flow)as[v ->].
pose proof(proj1 Gr)as(h&os&fs&wm&Ptr&A&Max&Bt&Tf&Fm&Mf&First&Bs&Ts&_).
pose proof Cache as(w&item&owner&bytes&_&_&_&_&Work&Place&Live0&_).
destruct Work as(Front&_&_&nib0&Nib&Early).
assert(Order:Ybc(set_clock k s0)w)by(intros z Name;rewrite Nib in Name;injection Name as<-;exact Early).
pose proof(Yn _ _ _ _ _ _ Entry Visit)as Rel.
destruct(wrapper_path_nibble input ctxt s0 k lower Yax after msg packet after_block_read s w D Origin
(Yn _ _ _ _ _ _ At Rel)Order)as(nib&Bound&Gap).
pose proof Live0 as(h0&H&_&_&_&Name& (_&Slot) &_&Room&_).
assert(Le:w2n w<=w2n bs).
{ destruct Place as(_&_&_&tab&_&_&_&_&Value&Span&_).
unfold Yj in Slot;rewrite Value in Slot;injection Slot as ->;lia. }
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;apply Yka).
pose proof(Y4q input ctxt s0 k s t lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop nib v owns
Prefix D Hit Bound ltac:(lia)ltac:(lia)ltac:(lia)U Pa Gr Run Cut)as Grt.
pose proof(proj1 Grt)as(top&_&_&_&Top&Al&Lim&_&_&_&_&_&BsT&TsT&_).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Keep:forall a,w2n w<=w2n a ->w2n a+8<=w2n h ->memory t a=memory s a).
{ intros a Low Size;apply(YjQ s t a v Code);[|exact Run].
apply(initialized_witness_word input ctxt s0 k s t h nib a lower v D Hit Ptr Max Size Bound);try assumption;lia. }
split.
- split;[exact Grt|].
refine(Yeq6 input ctxt s0 k s t lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop nib v
D Hit Bound ltac:(lia)ltac:(lia)ltac:(lia)U Pa _ ltac:(lia)BT Ix Run Cut).
exact(conj(Yd0 s bs tx msg fence first owns _ Sub(proj1 Gr))(proj2 Gr)).
- split.
+destruct(Yho after_block_read s t(w2n h)v Code eq_refl eq_refl eq_refl
(ex_intro _ h(conj Ptr(conj(N.le_refl _)Max)))Run)as(next&Hn&Grow).
unfold Yo in Top;rewrite Top in Hn;injection Hn as<-.
exact(proj2(packet_interval(set_clock k s0)s t h top bs pl rows n bo arr tx log buf msg fence first packet owns w
Ptr Top Al Grow Dom Byte(eq_trans BsT(eq_sym Bs))(eq_trans TsT(eq_sym Ts))
(Yap _ _(proj1 ws_pointer_after_init) (after_block_read,s)Code eq_refl _ _ Run)
Name Keep(proj1 Gr)Cold Cache)).
+split.
*destruct(YTC s t bs tx msg fence first owns h(proj1 Gr)Prefix Ptr Q Dom Byte(eq_trans TsT(eq_sym Ts))
(fun a Low High=>Keep a ltac:(lia)High))as(Storage&Rows).
exact(conj Storage(ex_intro _ top(conj Top(YN2 t bs tx msg fence first owns h top(proj1 Grt)Top Rows)))).
*destruct(YES _ depth C To)as(_&rec&Record&Order0).
rewrite(f_equal snd Same:globals depth=globals after),Cur in Record;injection Record as<-.
destruct(Y2H depth s _(YP _ _ C _ _ To)Order0 Rel)as(fp&sp&Fp&Sp&Range).
destruct Rec as(Lo&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(w2n h<=scratchStart)in Max.
assert(Bound0:w2n ev+280<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(Slot0:w2n(ev+n2w 112)%w=w2n ev+112)by(rewrite Yq by lia;reflexivity).
split.
-- exact(eq_trans(Yf5y input ctxt s0 k en s t v nib(ev+n2w 112)%w h sp lower D Dispatch Visit
ltac:(lia)Ptr Max Sp ltac:(lia)U Pa Cut Bound ltac:(lia)Run)Link).
-- assert(Eq:forall i,i<=168 ->Yj t msg i=Yj s msg i).
{ intros;unfold Yj;apply Keep;rewrite Yq by lia;lia. }
rewrite(Eq 16 ltac:(lia)),(Eq 32 ltac:(lia));auto.
Qed.
End Witness.

End ClearArea.
End Qcvi.

Module Qcvj.
Import Qao.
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
Import Qaz Qcc Qcr QeQ QY Qan.
Open Scope N_scope.

Import alignment.
Import Qez Qb1 Qar Qe9 Qh5 Qcj Qb9 Qas QbA Qbb Qmt Qic Qbs QaW Qem Qkp Qes Qcl Qnl QkX Qaq QeR Qad QaI Qyk QaA QaQ Qkk QB1 QlP QNM Qa5 QU Qaa QQ QN QT Qaf QJ QaH QY QaO QbQ QbR Qje QdV Qbj QaR QaC QgO Qdf Qbd Qbt QcF Qdc QmQ Qd7 QiC Qb2w QcJ Qb2y QCR QTd Qab Qac QZa Qb3l QVL QiI Qb3m QFr QEP QiX QsI QdA QbG QZ Qae.
Import panLang.
Import QYg Qbg Qeu QB9 QVj Qag Qbp QZ.

Import QJ5 QiD Qb6 QcM Ql7 Qol QhF Qir QcvW Qn7 Q3X QfJ Qcq Qah QdC QbKu QqP QcL.
Import HostMemory.
Import Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.

Import Qchs QcG9 Qh4 Q1e Qaj Qcd Qd0 Qai QG.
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
Import QGY QG QT QN QU QQ QJ Qaf Qaa Qaj Qau QnS Qca Qa9 Qby Qgx Qbk Qkd QaT QbV Qao Qbv QgG QaL Qfc Qh4 QcR Q30 Qb3J QiD QgZ Qa8 QdI Qam QdW QaR QeH QfH QaA Qaq Qad QfP QbG Qar QZ QY Qab Qb1 Qbs Qaz QgE QcJ QaU Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QaW Qbb Qaq Qas QaQ QU Qad QsI Qb9 Qbt Qcj QbA.

Import Qcvc Qcvb Qchz Q30 Qb3J Qa8 Q9B QTd Qa5 Qap Qae QDn Qcvd QS7 QxU Qao Qbq Qcw Qb3f.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).

Theorem storage_data(s t:S):
mapped s ->YH ev ->(forall b len,base b len ->owns b len) ->
w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a ->memory t a=memory s a) ->
P s ->P t.
Proof.
intros M Rec Sub Early Tx G D B W(((Tables&Cat) &Ix) &
((w&item&Gaps&Place&Live0&Journal&Group) &
(u&q&other&bytes&Region&MsgGap&Own&End&Work&Placed&L&Gap&Apart&Extra)) &
((Storage&bound&Hb&Acct) &Link&Src&Dst)).
destruct(live_cache_unique s w item u q Live0 L)as(-> & ->).
set(X:=Ymo w item bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
set(R:=fun b len=>owns b len \/X b len \/other b len).
assert(Full:Y7 s bs tx msg fence first R).
{ exact(Yid s bs tx msg fence first owns _ Tables
(Yid s bs tx msg fence first X other Group Extra)). }
pose proof Tables as(h&os&fs&wm&Ptr&A&Max&Bt&Tf&Fm&Mf&First&_&_&_&Bind&_&Gr&_).
set(key:=YE bs)in*;assert(Low:w2n bs+80<=w2n key)by(apply YlF;lia).
assert(O:owns key 64)by(apply Sub;left;left;apply active_key_region).
assert(Size:w2n key+52<=w2n arr+128)by lia.
assert(Ord:Yaj bs tx)by(split;[exact Low|change(w2n key+64<=w2n tx);lia]).
assert(Frame:registered_scan_tables t bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first R).
{ exact(YebA s t bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first R key 52 M(conj Full Cat)
(or_intror(conj eq_refl(conj eq_refl Size)))Low ltac:(lia) (or_introl O)G D B W). }
destruct Frame as(New&NewCat).
split.
- split.
+exact(conj(Yd0 t bs tx msg fence first R owns(fun _ _ O=>or_introl O)New)NewCat).
+refine(Yeq4 s t bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first _ Ix
Ord Size G D B W).
exact(conj(Yd0 s bs tx msg fence first owns _ Sub Tables)Cat).
- split.
+destruct Live0 as(h0&H&Al&Cap&From&Ready).
pose proof(eq_trans(eq_sym H)Ptr)as E;injection E as ->.
destruct Place as(lo&hi&Min&Forest).
pose proof Forest as(tab&_&_&_&_&Eq&Fit&_).
pose proof Ready as(_& (_&Slot) &_&Span&_).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
assert(Stable:Ycd t w bs).
{ exists lo,hi;split;[exact Min|].
apply(Yrg s t w bs lo hi(Yx item)Forest Eq Span);intros;apply W;left;lia. }
assert(Cache:YaC t w item).
{ exists h;split;[unfold Yo;now rewrite G|].
refine(conj Al(conj Cap(conj From _))).
refine(Yis s t h h w item Ready(N.le_refl _)ltac:(now rewrite G)D B _).
intros b len a Reg C;apply W;unfold YB in C.
destruct Reg as[(-> & ->)|Seg];[left;lia|destruct(proj1 Gap b len Seg);[left|right];lia]. }
split.
*exists w,item;exact(conj Gaps(conj Stable(conj Cache(conj Journal
(Yd0 t bs tx msg fence first R X(fun _ _ O=>or_intror(or_introl O))New))))).
*exists w,item,other,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Own(conj End(conj Work(conj Stable(conj Cache(conj Gap(conj Apart
(Yd0 t bs tx msg fence first R other(fun _ _ O=>or_intror(or_intror O))New)))))))).
+split.
*split.
-- refine(YC3 s t tx fence Storage D ltac:(now rewrite G)_);intros;apply W;right;lia.
-- exists bound;split;[unfold Yo;now rewrite G|].
apply(YUo s t tx bound Acct D B).
++unfold Yj;apply W;right;rewrite Yq by(pose proof(w2n_lt h);lia);lia.
++intros r Cell Ready b len a Seg[Lo Hi].
assert(Member:List.In Yvy tx_rows)by(unfold Yvy,tx_rows;cbn[List.In];tauto).
destruct(Ybl s tx _ fs _ Bind Member)as(xs&q&ys&Eq& (_&Field) &_).
assert(Iq:List.In q((os++fs)++wm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Gr q Iq)as(Rq&Avoid).
assert(Same:q=r).
{ apply(Ya7 s h bound q r Rq(YaQ s bound r Ready)).
change(Yj s tx 16=Word(Yx q))in Field;congruence. }
subst q;apply W;destruct(Avoid _ _ _ _ O Seg);[right|left];lia.
*assert(Eq:forall a j,w2n tx<=w2n a ->w2n a+j<dimword 64 ->Yj t a j=Yj s a j).
{ intros;unfold Yj;apply W;right;rewrite Yq by lia;lia. }
destruct Rec as(Lo&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(w2n h<=scratchStart)in Max.
assert(Bound:w2n ev+280<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
rewrite(Eq ev 112 ltac:(lia)ltac:(lia)),(Eq msg 16 ltac:(lia)ltac:(lia)),(Eq msg 32 ltac:(lia)ltac:(lia));auto.
Qed.

Definition read_set_sites lower(body:prog 64)(call:S):=
(forall u o t,reached body call after_block_read u ->evaluate(after_block_read,u)=(o,t) ->
YaW o ->lower<=clock t ->P u ->P t) /\
(forall tab xs u p loc sh o t,reached body call(Yku tab)u ->
YN(Yku tab) (strlit "htab_set")xs ->
QJ.entry_call u(strlit "htab_set")xs p loc sh ->
let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(o,t) ->Yaf o ->lower<=clock t ->P sub ->P t).

Theorem storage_data_sites input ctxt s0 k lower root after body call:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
wrapper_packet_origin start lower root after msg packet ->reached root after body call ->mapped call ->
YH ev ->(forall b len,base b len ->owns b len) ->
w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
read_set_sites lower body call ->
account_data_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses body call.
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
destruct(wrapper_path_key input ctxt s0 k lower root after msg packet q x D Origin
(Yn _ _ _ _ _ _ At Visit))as(bs0&Name&Key).
pose proof(proj1(proj1(proj1 Seed)))as(h&old&fresh&warm&Ptr&A&Max&BsEnd&TxEnd&Fence&After&Fit&Bs&_).
change(FLOOKUP(globals x)(strlit "bs")=Some(ValWord bs))in Bs;rewrite Bs in Name;injection Name as<-.
destruct(YcF x z(strlit "sk_make")args p ls rt r(proj1 M)ltac:(vm_compute;reflexivity)Enter Eval Flow)as[v ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
destruct Enter as(vs&Args&Look&Tick);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
destruct(Yjp en z(YE bs)v(proj1 M)Key ltac:(pose proof(w2n_lt tx);lia)Eval)as(G&W).
destruct(evaluate_invariants _ _ _ _ Eval)as(Dom&_&B&_).
exact(storage_data en z M Rec Sub Early Tx G Dom B W Seed).
Qed.
End Storage.

End ClearArea.
End Qcvj.

Module Qcvk.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QGY QaU Qav Qa5u QaAc QaEx Qkw Qwe QqE Qaw QJ QQ QdP QaR Qh4 QfP Qaq QnK QeH QfH Qae Qad QbA Qbb QZ QU QbX Qab Qaj QN QT QQv.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import Qcvc Qchz QcvX QiW Qf8 Qaa Qao Qak Qap QY Qbp Qbh.
Import HostMemory.
Import Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Dispatch.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).


Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).

Lemma dispatch_bitmap(en x z:S)site args body ls rt r:
mapped en ->Ygb en(ev+n2w 112)%w ->owns fence(w2n first-w2n fence) ->
reached YaI en site x ->YN site(strlit "compute_jumpdests")args ->
QJ.entry_call x(strlit "compute_jumpdests")args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yaf r ->
P call ->P z.
Proof.
intros M Order Region At Here Enter call Eval Flow((Gr&Ix) & (Cold&Cache) &Fields).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(Order _ _ At(YbqK _ _ _ Here(or_introl eq_refl)))
as((fp&sp&Fp&Sp&Range&Upper) & (h&fp0&sp0& (_&Fp0&Sp0) &_&_&Floor&_)).
rewrite Fp in Fp0;injection Fp0 as<-.
destruct(evaluate_invariants _ _ _ _ Eval)as(D&_&B&_).
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag.
destruct Enter as(vs&Args&Look&Tick);rewrite(proj1 Mx)in Look.
exfalso;exact(Ym7 6 _ bitmap_no_error _ _ _ _ Look call z ex(proj1 Mx)Eval). }
destruct(YbUv x z args body ls rt v Mx Enter Eval)as(len& -> &N&Fit).
destruct(Y2z call z len fp sp v(proj1 Mx)N Fit Fp Sp Range Eval)as(bm&_&Base&End&G&Keep).
pose proof(proj1 Gr)as(hp&os&fs&warm&Ptr&Al&Max&_).
assert(Top:Yo z hp)by(unfold Yo;rewrite G,FLOOKUP_UPDATE;exact Ptr).
assert(W:forall a,w2n a+8<=w2n hp ->a<>(msg+n2w 48)%w ->memory z a=memory call a)
by(intros;apply Keep;left;change(w2n hp<=scratchStart)in Max;lia).
split.
- refine(YGg call z bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns hp hp
Mx Gr Ix Region Ptr Top Al(conj(N.le_refl _)Max)_ D B W).
intros k[<-|[<-|[<-|[<-|[]]]]];rewrite G,FLOOKUP_UPDATE;reflexivity.
- split.
+refine(packet_cache_message_write start call z hp hp bs pl rows n bo arr tx log buf msg fence first packet 48
Ptr Top Al(conj(N.le_refl _)Max)ltac:(lia)ltac:(lia)ltac:(lia)_ _ D B W Cold Cache).
*rewrite G,FLOOKUP_UPDATE;reflexivity.
*intros k[-> | ->];rewrite G,FLOOKUP_UPDATE;reflexivity.
+refine(Yu1 call z bs tx msg fence first addresses hp hp 48 ev owns(proj1 Gr)Region
Ptr Top(N.le_refl _)ltac:(lia)ltac:(lia)ltac:(lia)D B _ W _ Fields).
*rewrite G,FLOOKUP_UPDATE;reflexivity.
*unfold Yj;apply Keep;right;lia.
Qed.
End Dispatch.

End ClearArea.
End Qcvk.

Module Qcvl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QhF Qpf Qw7 QoG QZ Qvw Qcd Qac Qb9 Qn6 QN Qaq Qas Qkj QsX Qad Qcj QcL.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst Yi.


Import QcM Ql7 Qjg QeW QaI QaR.

Import Qol Qah Qa3 QU QmW ProtectedGlobal Qaur QQ QY Qd5 Qan.
Import pan_commonProps.


Import Qchj QFF Qauu.
Import list.


Import Qchk Qchl Qbj QJ Qac Qab Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QavP QadL QadM QadK QadN QBD Qdk QaF Qai Qap Qa3 ProtectedGlobal Qah QfF QU QaB QG QQ Qab QN QT Qaf QJ Qag Qac Qaa.
Open Scope N_scope.
Local Opaque evaluate.


Import Q3X QavR QcGf.
Local Definition handler_cache_keys:=map strlit["ws";"heap_ptr";"bs";"ts"].
Lemma handler_cache_keys_ok:forallb(fun k=>call_global_check k(preserves_key k 4)YxC)handler_cache_keys=true.
Proof. vm_compute;reflexivity. Qed.

Theorem matched_cache_return(start h t:S)lower child msg rv bs arr tx fence first packet:
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start(lower+1) ->
YC QG.entry_call start(lower+1) ->
reached QG.entry_call start Yj0 h ->lower<=clock h ->
YH child ->YF h child ->Ya h(strlit "msg")msg ->Yz0 h ->
evaluate(Yj0,h)=(Some(panSem.Return rv),t) ->
process_cache_exit start h bs arr tx msg fence first packet ->
process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros M B U P At Time Fr Ev Msg Snap Run
(world&item&owns&bytes&Region&MsgGap&Owned&End&Work&Place&
(hp&Ptr&A&Cap&Low&Ready) &Gap&Apart&Tables).
destruct(YeGu start h t lower child msg rv handler_cache_keys handler_cache_keys_ok
M B U P At Time Fr Ev Msg Snap Run)as(Keys&Words).
pose proof Tables as(top&_&_&_&H&_&_&BT&TF&FM&MF&FH&_).
unfold Yo in H;rewrite Ptr in H;injection H as<-.
assert(Top:Yo t hp)by(unfold Yo;rewrite Keys by(cbn;tauto);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Keep:forall a,w2n a+8<=w2n hp ->a<>(msg+n2w 48)%w ->memory t a=memory h a).
{ intros a Bound;apply Words;change(w2n hp<=scratchStart)in Cap;lia. }
assert(Early:forall a,w2n a+8<=w2n bs ->memory t a=memory h a).
{ intros a Limit;apply Keep;[lia|intros ->;rewrite Yq in Limit by(pose proof(w2n_lt hp);lia);lia]. }
exists world,item,owns,bytes.
do 5(split;[assumption|]).
pose proof Ready as(_& (_&Slot) &_&Room&_).
destruct Place as(lo&hi&Min&Forest).
pose proof Forest as(tab&_&_&_&_&Eq&Limit&_).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
split.
- exists lo,hi;split;[exact Min|].
apply(Yrg h t world bs lo hi(Yx item)Forest Eq Room).
intros a L R;apply Early;lia.
- split.
+exists hp;refine(conj Top(conj A(conj Cap(conj Low _)))).
refine(Yis h t hp hp world item Ready(N.le_refl _) (Keys _(or_introl eq_refl))Dom Byte _).
intros b len a Reg Cell;pose proof(YkU h hp world item Low Ready b len Reg)as Fit.
unfold YB in Cell;destruct Reg as[(-> & ->)|Seg];[apply Early;lia|].
apply Keep;[lia|intros ->;rewrite Yq in Cell by(pose proof(w2n_lt hp);lia)].
specialize(MsgGap b len Seg);unfold YU in MsgGap;lia.
+split;[exact Gap|split;[exact Apart|]].
refine(Yhqt h t bs tx msg fence first owns hp hp 48 ltac:(lia)ltac:(lia)ltac:(lia)
Tables Region Ptr Top A(conj(N.le_refl _)Cap)_ Dom Byte Keep).
intros k[-> | ->];apply Keys;cbn;tauto.
Qed.

End ClearArea.
End Qcvl.

Module Qcvm.
Import QLw QtT QzG QK0 Qcvf QEp QDn Qcvh Qgj QdA Qcvi QxU Qcvj QaA Qar Qaz Qcvd Qcvk Qyh Qe3 QiW Qau Qcf QZ QcR Qcvg Qrq Qqv QyC Qce Qam Qah Qao Qcvc QnK QeH QfH QnP QJ Qbw QbZ Qjs QvT Qf8 QP8 QqP Qcvb QcvW Qcva QdC.

Import Qb7 QdD QSO QbR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qgd QY QT QbZ Qa3 Qks QU Qts Qau QbG Qbh QiC QaF Qaj QfH QQ QaL Qdk Qe3 Qv7 Qab Qai Qbn Qjs QBD Qg7 QFF QQJ Qeh QJ QaV Qac Qag QSa QzT QvV QI7 QcJ QiI QIp QnK QeH Qh4 Qcf Qfc Qaa QaR QMV QN QG QdQ Qad Qbp Qbi Qct.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import QcvY QcvT Q3X Qn7.
Import HostMemory.
Import Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QUd QVO QaU QdG Qcvl Qaq Qap.
Section Tail.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Done s:= (process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation live_child_cache:= (QcvW.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).

Lemma child_cache_same(s t:S):
owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->
mapped s ->Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->
live_child_cache s ->live_child_cache t.
Proof.
intros Owned Room Ms Eq Dom Byte((Group&Cat) &Cold&Cache).
pose proof(f_equal fst Eq:memory t=memory s)as Mem;pose proof(f_equal snd Eq:globals t=globals s)as Gl.
pose proof Group as(hp&old&fresh&warm&Ptr&Align&High&_).
assert(Fr:table_heap_frame s t hp hp).
{ constructor;[exact Ptr|unfold Yo;now rewrite Gl|exact Align|exact(conj(N.le_refl _)High)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros a Bound;now rewrite Mem]. }
split.
- refine(YgG s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp Ms
(conj Group Cat)Owned Room Fr _ _);now rewrite Gl.
- exact(packet_cache_open start s t hp hp bs pl rows n bo arr tx log buf msg fence first packet Fr ltac:(now rewrite Gl)Cold Cache).
Qed.

Lemma live_child_older:
owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->
forall x y,mapped x ->memaddrs y=memaddrs x ->be y=be x ->
(forall k,List.In k(strlit "ws"::Yq3) ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->
(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->live_child_cache x ->live_child_cache y.
Proof.
intros Owned Room x y M Dom Byte Keys Mem((Group&Cat) &Cold&Cache).
pose proof Group as(hp&old&fresh&warm&Ptr&Align&High&_).
assert(Fr:table_heap_frame x y hp hp).
{ constructor;try assumption.
- unfold Yo;rewrite Keys by(cbn;tauto);exact Ptr.
- exact(conj(N.le_refl _)High).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros a Bound;apply Mem;change(w2n hp<=scratchStart)in High;lia. }
split.
- refine(YgG x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp M
(conj Group Cat)Owned Room Fr _ _);apply Keys;cbn;tauto.
- exact(packet_cache_open start x y hp hp bs pl rows n bo arr tx log buf msg fence first packet Fr
(Keys _(or_introl eq_refl))Cold Cache).
Qed.

Lemma fields_same(s t:S)frame:
live_child_cache s ->Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->
transfer_fields s msg tx fence frame owns ->transfer_fields t msg tx fence frame owns.
Proof.
intros(_& (world&item&_&_&_&_&Group) &_).
exact(Yiri s t bs tx msg fence first frame owns _ Group
(or_introl(Yka _ _ _ _ _ _ _ _ _ _ _))).
Qed.

Definition prepared_cache_sites(post:S) (frame:word 64):=
(forall head finish out,reached prepared post driver head ->
evaluate(driver,head)=(Some(panSem.Return out),finish) ->
lower<=clock finish ->live_child_cache head ->Done finish).

Lemma live_child_frame(x y:S):
Yl y=Yl x ->live_child_cache x ->live_child_cache y.
Proof.
intros Frame(Reg&Cold&Cache).
exact(conj(Yf9 x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame Reg)
(conj(creation_cache_frame x y _ _ _ _ _ _ _ _ _ _ _ _ Frame Cold)
(process_exit_frame start x y _ _ _ _ _ _ _ Frame Cache))).
Qed.

Theorem prepared_post_return(Post:S->Prop)input ctxt s0 k post last frame:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Yb1 start lower ->YbM bs tx log bo arr floor ->
wrapper_packet_origin start lower prepared post msg packet ->
(forall z,reached prepared post(Yh guestFn_modify_state_commit)z ->Ybt z log) ->
reached QG.entry_call start prepared post ->lower<=clock last ->YF post frame ->
owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->
evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->
live_child_cache post ->transfer_fields post msg tx fence frame owns ->
(forall x y,Yl y=Yl x ->Post x ->Post y) ->
(forall head finish out,reached prepared post driver head ->
evaluate(driver,head)=(Some(panSem.Return out),finish) ->
lower<=clock finish ->live_child_cache head ->Post finish) ->Post last.
Proof.
intros D Eq U P Seeds Geo Origin JournalAt Root Cut Active Owned Room Ev(Reg&Cold&Cache)Fields PostFrame DriveSite.
destruct(Ycu _ _ _ U P)as(U' &P').
assert(M:mapped start)by(rewrite Eq;exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D))).
pose proof(Yfow input ctxt s0 k lower post last frame bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)
D)as Step.
rewrite<-Eq in Step.
destruct(Step U' P' Root Cut Active Reg Owned Room Ev)
as(launch&en&mid&rv&head&finish&out&Visit&Entry&In&InitRun&Head&Fh&Drive&T&Fend& (h&HF&Cells) &RegEn&Older&Link&Geometry&Quiet).
destruct(packet_cache_open start post launch h h bs pl rows n bo arr tx log buf msg fence first packet HF
ltac:(now rewrite(proj1 Cells))Cold Cache)as(CL&PL).
assert(Initial:live_child_cache en).
{ exact(conj RegEn(conj(creation_cache_frame launch en _ _ _ _ _ _ _ _ _ _ _ _ In CL)
(process_exit_frame start launch en _ _ _ _ _ _ _ In PL))). }
pose proof(Yn _ _ _ _ _ _ Visit Entry)as AtStart.
pose proof(Yn _ _ _ _ _ _ Visit Head)as AtHead.
assert(Time:lower<=clock mid).
{ pose proof(YaO _ _ _ _ AtStart)as A;rewrite Ev,InitRun in A;cbn[snd]in A;lia. }
apply(PostFrame finish last Fend).
apply(DriveSite head finish out AtHead Drive T).
destruct(classic(YjL en frame))as[Silent|ActiveStart].
- destruct Geometry as(EvEn&Fr&Empty&rec&Name&Low&Gap).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root AtStart))as Me.
pose proof(proj1 RegEn)as(hp&os&fs&ws0&Ptr&Align&High&_).
destruct(YeFn en mid frame rec rv hp(strlit "ws"::Yq3)
ltac:(vm_compute;reflexivity)ltac:(cbn;tauto)
Me Empty EvEn Name Fr Low Gap Silent Ptr Align High InitRun)as(Framed&K).
destruct(packet_cache_open start en mid hp hp bs pl rows n bo arr tx log buf msg fence first packet Framed
(K _(or_introl eq_refl)) (proj1(proj2 Initial)) (proj2(proj2 Initial)))as(Cm&Pm).
exact(conj(proj1(Quiet Silent))(conj(creation_cache_frame mid head _ _ _ _ _ _ _ _ _ _ _ _ Fh Cm)
(process_exit_frame start mid head _ _ _ _ _ _ _ Fh Pm))).
- apply(live_child_frame mid head Fh).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root AtStart))as Me.
pose proof Geometry as(EvEn&Fr&Empty&rec&Name&Low&Gap).
refine(Yirr live_child_cache live_child_frame(live_child_older Owned Room)
en mid frame rec rv Me Empty EvEn Name Fr Low Gap _ InitRun).
intros u z r Site Same Body Finished.
pose proof(YaO _ _ _ _ Site)as Z;rewrite InitRun,Body in Z;cbn[snd]in Z.
pose proof(live_child_frame en u Same Initial)as LiveU.
assert(ActiveU:YF u frame).
{ unfold YF;rewrite(f_equal(@globals 64 _)Same:globals u=globals en);exact EvEn. }
assert(Slot:Yj u frame 112=Yj post frame 112).
{ exact(eq_trans(f_equal(fun z=>Yj z frame 112)Same)Link). }
pose proof(transfer_fields_launch start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
post launch u h frame(conj Reg(conj Cold Cache))HF(eq_trans Same In)Slot Fields)as Inputs.
pose proof(transfer_fields_move start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
u frame lower(path_mapped _ _ _ _ Me Site)ActiveU Fr LiveU Inputs)as Reads.
assert(O:wrapper_packet_origin start lower prologue u msg packet).
{ destruct Origin as(o&ls&ret0&V&E&Ex0&C&N&Hp&Earlier).
exists o,ls,ret0;exact(conj V(conj E(conj Ex0(conj C(conj N(conj Hp
(Yn _ _ _ _ _ _ Earlier(Yn _ _ _ _ _ _ AtStart Site)))))))). }
pose proof(move_writer_from_seeds start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
input ctxt s0 k u lower D Eq U P(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ Root AtStart)Site)O
(fun z0 R=>JournalAt z0(Yn _ _ _ _ _ _ AtStart(Yn _ _ _ _ _ _ Site R)))
Geo(path_mapped _ _ _ _ Me Site)Owned Room Reads)as Move.
pose proof Geo as(BL&LB&BA&AT&ArrLo).
pose proof(dispatch_cache_writer bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
input ctxt s0 k u frame lower D)as StepDispatch.
rewrite<-Eq in StepDispatch.
pose proof(StepDispatch(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ Root AtStart)Site)
ActiveU Fr ltac:(lia)ArrLo)as Dispatch.
refine(YirS live_child_cache u z r lower _(path_mapped _ _ _ _ Me Site)
LiveU Body Finished ltac:(lia) (conj Move(conj Dispatch _))).
+intros x y Mx(Gl&Dom&Byte&Words).
refine(live_child_older Owned Room x y Mx Dom Byte _ Words).
intros;now rewrite Gl.
+assert(Tlaunch:lower<=clock launch).
{ pose proof(YaO _ _ _ _ Visit)as A;rewrite Ev in A.
destruct(evaluate(Ycg,launch))as[rr zz]eqn:E;cbn[snd]in A;pose proof(evaluate_clock _ _ _ _ E);lia. }
assert(Evx:FLOOKUP(globals launch)(strlit "ev")=Some(ValWord frame))by(rewrite<-(f_equal(@globals 64 _)In:globals en=globals launch);exact EvEn).
assert(Curx:FLOOKUP(globals launch)(strlit "cur_cont")=Some(ValWord rec))by(rewrite<-(f_equal(@globals 64 _)In:globals en=globals launch);exact Name).
pose proof(Yirl input ctxt s0 k lower launch u r z frame rec live_child_cache D)as Emit.
rewrite<-Eq in Emit.
refine(Emit U P Seeds Tlaunch(Yn _ _ _ _ _ _ Root Visit)Evx Curx
(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ Root AtStart)Site) (eq_trans Same In)
Body Finished ltac:(lia)_ _).
*intros y((Group&_) &_).
destruct Group as(hp&os&fs&ws0&Ptr&Align&High&_);exists hp;auto.
*intros x y hp top Mx Framed Keys(Registered&ColdX&CacheX).
split.
-- refine(YgG x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp top Mx Registered Owned Room Framed _ _);apply Keys;cbn;tauto.
-- exact(packet_cache_open start x y hp top bs pl rows n bo arr tx log buf msg fence first packet Framed
(Keys _(or_introl eq_refl))ColdX CacheX).
Qed.

Theorem prepared_cache_return input ctxt s0 k post last frame:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Yb1 start lower ->YbM bs tx log bo arr floor ->
wrapper_packet_origin start lower prepared post msg packet ->
(forall z,reached prepared post(Yh guestFn_modify_state_commit)z ->Ybt z log) ->
reached QG.entry_call start prepared post ->lower<=clock last ->YF post frame ->
owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->
evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->
live_child_cache post ->transfer_fields post msg tx fence frame owns ->prepared_cache_sites post frame ->Done last.
Proof.
intros D Eq U P Seeds Geo Origin JournalAt Root Cut Active Owned Room Ev Live Fields Sites.
exact(prepared_post_return(fun x=>Done x)input ctxt s0 k post last frame
D Eq U P Seeds Geo Origin JournalAt Root Cut Active Owned Room Ev Live Fields
(fun x y=>process_exit_frame start x y bs arr tx msg fence first packet)Sites).
Qed.

Definition prepared_data(s:S)frame(raised:bool):=
live_child_cache s/\(raised=false ->transfer_fields s msg tx fence frame owns).

Local Abbreviation Scan s:=(registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet
(w2n stop-w2n packet)msg fence first owns/\Yby s msg).
Local Abbreviation Data frame:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).
Local Abbreviation Covered:=(forall b len,Yah
(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len).
Definition depth_cache_sites(after:S) (frame:word 64):=
(forall depth,reached Yax after YaY depth ->
Yy depth=Yy after ->
~(exists te,Yj depth msg 8=Word te/\Yj depth te 152=Word(n2w 0)) ->
forall site args x body ls rt o y,YN site(strlit "set_delegation")args ->
reached YaY depth site x ->QJ.entry_call x(strlit "set_delegation")args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->Yaf o ->
lower<=clock y ->YF call frame ->Data frame call ->Data frame y) /\
(forall depth en,reached Yax after YaY depth ->
Yy depth=Yy after ->reached YaY depth YaI en ->
YF en frame ->Data frame en ->
YrF en msg bs/\
forall gate,reached YaI en Yy3 gate ->Data frame gate ->Yfpp gate frame msg).

Lemma depth_cache_return input ctxt s0 k(after depth finish:S)frame raised v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
reached QG.entry_call start Yax after ->
wrapper_packet_origin start lower Yax after msg packet ->Covered ->
w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
w2n bs+80<=w2n arr+128 ->w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->
opened_child_layout after frame ->YF after frame ->mapped depth ->
reached Yax after YaY depth ->Yy depth=Yy after ->
evaluate(YaY,depth)=(Ydt raised v,finish) ->
lower<=clock finish ->live_child_cache depth ->transfer_fields depth msg tx fence frame owns ->
owns fence(w2n first-w2n fence) ->Scan depth ->
(forall en,reached YaY depth YaI en ->Ygb en(frame+n2w 112)%w) ->
depth_cache_sites after frame ->prepared_data finish frame raised.
Proof.
intros Decls Begin Root Origin Cover Early TxEnd U Pa BA AF AB BT Layout Active M At Eq Body Time L F Region Scan0 Order(Auth&Plain).
pose proof(proj1 Layout)as Rec.
assert(Ev:YF depth frame)by(unfold YF;rewrite(f_equal snd Eq:globals depth=globals after);exact Active).
assert(Dom:memaddrs depth(frame+n2w 112)%w)by(apply(Ycf depth frame _ M Rec);[lia|reflexivity]).
assert(Cells:YdS frame)by(apply YkJ;rewrite<-(proj2 M);
apply(Ycf depth frame _ M Rec);[lia|reflexivity|lia|reflexivity]).
assert(Flow:Yaf(Ydt raised v))by(destruct raised;reflexivity).
enough(End:Data frame finish).
{ destruct(depth_data_live start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns finish End)
as(G&Fields);exact(conj G(fun _=>Fields)). }
refine(depth_data_calls start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns
depth finish _ M Ev Rec Cells(conj Scan0(conj(proj2 L)F))Region Body Flow Time _).
intros site f args x body ls rt o y K Here Visit Enter call Eval Good Cut Data0.
assert(Cur:YF call frame).
{ unfold YF;change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord frame)).
rewrite(proj2(Yak _ _(proj1 active_writer_table)YaY depth site x(proj1 M)depth_keeps_active Visit));exact Ev. }
unfold YC6 in K;apply orb_true_iff in K as[K|K];apply bool_decide_spec in K;subst f.
- refine(Auth depth At Eq _ site args x body ls rt o y Here Visit Enter Eval Good Cut Cur Data0).
intros(te&Env&Zero).
pose proof(Yd3c depth x frame msg te site(proj1 M)Ev Dom(proj1(proj2 F))Env Zero Visit)as Bad.
destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Bad.
- pose proof(path_mapped _ _ _ _ M Visit)as Mx.
assert(Fn:FLOOKUP Yi(strlit "prepare_dispatch")=Some([],(YaI,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&Args&Look&Tick).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
pose proof(YbK YaY depth site x _ args YaI ls rt Visit Here Enter)as Entry.
destruct(Plain depth call At Eq Entry Cur Data0)as(Recipient&Warm).
refine(phased_dispatch_calls start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns
call y o(path_mapped _ _ _ _ M Entry)Cur Rec Cells Data0 Region Eval Good Cut
Warm _).
intros R leaf name xs u p loc sh r z Phase Writer NotCopy H V E sub Run Valid Bound Ac Init.
assert(Inc:forall b len,owns b len ->R b len).
{ intros b len O;destruct Phase as[(-> &_)|(k0&t0&m0& -> &_)];[exact O|now left]. }
pose proof(Inc _ _ Region)as RegionR.
assert(CoverR:forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->R b len)
by(intros b len O;exact(Inc b len(Cover b len O))).
pose proof(path_mapped _ _ _ _ M Entry)as Mc.
destruct(decide(name=strlit "warm_address"))as[->|NotWarm].
{ exact(warm_phase_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns
call u z leaf xs p loc sh r lower Mc Rec Phase CoverR Writer H V E Run Valid Bound Ac Init Cur). }
destruct(decide(name=strlit "compute_jumpdests"))as[->|Other].
+exact(dispatch_bitmap start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns
call u z leaf xs p loc sh r(path_mapped _ _ _ _ M Entry) (Order call Entry)RegionR V H E Run Valid Init).
+pose proof(Yn _ _ _ _ _ _ Entry V)as Leaf.
pose proof(YbK YaY depth leaf u name xs p loc sh Leaf H E)as Sub.
refine(account_data_calls start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns
input ctxt s0 k u z leaf name xs p loc sh r Decls Begin
(path_mapped _ _ _ _ M Leaf)Writer NotCopy Other H E Run Valid Bound
(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ At Sub))Rec RegionR Init
(storage_data_sites start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns
input ctxt s0 k lower Yax after p sub Decls Begin Origin(Yn _ _ _ _ _ _ At Sub)
(path_mapped _ _ _ _ M Sub)Rec CoverR Early TxEnd
(conj _ _))).
*intros d res last Inside Exec Flow0 Budget Start.
pose proof(YbK YaI call leaf u name xs p loc sh V H E)as FromCall.
exact(witness_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns
input ctxt s0 k lower after depth call d last res Decls Begin U Pa Origin Root Layout At Eq Entry
(Yn _ _ _ _ _ _ FromCall Inside)CoverR BA AF AB BT Exec Flow0 Budget Start).
*intros tab argv a fn setloc out result last Inside Here0 Enter0 entry0 Eval0 Flow0 Budget Seed0.
destruct Here0 as[_<-].
pose proof(Yn _ _ _ _ _ _ Sub Inside)as Hit.
pose proof(path_mapped _ _ _ _ M Hit)as MapA.
destruct tab.
-- exact(address_mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns
a last block_reads fn setloc out result CoverR Rec MapA(or_intror eq_refl)
(read_phase_query bo arr pl rows n bs msg tx log buf floor fence first packet stop R frame owns call u a leaf name xs p loc sh block_reads
Mc Cur Rec(proj1(proj2(proj2(proj2 Data0))))Recipient Phase CoverR Writer Other H V E Inside(or_intror eq_refl))Enter0 Eval0 Flow0 Seed0).
-- exact(address_mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns
a last Qgj.Ysi fn setloc out result CoverR Rec MapA(or_introl eq_refl)
(read_phase_query bo arr pl rows n bs msg tx log buf floor fence first packet stop R frame owns call u a leaf name xs p loc sh Qgj.Ysi
Mc Cur Rec(proj1(proj2(proj2(proj2 Data0))))Recipient Phase CoverR Writer Other H V E Inside(or_introl eq_refl))Enter0 Eval0 Flow0 Seed0).
-- assert(Map0:mapped start)by(rewrite Begin;exact(conj(evaluate_decls_functions _ guestAst s0 Decls)(YR guestAst _ s0 Decls))).
pose proof(Yn _ _ _ _ _ _ At Hit)as Visit0.
rewrite Begin in Origin.
exact(code_mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns
a last fn setloc out result CoverR Rec Map0(Yn _ _ _ _ _ _ Root Visit0)
(wrapper_path_key input ctxt s0 k lower Yax after msg packet _ a Decls Origin Visit0)
Enter0 Eval0 Flow0 Seed0).
-- exfalso;apply NotWarm;exact(Yfq5 u a name xs p loc sh(proj1(path_mapped _ _ _ _ M Leaf))Writer E Inside).
Qed.

Definition child_cache_sites(after last:S) (frame:word 64):=
depth_cache_sites after frame/\
(forall post,reached Yax after prepared post ->
evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->
YF post frame ->live_child_cache post ->prepared_cache_sites post frame) /\
(forall handler done,reached Yax after Yj0 handler ->
evaluate(Yj0,handler)=(Some(panSem.Return(ValWord frame)),done) ->
lower<=clock done ->Ya handler(strlit "msg")msg ->YF handler frame ->
Yfp4 after handler msg ->~Yz0 handler ->
~(exists te,Yj after msg 8=Word te/\Yj after te 152=Word(n2w 0)) ->live_child_cache handler ->
forall depth finish v,reached Yax after YaY depth ->
Yy depth=Yy after ->
mapped depth ->YF depth frame ->YH frame ->YdS frame ->
Data frame depth ->evaluate(YaY,depth)=(Ydt true v,finish) ->
lower<=clock finish ->Yl handler=Yl finish ->
(forall en,reached YaY depth YaI en ->Ygb en(frame+n2w 112)%w) ->Done done).

Theorem child_cache_return input ctxt s0 k(after last:S)frame:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Yb1 start lower ->YbM bs tx log bo arr floor ->
wrapper_packet_origin start lower Yax after msg packet ->
(forall z,reached Yax after(Yh guestFn_modify_state_commit)z ->Ybt z log) ->
reached QG.entry_call start Yax after ->opened_child_layout after frame ->Yj after frame 112=Word msg ->
mapped after ->Ya after(strlit "msg")msg ->YF after frame ->
evaluate(Yax,after)=(Some(panSem.Return(ValWord frame)),last) ->
lower<=clock last ->owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->
live_child_cache after ->transfer_fields after msg tx fence frame owns ->owns fence(w2n first-w2n fence) ->Scan after ->Covered ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->child_cache_sites after last frame ->Done last.
Proof.
intros D Init U P Seeds Geo Origin JournalAt Root Layout0 Link Ma Named Active Run Cut Owned Room Initial Fields Region ScanInit Cover Early AB BT(DepthSite&PreparedSites&HandlerSite).
pose proof(proj1 Layout0)as Rec.
assert(Prepared:forall post,reached Yax after prepared post ->
evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->
YF post frame ->live_child_cache post ->transfer_fields post msg tx fence frame owns ->Done last).
{ intros post To Ev Ac Live Inputs.
assert(O:wrapper_packet_origin start lower prepared post msg packet).
{ destruct Origin as(o&ls&ret0&V&E&Ex0&C&N&Hp&Earlier).
exists o,ls,ret0;exact(conj V(conj E(conj Ex0(conj C(conj N(conj Hp(Yn _ _ _ _ _ _ Earlier To))))))). }
exact(prepared_cache_return input ctxt s0 k post last frame D Init U P Seeds Geo O(fun z R=>JournalAt z(Yn _ _ _ _ _ _ To R)) (Yn _ _ _ _ _ _ Root To)
Cut Ac Owned Room Ev Live Inputs(PreparedSites post To Ev Ac Live)). }
destruct(Yfp5 after last(ValWord frame)msg(proj1 Ma)Named Run)as[Skip|(raised&depth&finish&v&Prep&To&Eq&Body&Result)].
- destruct Skip as(post&At&Same&Normal).
apply(Prepared post At Normal).
+unfold YF;rewrite(f_equal snd Same:globals post=globals after);exact Active.
+exact(child_cache_same after post Owned Room Ma Same(YbD _ _ _ _ At)
(Qbh.reached_byte_order _ _ _ _ At)Initial).
+exact(fields_same after post frame Initial Same(YbD _ _ _ _ At)
(Qbh.reached_byte_order _ _ _ _ At)Fields).
- pose proof(Yn _ _ _ _ _ _ Prep To)as Depth.
pose proof(path_mapped _ _ _ _ Ma Depth)as Md.
pose proof(YbD _ _ _ _ Depth)as Dom;pose proof(Qbh.reached_byte_order _ _ _ _ Depth)as Byte.
pose proof(YaO _ _ _ _ Depth)as T;rewrite Run,Body in T;cbn[snd]in T.
assert(Order:forall en,reached YaY depth YaI en ->Ygb en(frame+n2w 112)%w).
{ intros en Hit.
destruct(Ycu _ _ _ U P)as(Up&Pp).
assert(M0:mapped start)by(rewrite Init;exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D))).
refine(Yt4 start after depth en lower frame _ M0 _ Up Pp
(Yn _ _ _ _ _ _ Root Prep)_ Layout0 To Eq Hit _).
- rewrite Init;exact(Qau.Yae _ _ _ D).
- pose proof(evaluate_clock _ _ _ _ Run);lia.
- destruct Rec as(_&High&_);change(w2n frame+280<=2965299200)in High.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(BA:w2n bs+80<=w2n arr+128)by(unfold YbM in Geo;lia).
pose proof(depth_cache_return input ctxt s0 k after depth finish frame raised v D Init Root Origin Cover Early(proj1(proj2(proj2(proj2 Geo))))U P BA(proj2(proj2(proj2(proj2 Geo))))AB BT Layout0 Active Md Depth Eq Body ltac:(lia)
(child_cache_same after depth Owned Room Ma Eq Dom Byte Initial)
(fields_same after depth frame Initial Eq Dom Byte Fields)Region
(Yx6 after depth _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ma
(f_equal fst Eq)(f_equal snd Eq)Dom Byte Region ScanInit)Order DepthSite)as(Gf&Ff).
assert(Live:YF finish frame).
{ unfold YF;rewrite(YbG _ _(@YmP _ _)_(proj1 depth_frame_keys)depth finish _(proj1 Md)Body).
rewrite(f_equal snd Eq:globals depth=globals after);exact Active. }
destruct raised.
+destruct Result as(handler&done&Entry&Same&Handler&End&Msg&SavedBank&Snap).
pose proof(YaO _ _ _ _ Entry)as A;rewrite Run,Handler in A;cbn[snd]in A.
apply(process_exit_frame start done last bs arr tx msg fence first packet End).
assert(N:Ya handler(strlit "msg")msg)by(unfold Ya;rewrite Msg;exact Named).
assert(L:YF handler frame)by(unfold YF;rewrite(f_equal(@globals _ _)Same:globals handler=globals finish);exact Live).
pose proof(live_child_frame finish handler Same Gf)as Current.
destruct(classic(Yz0 handler))as[Yes|No].
*destruct(Ycu _ _ _ U P)as(Up&Sp).
assert(M:mapped start)by(rewrite Init;exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D))).
refine(matched_cache_return start handler done lower frame msg _ bs arr tx fence first packet
M _ Up Sp(Yn _ _ _ _ _ _ Root Entry)_ Rec L N Yes Handler(proj2(proj2 Current))).
-- rewrite Init;exact(Yae _ _ _ D).
-- pose proof(evaluate_clock _ _ _ _ Handler);lia.
*assert(Auth:~(exists te,Yj after msg 8=Word te/\Yj after te 152=Word(n2w 0))).
{ intros(te&Env&Zero);apply No,Snap.
pose proof(f_equal fst Eq:memory depth=memory after)as Mem.
pose proof(f_equal snd Eq:globals depth=globals after)as Gl.

assert(Cells:YdS frame)by(apply YkJ;rewrite<-(proj2 Md);apply(Ycf depth frame _ Md Rec);[lia|reflexivity|lia|reflexivity]).
pose proof(proj1(proj1 Initial))as(h&os&fs&ws0&Ptr&Al&Max&_&_&_&Fit&EndHeap&_).
change(w2n h<=scratchStart)in Max.
rewrite<-Gl;refine(Yd9U depth finish frame msg te _ Md _ Rec Cells _ ltac:(lia)_ _ Body _);
[rewrite Gl;exact Active|unfold Yj;now rewrite Mem|unfold Yj;now rewrite Mem|unfold Yj;now rewrite Mem|reflexivity]. }
refine(HandlerSite handler done Entry Handler ltac:(lia)N L SavedBank No Auth Current depth finish v
Depth Eq Md _ Rec _ _ Body ltac:(lia)Same Order).
-- unfold YF;rewrite(f_equal snd Eq:globals depth=globals after);exact Active.
-- apply YkJ;rewrite<-(proj2 Md);apply(Ycf depth frame _ Md Rec);[lia|reflexivity|lia|reflexivity].
-- exact(conj(Yx6 after depth _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ma
(f_equal fst Eq)(f_equal snd Eq)Dom Byte Region ScanInit)
(conj(proj2(child_cache_same after depth Owned Room Ma Eq Dom Byte Initial))
(fields_same after depth frame Initial Eq Dom Byte Fields))).
+destruct Result as(post&At&Same&Normal).
apply(Prepared post At Normal).
*unfold YF;rewrite(f_equal snd Same:globals post=globals finish);exact Live.
*destruct(evaluate_invariants _ _ _ _ Body)as(Df&_&Bf&_).
apply(child_cache_same finish post Owned Room(YQ _ _ _ _ Body Md)Same);[rewrite Df,Dom;exact(YbD _ _ _ _ At)|
rewrite Bf,Byte;exact(Qbh.reached_byte_order _ _ _ _ At)|exact Gf].
*destruct(evaluate_invariants _ _ _ _ Body)as(Df&_&Bf&_).
refine(fields_same finish post frame Gf Same _ _(Ff eq_refl)).
-- rewrite Df,Dom;exact(YbD _ _ _ _ At).
-- rewrite Bf,Byte;exact(Qbh.reached_byte_order _ _ _ _ At).
Qed.
End Tail.

End ClearArea.
End Qcvm.

Module Qcvn.
Import Qf4.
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
Import Qb5P QbB Qcm Qa4 Qbe Qps Qb4 Qjo QaD Qcg Qaa Qaf Qac Qae Qap Qat QaE Qiv.
Import HostMemory.
Import Qcvm QcvW Qir QcvY Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Driver.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(QcvW.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Done s:=(process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.

Lemma cache_root_finish(s t:S):
mapped s ->evaluate(Ypc,s)=(None,t) ->G s ->G t.
Proof.
intros M Run(Reg&Cold&Cache).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Keys:forall k,keeps_key k(fun _=>false)Ypc=true ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Q;refine(Yap k(fun _=>false)_(Ypc,s)(proj1 M)Q _ _ Run).
apply forallb_forall;intros item _;reflexivity. }
pose proof(YNS _ _ Run)as Mem.
pose proof(proj1 Reg)as(hp&os&fs&warm&Ptr&Al&Max&_).
assert(Heap:table_heap_frame s t hp hp).
{ constructor;[exact Ptr|unfold Yo;rewrite Keys by reflexivity;exact Ptr|exact Al|exact(conj(N.le_refl _)Max)|
apply Keys;reflexivity|apply Keys;reflexivity|exact Dom|exact Byte|intros;now rewrite Mem]. }
split.
- apply(YgG s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp M Reg Owned Room Heap);apply Keys;reflexivity.
- exact(packet_cache_open start s t hp hp bs pl rows n bo arr tx log buf msg fence first packet Heap
(Keys(strlit "ws")eq_refl)Cold Cache).
Qed.

Theorem ordinary_cache_active(s t:S)rv:
mapped s ->G s ->(~YzJ s ->~YAj s ->Done t) ->
evaluate(driver,s)=(Some(panSem.Return rv),t) ->Done t.
Proof.
intros M Initial Sites Run.
pose proof(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns)as Same.
destruct(YaN YI driver s)as(k&Work).
destruct(classic(YzJ s))as[Stopped|More].
{ destruct(proj2(YexM s t rv k M Stopped Run Work))as[E|(ep&fin&E&Root&Back)].
- exact(proj2(proj2(Same s t E Initial))).
- assert(Me:mapped ep)by(change(mapped(Yl ep));now rewrite E).
exact(proj2(proj2(Same fin t Back(cache_root_finish ep fin Me Root(Same s ep E Initial))))). }
destruct(classic(YAj s))as[Ready|Other].
2:exact(Sites More Other).
refine(proj2(proj2(proj2(Yexa s t rv k G M Ready Run Work Same _ _ Initial)))).
- intros x y Mx Root;exact(cache_root_finish x y Mx Root).
- intros en last err v Eq Arg Body(Re&Cold&Cache).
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
split.
+refine(YgG en last _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp Me Re Owned Room Frame _ _);apply Keys;cbn;tauto.
+exact(packet_cache_open start en last hp hp bs pl rows n bo arr tx log buf msg fence first packet Frame
(Yap _ _(proj1 ws_pointer_after_init) (Ymy,en) (proj1 Me)eq_refl _ _ Body)Cold Cache).
Qed.
End Driver.

End ClearArea.
End Qcvn.

Module Qcvo.
Import QciA QcUt Qxh QU QN QaJ QaX QJ Qab Qf4.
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
Import Qb5P QbB Qcm Qa4 Qbe Qps Qb4 Qjo QaD Qcg Qaa Qaf Qac Qae Qap Qat QaE Qiv.
Import HostMemory.
Import Qcvm QcvW Qir QcvY Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcvn.
Section Driver.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(QcvW.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Done s:=(process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.


Definition ordinary_cache_sites(s:S) :=
(forall a b,reached driver s Ybv a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybv,a)=(None,b) ->
lower<=clock b ->YdD G s a lower ->G a ->
(Ya b(strlit "go")(n2w 0) /\Done b) \/G b) /\
(forall a b(op:word 8),reached driver s YA a ->eval a Yaq=Some(ValWord(w2w op)) ->
~(YeJ a op/\Ycj a) ->evaluate(YA,a)=(None,b) ->lower<=clock b ->
YwL G s a b lower ->YdD G s a lower ->G a ->G b).

Theorem ordinary_cache_return(s t:S)rv:
mapped s ->G s ->(~YzJ s ->~YAj s ->ordinary_cache_sites s) ->
evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Done t.
Proof.
intros M Init Sites Run Time.
refine(ordinary_cache_active start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room s t rv M Init _ Run).
intros More Other0;destruct(Sites More Other0)as(Finish&Other).
pose proof(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns)as Lf.
pose proof(process_exit_frame start)as FrameAny.
assert(Gf:forall x y,Yl y=Yl x ->Done x ->Done y)
by(intros x y E;exact(FrameAny x y bs arr tx msg fence first packet E)).
apply(Yi0I G(fun x=>Done x)s t rv lower Lf Gf Init(proj2(proj2 Init)));[|exact Run|exact Time].
intros x y j(pre&Prefix&History&On0& ->)At Iter Work Cut Before.
assert(Above:lower+1<=clock pre).
{ pose proof(evaluate_clock _ _ _ _ Iter)as ClockBound;change(clock y<=clock pre-1)in ClockBound.
destruct(YeQ _ On0)as(w&_&_&Pos);lia. }
destruct(YiTN driver s(dec_clock pre)y(YP _ _(proj1 M)_ _ At)At Iter)as[(mid&fin&Site&_&Done0&Frame&End& ->)|(pc&out&Site&Body& -> &Pc&NC)].
- assert(Origin:YdD G s mid lower)by(exists pre;exact(conj Prefix(conj On0(conj Above(conj Frame History))))).
destruct(Finish _ _ Site Done0 End Cut Origin(Lf _ _ Frame Before))as[(Stop&Z)|Next].
+split;[eapply(Gf fin);[reflexivity|exact Z]|].
intro On;destruct(YeQ _ On)as(w&Guard&Pos&_).
pose proof(YcJ(dec_clock pre)fin(strlit "done")(strlit "go")(n2w 0)ltac:(discriminate)Stop)as Go.
cbn[Yar eval]in Guard;rewrite Go in Guard;injection Guard as<-;contradiction Pos;reflexivity.
+split;[eapply(Gf fin);[reflexivity|exact(proj2(proj2 Next))]|].
intros _;eapply(Lf fin);[reflexivity|exact Next].
- set(a:=Ybm(Ya5(dec_clock pre))pc)in*.
pose proof(Lf(dec_clock pre)a eq_refl Before)as La;destruct(YRK a out Body)as(op&Fetch).
assert(Origin:YdD G s a lower)by(exists pre;exact(conj Prefix(conj On0(conj Above(conj eq_refl History))))).
pose proof(Yirv s pre out t pc rv lower G Run Time Prefix History On0 Iter Body Pc NC)as Edge.
assert(Next:G out).
{ destruct(classic(YeJ a op/\Ycj a))as[(Test&ev&rec&Fr&Low&Gap&St)|No];[|exact(Other a out op Site Fetch No Body Cut Edge Origin La)].
destruct La as(Reg&Cold&Cache).
pose proof(proj1 Reg)as(hp&os&fs&ws0&Ptr&Al&Max&_).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
destruct(YFu a out ev rec hp op Test Fetch Ma Fr Low Gap St Ptr Max Body)as(S&K&W).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
assert(F:table_heap_frame a out hp hp).
{ constructor;[exact Ptr|unfold Yo;rewrite K by(cbn;tauto);exact Ptr|exact Al|exact(conj(N.le_refl _)Max)|
apply K;cbn;tauto|apply K;cbn;tauto|exact Dom|exact Byte|exact W]. }
split.
- refine(YgG a out _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp Ma Reg Owned Room F _ _);apply K;cbn;tauto.
- exact(packet_cache_open start a out hp hp bs pl rows n bo arr tx log buf msg fence first packet F
(Yap _ _(proj1 ws_pointer_after_init) (YA,a) (proj1 Ma)eq_refl _ _ Body)Cold Cache). }
split;[eapply(Gf out);[reflexivity|exact(proj2(proj2 Next))]|intros _;eapply(Lf out);[reflexivity|exact Next]].
Qed.
End Driver.

End ClearArea.
End Qcvo.

Module Qcvp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QhF Qpf Qw7 QoG QZ Qvw Qcd Qac Qb9 Qn6 QN Qaq Qas Qkj QsX Qad Qcj QcL.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst Yi.


Import QcM Ql7 Qjg QeW QaI QaR.

Import Qol Qah Qa3 QU QmW ProtectedGlobal Qaur QQ QY Qd5 Qan.
Import pan_commonProps.


Import Qchj QFF Qauu.
Import list.


Import Qchk Qchl Qbj QJ Qac Qab Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QavP QadL QadM QadK QadN QBD Qdk QaF Qai Qap Qa3 ProtectedGlobal Qah QfF QU QaB QG QQ Qab QN QT Qaf QJ Qag Qac Qaa.
Open Scope N_scope.
Local Opaque evaluate.


Import Q3X QavR QcGf Qar QT QdC QSD QGX Qxs QaU QQ Qab QdW Qao QJ QcZB QcZ8 Qb8g QcJ QN Qaq Qad Qam QadN Qct.
Open Scope N_scope.

Import alignment.

Import Qb8f Qb4H Qb6 Qb4C QaS Qqp QQL Qchj.

Local Example restore_ws:
call_global_check(strlit "ws")(preserves_key(strlit "ws")9)(Yh guestFn_state_restore)=true.
Proof. vm_compute;reflexivity. Qed.

 
Definition cache_journal_clear(s:S) (bs arr tx log:word 64) :=
forall world item,YaC s world item ->Ycd s world bs ->
forall b len,YZ item b len ->w2n arr+128<=w2n b ->w2n tx<w2n b+len ->
YFk s tx log b len.

Theorem restore_process_cache(start s t:S)bs pl rows n bo arr tx log buf address msg fence first floor packet rv prior:
mapped s ->Yaw s ->YbM bs tx log bo arr floor ->
Yrl s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior ->
YQP(w2n tx)prior ->cache_journal_clear s bs arr tx log ->
evaluate(Yh guestFn_state_restore,s)=(Some(panSem.Return rv),t) ->
process_cache_exit start s bs arr tx msg fence first packet ->
process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros M Links Bounds Live Floor Clear Run
(world&item&owns&bytes&Region&MsgGap&Owned&End&Work&Place&Cache&Gap&Apart&Tables).
pose proof(YbG(strlit "ws")_(Ybx(strlit "ws")9)_ restore_ws s t _(proj1 M)Run)as Ws.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
destruct(Y1R s t _ Run)as(last&W&_& ->).
destruct(YKS s last bs pl rows n bo arr tx log buf address msg fence first floor
M Links Bounds(YTF s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior Live)W)
as(_&_& (_&_&_&Grow) &Reserve&Pass).
pose proof(Reserve owns Tables)as New.
pose proof New as(top&_&_&_&Ht&At&Ct&_).
pose proof Cache as(hp&Ptr&A&Cap&Low&Ready).
pose proof Tables as(h&_&_&_&H&_&_&BT&TF&FM&MF&FH&_).
pose proof(YlE s h hp H Ptr)as Eq;subst h.
destruct(Grow(w2n hp)(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Cap))))as(h1&P1&Le&_).
pose proof(YlE last h1 top P1 Ht)as E1;subst h1.
assert(Below:forall b len a,88<=w2n b ->24<=len ->w2n b+len<=w2n tx ->
YB b len a ->memory last a=memory s a).
{ intros b len a L Size Before C.
refine(proj2(Pass b len(fun _=>False)L Size _
(QcZ8.journal_before_transaction s bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first prior b len Live Floor Links Before))a C).
intros ht Ph;rewrite(YlE s ht hp Ph Ptr);lia. }
pose proof Ready as(_& (_&Slot) &_&Room&_).
pose proof Place as(lo&hi&Min&Forest).
pose proof Forest as(tab&_&_&_&_&Eq&Limit&_).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
assert(Low88:88<=w2n world)by(unfold sourceBase in Low;lia).
apply(process_exit_frame start last(empty_locals last)bs arr tx msg fence first packet eq_refl).
exists world,item,owns,bytes.
do 5(split;[assumption|]).
split.
- exists lo,hi;split;[exact Min|].
apply(Yrg s last world bs lo hi(Yx item)Forest Eq Room).
intros a L U;apply(Below world(w2n bs-w2n world));unfold YB;lia.
- split;[|exact(conj Gap(conj Apart New))].
exists top;refine(conj Ht(conj At(conj Ct(conj Low _)))).
refine(Yis s last hp top world item Ready Le Ws Dom Byte _).
intros b len a Reg Cell.
destruct(YkU s hp world item Low Ready b len Reg)as(L&Size&Fit).
destruct(N.le_gt_cases(w2n b+len)(w2n tx))as[Early|Late].
+exact(Below b len a L Size Early Cell).
+destruct Reg as[(-> & ->)|Seg];[lia|].
destruct(proj1 Gap b len Seg)as[Bad|Up];[lia|].
pose proof(proj2(Apart b len Seg Up))as O.
pose proof(Yf3w s bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first prior owns b len
(fun _=>False)Live Tables O(Clear world item Cache Place b len Seg Up Late)
ltac:(intros;contradiction)ltac:(intros;contradiction))as Track.
refine(proj2(Pass b len(fun _=>False)L Size _ Track)a Cell).
intros ht Ph;rewrite(YlE s ht hp Ph Ptr);lia.
Qed.

End ClearArea.
End Qcvp.

Module Qcvq.
Import QYQ QcKV QfJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QhF Qpf Qw7 QoG QZ Qvw Qcd Qac Qb9 Qn6 QN Qaq Qas Qkj QsX Qad Qcj QcL.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst Yi.


Import QcM Ql7 Qjg QeW QaI QaR.

Import Qol Qah Qa3 QU QmW ProtectedGlobal Qaur QQ QY Qd5 Qan.
Import pan_commonProps.


Import Qchj QFF Qauu.
Import list.


Import Qchk Qchl Qbj QJ Qac Qab Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QavP QadL QadM QadK QadN QBD Qdk QaF Qai Qap Qa3 ProtectedGlobal Qah QfF QU QaB QG QQ Qab QN QT Qaf QJ Qag Qac Qaa.
Open Scope N_scope.
Local Opaque evaluate.


Import Q3X QavR QcGf Qar QT QdC QSD QGX Qxs QaU QQ Qab QdW Qao QJ QcZB QcZ8 Qb8g QcJ QN Qaq Qad Qam QadN Qct.
Open Scope N_scope.

Import alignment.

Import Qb8f Qb4H Qb6 Qb4C QaS Qqp QQL Qchj.

Import Qcvp Qbld QcvT Qn7 Qir.
Theorem restore_ordinary_cache_clear(start s t:S)bs pl rows n bo arr tx log buf address msg fence first floor packet rv prior:
mapped s ->Yaw s ->YbM bs tx log bo arr floor ->
Yrl s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior ->
YQP(w2n tx)prior ->cache_journal_clear s bs arr tx log ->
evaluate(Yh guestFn_state_restore,s)=(Some(panSem.Return rv),t) ->
process_cache_exit start s bs arr tx msg fence first packet ->
Ym6 s bs pl rows n bo arr tx log buf msg fence first ->
cache_journal_clear t bs arr tx log/\
(forall w q,YaC s w q ->YaC t w q) /\
Ym6 t bs pl rows n bo arr tx log buf msg fence first/\
process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros M Links Bounds Live Floor Clear Run Exit(world&item&Gaps&Place&Cache&Sep&Tables).
pose proof(restore_process_cache start s t bs pl rows n bo arr tx log buf address msg fence first floor packet rv prior
M Links Bounds Live Floor Clear Run Exit)as New.
enough(Both:cache_journal_clear t bs arr tx log/\ (forall w q,YaC s w q ->YaC t w q) /\
Ym6 t bs pl rows n bo arr tx log buf msg fence first).
{ destruct Both as(C&W&Created);exact(conj C(conj W(conj Created New))). }
destruct New as(w&next&owns&bytes&_&_&_&_&_&Loc&Curr&_).
pose proof(Yap _ _(proj1 ws_pointer_after_init) (Yh guestFn_state_restore,s)
(proj1 M)eq_refl _ _ Run)as Ws.
pose proof Cache as(hp&Ptr&A&Cap&Low&Ready).
pose proof Curr as(_top&_&_&_&_&Key&_).
pose proof Ready as(Key0& (_&Slot) &_&Room&_).
assert(EqW:world=w)by(assert(EqWs:FLOOKUP(globals t)(strlit "ws")=Some(ValWord world))by(exact(eq_trans Ws Key0));rewrite Key in EqWs;now injection EqWs). subst world.
destruct(Y1R s t _ Run)as(last&W&_& ->).
destruct(YKS s last bs pl rows n bo arr tx log buf address msg fence first floor
M Links Bounds(YTF s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior Live)W)
as(_&_&_&Reserve&Pass).
assert(Same:item=next).
{ apply(YgxE s(empty_locals last)w item next Cache Curr).
destruct Place as(lo&hi&Min&tab&_&_&_&_&Eq&Limit&_).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
assert(Below:w2n bs<=w2n tx)by(unfold YbM in Bounds;lia).
assert(Bound:w2n tx<=w2n hp).
{ destruct Tables as(h&_&_&_&H&_&_&BT&TF&FM&MF&FH&_).
rewrite(YlE s hp h Ptr H);lia. }
assert(Keep:forall b i,w2n w<=w2n b ->w2n b+i+8<=w2n bs ->
Yj(empty_locals last)b i=Yj s b i).
{ intros b i L U;unfold Yj.
refine(proj2(Pass w(w2n bs-w2n w) (fun _=>False)_ _ _
(QcZ8.journal_before_transaction s bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)
msg fence first prior w(w2n bs-w2n w)Live Floor Links ltac:(lia))) (b+n2w i)%w _).
- unfold sourceBase in Low;lia.
- lia.
- intros ht Ph;rewrite(YlE s ht hp Ph Ptr);lia.
- unfold YB;rewrite Yq by(pose proof(w2n_lt bs);lia);lia. }
intros[Bad|(i&I&Bad)];apply Bad;apply Keep;try cbn in I;lia. }
subst next.
split.
{ intros other row C _ b len Seg Up Late.
destruct(live_cache_unique _ w item other row Curr C)as(-> & ->).
intros count i h row0 J I Slot0 Hp Ready0 Ne.
exact(Yi1g s last bs pl rows n bo arr tx log buf address msg fence first _ b len
(YTF s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior Live)
Tables(or_intror(or_intror Seg)) (Clear w item Cache Place b len Seg Up Late)Pass count i h row0 J I Slot0 Hp
(YCO(empty_locals last)last h row0 eq_refl Ready0)Ne). }
split.
{ intros other row C;destruct(live_cache_unique s w item other row Cache C)as[-> ->];exact Curr. }
apply(creation_cache_frame last(empty_locals last)bs pl rows n bo arr tx log buf msg fence first eq_refl).
exists w,item;exact(conj Gaps(conj Loc(conj Curr(conj Sep(Reserve _ Tables))))).
Qed.

Theorem restore_ordinary_cache(start s t:S)bs pl rows n bo arr tx log buf address msg fence first floor packet rv prior:
mapped s ->Yaw s ->YbM bs tx log bo arr floor ->
Yrl s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior ->
YQP(w2n tx)prior ->cache_journal_clear s bs arr tx log ->
evaluate(Yh guestFn_state_restore,s)=(Some(panSem.Return rv),t) ->
process_cache_exit start s bs arr tx msg fence first packet ->
Ym6 s bs pl rows n bo arr tx log buf msg fence first ->
Ym6 t bs pl rows n bo arr tx log buf msg fence first/\
process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros M Links Bounds Live Floor Clear Run Exit Cold.
exact(proj2(proj2(restore_ordinary_cache_clear start s t bs pl rows n bo arr tx log buf address msg fence first floor packet rv prior
M Links Bounds Live Floor Clear Run Exit Cold))).
Qed.

End ClearArea.
End Qcvq.

Module Qcvr.
Import QciA QcUt Qxh Qchq Qia Qao QU QN QaJ QaX QJ Qab Qf4.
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
Import Qb5P QbB Qcm Qa4 Qbe Qps Qb4 Qjo QaD Qcg Qaa Qaf Qac Qae Qap Qat QaE Qiv.
Import HostMemory.
Import Qcvm QcvW Qir QcvY Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcvn Qd1 Qb8j QwA Qh0 QhB QIe Qcvo QcI QkK.
Section Driver.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(QcvW.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Done s:=(process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.


Definition ordinary_cache_branches(s:S) :=
(forall a b,reached driver s Ybv a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybv,a)=(None,b) ->
lower<=clock b ->YdD G s a lower ->G a ->
(forall q args x body ls rt v z,reached Qd1.epilogue_call a q x ->
YN q(strlit "state_restore")args ->QJ.entry_call x(strlit "state_restore")args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(Some(panSem.Return v),z) ->
lower<=clock z ->Yl call=Yl a ->G call ->G z) /\
(forall ep,evaluate(Qd1.epilogue_call,a)=(None,ep) ->
eval ep YkW=Some(ValWord(n2w 0)) ->reached Ybv a YfL ep ->
evaluate(YfL,ep)=(None,b) ->G ep ->G b)) /\
(forall a b(op:word 8),reached driver s YA a ->eval a Yaq=Some(ValWord(w2w op)) ->
~(YeJ a op/\Ycj a) ->evaluate(YA,a)=(None,b) ->lower<=clock b ->
YwL G s a b lower ->YdD G s a lower ->G a ->G b).

Lemma ordinary_cache_split(s:S):
mapped s ->ordinary_cache_branches s ->
ordinary_cache_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s.
Proof.
intros M(Branches&Other);split;[|exact Other].
intros a b At D E Cut Origin Ga.
pose proof(path_mapped _ _ _ _ M At)as Ma.
destruct(Branches a b At D E Cut Origin Ga)as(Restore&Child).
destruct(Yevo a b D E)as(ep&_&Epi&Exit).
assert(Time:lower<=clock ep).
{ destruct Exit as[(_&Run)|(_&_&Run)];pose proof(evaluate_clock _ _ _ _ Run);lia. }
pose proof(YirP a ep G lower(proj1 Ma)
(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns)
Restore Epi Time Ga)as Ge.
destruct Exit as[(_&Run)|(Kind&Path&Arm)].
- left;split;[exact(YbMM ep b Run)|].
exact(proj2(proj2(cache_root_finish start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
Owned Room ep b(YQ _ _ _ _ Epi Ma)Run Ge))).
- right;exact(Child ep Epi Kind Path Arm Ge).
Qed.
End Driver.

End ClearArea.
End Qcvr.

Module Qcvs.
Import QY Qchq Qia Qao QU QN QaJ QaX QJ Qab Qf4.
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
Import Qb5P QbB Qcm Qa4 Qbe Qps Qb4 Qjo QaD Qcg Qaa Qaf Qac Qae Qap Qat QaE Qiv.
Import HostMemory.
Import Qcvm QcvW Qir QcvY Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcvn Qd1 Qb8j QwA Qh0 QhB QIe Qcvo QcI QkK QaA Qgd Qar QT QdC QbG QSD QGX Qxs QQ Qab QdW Qao QJ QfT QcZ9 QcYp QcYq Qp7 Qb8g QcJ QiI QN Qam QadN Qct.
Open Scope N_scope.

Import alignment.
Import Qcvq Qcvp Qcvr QcZB.

Import QYQ QhF QfT Qad Qn7 QcM Qb8f QvL Qchp QcvT Q3X QcZE Qgd.
Import ListNotations.
Lemma cache_clear_same(x y:S)bs arr tx log:
Yl y=Yl x ->cache_journal_clear x bs arr tx log ->cache_journal_clear y bs arr tx log.
Proof.
intros E Old w row Live Place b len Seg Up Late count i hp r J I Slot Hp Ready NotTx.
assert(X:Ycd x w bs).
{ change(Ycd(Yl x)w bs);rewrite<-E;exact Place. }
pose proof(YqH y x w row Live(f_equal(fun s=>(memory s,globals s)) (eq_sym E))
(f_equal(@memaddrs 64 _) (eq_sym E))(f_equal(@be 64 _) (eq_sym E)))as C.
assert(G:globals y=globals x)by exact(f_equal(@globals 64 _)E).
assert(M:memory y=memory x)by exact(f_equal(@memory 64 _)E).
unfold Yj in Slot,NotTx;unfold Yo in Hp;rewrite G in J,Hp;rewrite M in Slot,NotTx.
exact(Old w row C X b len Seg Up Late count i hp r J I Slot Hp
(YCO y x hp r(eq_sym E)Ready)NotTx).
Qed.

Lemma epilogue_cache_clear(start a ep:S)bs pl rows n bo arr tx log buf dir msg fence first floor packet frames:
mapped a ->Yaw a ->YbM bs tx log bo arr floor ->
YfC bs pl rows n bo arr tx log buf msg fence first a frames ->
YyI a dir(w2n tx) ->
Ym6 a bs pl rows n bo arr tx log buf msg fence first ->
process_cache_exit start a bs arr tx msg fence first packet ->
evaluate(Qd1.epilogue_call,a)=(None,ep) ->
cache_journal_clear ep bs arr tx log/\(forall w q,YaC a w q ->YaC ep w q).
Proof.
intros M Ca Bounds Head Limit Cold Exit Epi.
refine(YirP a ep(fun x=>cache_journal_clear x bs arr tx log/\
forall w q,YaC a w q ->YaC x w q)0(proj1 M)_ _ Epi(N.le_0_l _)
(conj(proj1(YirO a bs pl rows n bo arr tx log buf msg fence first frames Head))(fun _ _ C=>C))).
{ intros x y E(C&Keep);split;[exact(cache_clear_same x y bs arr tx log E C)|].
intros w q L;exact(YqH x y w q(Keep w q L) (f_equal(fun s=>(memory s,globals s))E)
(f_equal(@memaddrs _ _)E) (f_equal(@be _ _)E)). }
intros q args x body ls rt v z Hit Here Enter call Ev Time Same(Clear&Keep).
assert(Fn:FLOOKUP Yi(strlit "state_restore")=Some([(strlit "snap",One)],(Yh guestFn_state_restore,One)))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ M Hit)as Mx.
pose proof Enter as(vs&Args&Lookup&Tick).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Lookup)as ->.
destruct(YirQ a call bs pl rows n bo arr tx log buf msg fence first frames dir Same Ca Limit Head)
as(Links&_&_&address&prior&Live&Floor).
destruct(restore_ordinary_cache_clear start call z bs pl rows n bo arr tx log buf address msg fence first floor packet v prior
Mx Links Bounds Live Floor Clear Ev(process_exit_frame start a call bs arr tx msg fence first packet Same Exit)
(creation_cache_frame a call bs pl rows n bo arr tx log buf msg fence first Same Cold))as(C&Transfer&_).
exact(conj C(fun w row L=>Transfer w row(Keep w row L))).
Qed.

End ClearArea.
End Qcvs.

Module Qcvt.
Import Qad Q3X QoA QZ Qan Qae Qap Qat QaE QhE Qb8.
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
Import Qcvm Q3X QcvW Qir QcvY Qah Qbp QoA.
Import HostMemory.
Import Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcvn Qd1 Qb8j QwA Qh0 QhB QIe Qcvo QcI QkK.
Section Driver.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(QcvW.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Done s:=(process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.



Local Abbreviation step x y:=(G x ->G y).
Lemma ordinary_keep(x y:S)hp:
mapped x ->Yo x hp ->memaddrs y=memaddrs x ->be y=be x ->
FLOOKUP(globals y)(strlit "ws")=FLOOKUP(globals x)(strlit "ws") ->
Yev8 x y ->step x y.
Proof.
intros M H Dom Byte Ws(Keys&Words) (Re&Cold&Cache).
pose proof(proj1 Re)as(top&os&fs&warm&Ptr&Al&Max&_).
assert(Eq:hp=top)by(unfold Yo in Ptr,H;rewrite H in Ptr;now injection Ptr);subst top.
assert(Frame:table_heap_frame x y hp hp).
{ constructor;[exact Ptr|unfold Yo;rewrite Keys by(cbn;tauto);exact Ptr|exact Al|exact(conj(N.le_refl _)Max)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|intros a Bound;apply Words;change(w2n hp<=scratchStart)in Max;lia]. }
split.
- refine(YgG x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp M Re Owned Room Frame _ _);apply Keys;cbn;tauto.
- exact(packet_cache_open start x y hp hp bs pl rows n bo arr tx log buf msg fence first packet Frame Ws Cold Cache).
Qed.

Lemma ordinary_scratch_step(p:prog 64)(x y en:S)o:
mapped en ->reached Qcx.finish_body en p x ->
Yev8 x y ->evaluate(p,x)=(o,y) ->step x y.
Proof.
intros M At Frame E R.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(evaluate_invariants _ _ _ _ E)as(Dom&_&Byte&_).
pose proof(proj1(proj1 R))as(hp&os&fs&warm&Ptr&_).
refine(ordinary_keep x y hp Mx Ptr Dom Byte _ Frame R).
exact(Yap _ _(proj1 ws_pointer_after_init) (p,x) (proj1 Mx)
(proj1(Yak _ _(proj1 ws_pointer_after_init)Qcx.finish_body en p x(proj1 M)eq_refl At))_ _ E).
Qed.

Definition ordinary_finish_writers(en:S) :=
forall site f args x body ls rt r z,finish_allow f=true ->lreach Qcx.finish_body en site x ->YN site f args ->
QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->Yaf r ->lower<=clock z ->
match YzN f with
|finish_other=>step call z
|finish_stack|finish_copy=>G call ->YOk x f args
|_=>True end.

Theorem ordinary_finish_effects(en z:S)r:
mapped en ->Ybh en ->
(exists kid rec parent,YF en kid/\FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) /\
memory en rec=panSem.Word parent/\YH kid/\YH parent) ->
ordinary_finish_writers en ->
evaluate(Qcx.finish_body,en)=(r,z) ->Yaf r ->lower<=clock z ->step en z.
Proof.
intros M EmptyAtEntry(kid&rec&parent&Active&Cur&Par&Fk&Fp)Calls Run Flow Cut Init.
set(P:=fun x:S=>exists y,mapped y/\G y/\Yy x=Yy y/\memaddrs x=memaddrs y/\be x=be y).
assert(Intro:forall x,mapped x ->G x ->P x)by(intros x Mx Gx;exists x;auto).
assert(Move:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y A D B(u&Mu&Gu&Ax&Dx&Bx);exists u;exact(conj Mu(conj Gu(conj(eq_trans A Ax)(conj(eq_trans D Dx)(eq_trans B Bx))))). }
assert(Get:forall x,P x ->G x).
{ intros x(y&My& (Ry&W) &E&D&B);injection E as Mem Gl.
pose proof(proj1 Ry)as(h&os&fs&ws0&Ptr&Al&Max&_).
apply(ordinary_keep y x h My Ptr D B);[now rewrite Gl|split;intros;[now rewrite Gl|now rewrite Mem]|exact(conj Ry W)]. }
assert(Carry:forall x y,mapped y ->step x y ->P x ->P y).
{ intros x y My S Px;exact(Intro y My(S(Get x Px))). }
assert(Time:forall p x o y,reached Qcx.finish_body en p x ->evaluate(p,x)=(o,y) ->lower<=clock y).
{ intros p x o y At E;pose proof(YaO _ _ _ _ At)as T;rewrite Run,E in T;cbn[snd]in T;lia. }
assert(Plan:ProofBatch0063.QhT.Ywu Qcx.finish_body en P Qcx.finish_body).
{ refine(YevP Qcx.finish_body en P M Move _ _ _ _).
- intros x y E;apply(Move x y);[exact(f_equal(@Yy HostMemory.HostMemory)E)|exact(f_equal(@memaddrs 64 HostMemory.HostMemory)E)|exact(f_equal(@be 64 HostMemory.HostMemory)E)].
- intros k e K x o y Lex Px E Out;pose proof(Yac _ _ _ _ Lex)as At;pose proof(path_mapped _ _ _ _ M At)as Mx.
apply(Carry x y(YQ _ _ _ _ E Mx));[|exact Px].
refine(ordinary_scratch_step _ x y en o M At _ E).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x e)as[v|];[|injection E as<- <-;contradiction].
destruct(is_valid_value _ _ _ _);injection E as<- <-;[|contradiction].
split;[|reflexivity]. intros key In;cbn[set_global globals set_globals];rewrite FLOOKUP_UPDATE.
destruct(decide(k=key));[subst key|reflexivity]. destruct K as[->| ->];cbn in In;
repeat destruct In as[In|In];try contradiction;injection In as In;discriminate In.
- intros de dv H x o y Lex Px E Out;pose proof(Yac _ _ _ _ Lex)as At;pose proof(path_mapped _ _ _ _ M At)as Mx.
apply(Carry x y(YQ _ _ _ _ E Mx));[|exact Px].
refine(ordinary_scratch_step _ x y en o M At _ E).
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
- right;exact Site. }
destruct Choice as[Layout|Keep];[|exact(Keep R)].
exact(ordinary_scratch_step body(set_locals ls(dec_clock x))y en o M Inside
(YevK x y f args body ls rt o Mx(YqJ _ _ _ _ _ At EmptyAtEntry)Enter Layout Body End)Body R).
+exact(Move x _ eq_refl eq_refl eq_refl Px). }
apply(Get z);refine(Plan _ _ _(lr0 _ _)(Intro en M Init)Run _).
destruct r as[[]|];cbn in Flow|-*;auto.
Qed.
End Driver.

End ClearArea.
End Qcvt.

Module Qcvu.
Import QCo Qct.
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
Import Qb2 QbiR QbiQ QbiS QbQQ QY QT QU QZ Qap Qbh QaF QaU QQ Qu1 Qab QdA QJ QaV Qag QCo QcJ Qaa QaR Qaq QmE Qad Qbp Qct Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst.

Import QciI QMf Qcvt QcvW QcvY Qah Qir.
Import HostMemory.
Import Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Driver.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(QcvW.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).

Definition ordinary_publications(entry:S):=forall x fin hp len v,
reached(Yh guestFn_create_finish)entry(Yh guestFn_set_code)x ->
YXQ bs tx msg fence first x ->
Ya x(strlit "code")hp ->Ya x(strlit "code_len")len ->
w2n len<=65536 ->w2n hp+w2n len<=w2n Yz ->
evaluate(Yh guestFn_set_code,x)=(Some(panSem.Return v),fin) ->lower<=clock fin ->
Yaw x ->G x ->G fin.

Theorem ordinary_deposit(entry last:S)child r:
mapped entry ->owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->
YF entry child ->YH child ->
(forall v,r=Some(panSem.Return v) ->Yi00 entry bs tx msg fence first child/\Yaw entry/\ordinary_publications entry) ->
evaluate(Yh guestFn_create_finish,entry)=(r,last) ->
Yaf r ->lower<=clock last ->G entry ->G last.
Proof.
intros M Owned Room Active ChildPlaced Targets Run Flow Time(Reg&Cold&Cache).
pose proof(proj1 Reg)as(hp&os&fs&warm&H&Al&Cap&_).
destruct r as[[| | | |ret|tag err|event]|];try contradiction.
- destruct(Targets ret eq_refl)as((pm&key&Ch&Ms&Cell&Above&Held) &Links&Publish).
destruct(YgrK entry last child pm ret M Active Ch Ms Run)
as(len&c&done_&Visit&Narg&Small&_&Msg&_&Fee&Install&Back).
pose proof(path_mapped _ _ _ _ M Visit)as Mc.
assert(Hc:Yo c hp)by(unfold Yo;rewrite(proj1 Fee);exact H).
destruct(YgrM c done_ hp len ret Mc Hc Cap Narg Small Install)
as(x&y&rv&Site&Code&Len&Limit&Fr&Gl&Body&Close& (m&addr&LocalMsg&Addr&Read) &High).
unfold Ya in Msg,LocalMsg;rewrite Msg in LocalMsg;injection LocalMsg as<-.
pose proof(YYY entry c x child _ _ ChildPlaced Fee Fr)as Step.
assert(E:addr=key).
{ destruct(YgrJ entry c x child _ Fee Gl High)as(_&Keep).
unfold Yj in Read,Cell;rewrite Keep in Read.
- rewrite Cell in Read;now injection Read.
- pose proof(proj1 ChildPlaced);lia.
- intros i I Eq;apply(f_equal w2n)in Eq;cbn in I.
assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity).
destruct ChildPlaced as(_&Roof&_);rewrite(Yq child i)in Eq by lia;lia. }
subst addr.
assert(OwnedKey:YXQ bs tx msg fence first x).
{ destruct(Yhzz entry bs tx msg fence first key Held)as(wide&Tables&Query).
exists key,wide;split;[exact Addr|split;[|exact Query]].
destruct Step as[Ptr Top Align Size BG TG Dom Byte Older].
exact(YFz entry x bs tx msg fence first _ _ wide Tables Ptr Top Align Size BG TG Dom Byte Older). }
pose proof(Yn _ _ _ _ _ _ Visit Site)as Hit.
pose proof(YaO _ _ _ _ Hit)as T;rewrite Run,Body in T;cbn[snd]in T.
assert(Rx:Ybs x bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)).
{ refine(YgG entry x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M Reg Owned Room Step _ _);
rewrite Gl,(proj1 Fee),FLOOKUP_UPDATE;reflexivity. }
assert(Ws:FLOOKUP(globals x)(strlit "ws")=FLOOKUP(globals entry)(strlit "ws"))by(rewrite Gl,(proj1 Fee),FLOOKUP_UPDATE;reflexivity).
pose proof(Publish x y hp len rv Hit OwnedKey Code Len Small Limit Body ltac:(lia)
(Yty entry x bs tx msg fence first owns _ _(proj1 Reg)Step Links)
(conj Rx(packet_cache_open start entry x _ _ bs pl rows n bo arr tx log buf msg fence first packet Step Ws Cold Cache)))as Py.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
destruct(evaluate_invariants _ _ _ _ Install)as(Di&_&Bi&_).
assert(Eq:Yy last=Yy y)by(rewrite<-Back;exact(f_equal(@Yy _)Close)).
injection Eq as Mem Globals.
pose proof(proj1(proj1 Py))as(top&_&_&_&Top&_).
refine(ordinary_keep start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
Owned Room y last top(YQ _ _ _ _ Body(path_mapped _ _ _ _ M Hit))Top _ _ _ _ Py).
+rewrite D,<-(f_equal(@memaddrs _ _)Close:memaddrs done_=memaddrs y),Di,(proj2 Mc),(proj2 M);reflexivity.
+rewrite B,<-(f_equal(@be _ _)Close:be done_=be y),Bi,(Qbh.reached_byte_order _ _ _ _ Visit);reflexivity.
+now rewrite Globals.
+split;intros;[now rewrite Globals|now rewrite Mem].
- change(tag=strlit "EvmErr")in Flow;subst tag.
destruct(Yirz entry last child hp err M Active ChildPlaced H Al Cap Run)as(Step&A&I&W).
split.
+exact(YgG entry last _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp M Reg Owned Room Step A I).
+exact(packet_cache_open start entry last hp hp bs pl rows n bo arr tx log buf msg fence first packet Step W Cold Cache).
Qed.
End Driver.

End ClearArea.
End Qcvu.

Module Qcvv.
Import Qchq Qia Qao QU QN QaJ QaX QJ Qab Qf4.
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
Import Qb5P QbB Qcm Qa4 Qbe Qps Qb4 Qjo QaD Qcg Qaa Qaf Qac Qae Qap Qat QaE Qiv.
Import HostMemory.
Import Qcvm QcvW Qir QcvY Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcvn Qd1 Qb8j QwA Qh0 QhB QIe Qcvo QcI QkK QaA Qgd Qar QT QdC QbG QSD QGX Qxs QQ Qab QdW Qao QJ QfT QcZ9 QcYp QcYq Qp7 Qb8g QcJ QiI QN Qam QadN Qct.
Open Scope N_scope.

Import alignment.
Import Qcvq Qcvp Qcvr QcZB.
Section Driver.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(QcvW.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Done s:=(process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.


Definition replay_data(call:S):=
Yaw call/\YyI call dir(w2n tx) /\cache_journal_clear call bs arr tx log/\
exists address,YjT call bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n tx).

Theorem ordinary_replay_call(call z:S)v:
mapped call ->
(forall b k,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b k ->owns b k) ->
YbM bs tx log bo arr floor ->
evaluate(Yh guestFn_state_restore,call)=(Some(panSem.Return v),z) ->
G call ->
(FLOOKUP(locals call)(strlit "snap")<>FLOOKUP(globals call)(strlit "journal_n") ->replay_data call) ->
G z.
Proof.
intros Ms Base Bounds Ev Gc Replay.
destruct(classical_dec(FLOOKUP(locals call)(strlit "snap")=FLOOKUP(globals call)(strlit "journal_n")))as[Eq|Ne].
- pose proof(YdE7 call z v Eq Ev)as ->.
exact(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns call(empty_locals call)eq_refl Gc).
- pose proof(Replay Ne)as Direct.
destruct Direct as(Links&Limit&Clear&address&Live).
destruct Gc as(R&Cold&Cache).
split.
+pose proof(Yice bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
call z address Ms Links Bounds Live(proj2 R)Limit)as Separate0.
destruct(Y1R call z _ Ev)as(last&W&_& ->).
destruct(YibU bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
call(empty_locals last) (fun b len K=>Base b len(or_introl K))Separate0 call last eq_refl eq_refl W)
as(addr&prior&Seed&Steps).
apply(Yf9 last(empty_locals last)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl).
exact(YibM bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
call last addr prior Base Room Ms Links Bounds Seed W R Steps).
+destruct Live as(prior&Live&Floor).
exact(restore_ordinary_cache start call z bs pl rows n bo arr tx log buf address msg fence first floor packet v prior
Ms Links Bounds Live Floor Clear Ev Cache Cold).
Qed.
End Driver.

End ClearArea.
End Qcvv.

Module Qcvw.
Import Qat QaE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QhF Qpf Qw7 QoG QZ Qvw Qcd Qac Qb9 Qn6 QN Qaq Qas Qkj QsX Qad Qcj QcL.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst Yi.


Import QcM Ql7 Qjg QeW QaI QaR.

Import Qol Qah Qa3 QU QmW ProtectedGlobal Qaur QQ QY Qd5 Qan.
Import pan_commonProps.


Import Qchj QFF Qauu.
Import list.


Import Qchk Qchl Qbj QJ Qac Qab Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QavP QadL QadM QadK QadN QBD Qdk QaF Qai Qap Qa3 ProtectedGlobal Qah QfF QU QaB QG QQ Qab QN QT Qaf QJ Qag Qac Qaa.
Open Scope N_scope.
Local Opaque evaluate.


Import Q3X QavR QcGf Qar QT QdC QSD QGX Qxs QaU QQ Qab QdW Qao QJ QcZB QcZ8 Qb8g QcJ QN Qaq Qad Qam QadN Qct.
Open Scope N_scope.

Import alignment.

Import Qb8f Qb4H Qb6 Qb4C QaS Qqp QQL Qchj.

Import Qcvp Qbld QcvT Qn7 Qir QbDE QhE Qb8 QfJ QaA.

Theorem ordinary_access_cache(start s t:S)bs pl rows n bo arr tx log buf msg fence first packet child h ac sk rv:
mapped s ->Ya s(strlit "child")child ->YH child ->
YeT s h child ac sk ->Ybg s child msg ->
evaluate(Yh guestFn_rollback_child_access,s)=(Some(panSem.Return rv),t) ->
Ym6 s bs pl rows n bo arr tx log buf msg fence first ->
process_cache_exit start s bs arr tx msg fence first packet ->
Ym6 t bs pl rows n bo arr tx log buf msg fence first/\
process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros M Ch Fr Access Links Run(world&item&Gaps&Place&Cache&Sep&Tables)
(w&q&owns&bytes&Region&MsgGap&Owned&End&Work&Loc&Live&Gap&Apart&Old).
destruct(live_cache_unique s world item w q Cache Live)as(<- & <-).
set(X:=Ymo w q bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
assert(Bs:X bs 80)by(left;left;left;left;auto).
assert(Tx:X tx 72)by(left;left;right;auto).
assert(Msg:X fence(w2n first-w2n fence))by(left;right;auto).
destruct(YaN YI(Yh guestFn_rollback_child_access)s)as(k&Eff).
destruct(YfSY s t bs tx msg fence first X child h ac sk rv k
M Ch Fr Access Links Tables Bs Tx Msg Run Eff)as(_&New&Keep&_).
set(Both:=fun b len=>X b len \/owns b len).
pose proof(Yid s bs tx msg fence first X owns Tables Old)as All.
pose proof(proj1(proj2(YfSY s t bs tx msg fence first Both child h ac sk rv k
M Ch Fr Access Links All(or_introl Bs)(or_introl Tx)(or_introl Msg)Run Eff)))as NewAll.
assert(Keys:forall key,FLOOKUP(globals t)key=FLOOKUP(globals s)key).
{ intro key;refine(YbG key _(Ybx key 12)_ _ s t _(proj1 M)Run);vm_compute;reflexivity. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
destruct Cache as(hp&Ptr&Al&Max&Low&Ready).
assert(Current:YaC t w q).
{ exists hp;split;[unfold Yo;now rewrite Keys|].
refine(conj Al(conj Max(conj Low(Yis s t hp hp w q Ready(N.le_refl _) (Keys _)Dom Byte _)))).
intros b len a C A;exact(Keep b len a(or_intror C)A). }
assert(Placed:Ycd t w bs).
{ destruct Place as(lo&hi&Minimum&Forest).
exists lo,hi;split;[exact Minimum|].
apply(YgGU s t w bs lo hi hp q Forest Ready).
intros a A B Diff;exfalso;apply Diff.
apply(Keep(n2w 88)(w2n bs+80-88)a).
- left;left;left;right;right;right;right;right;auto.
- unfold YB;change(w2n(n2w 88:word 64))with 88;unfold sourceBase in Low;lia. }
split.
- exists w,q;exact(conj Gaps(conj Placed(conj Current(conj Sep New)))).
- exists w,q,Both,bytes;refine(conj(or_intror Region)(conj MsgGap(conj(or_intror Owned)
(conj End(conj Work(conj Placed(conj Current(conj Gap(conj _ NewAll))))))))).
intros b len Reg Up;destruct(Apart b len Reg Up)as(Safe&O);exact(conj Safe(or_intror O)).
Qed.

End ClearArea.
End Qcvw.

Module Qcvx.
Import Qad Q3X QoA QZ Qan Qae Qap Qat QaE QhE Qb8.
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
Import Qcvm Q3X QcvW Qir QcvY Qah Qbp QoA.
Import HostMemory.
Import Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcvn Qd1 Qb8j QwA Qh0 QhB QIe Qcvo QcI QkK QT Qog QU QcR QbF Qap QakE QakF Qak QaF QaU QQ QTG Qhz QaE QdW QbD QJ QcTh QvV Q7s QcJ Qb5A Q8f QayZ Qbj QN Qaq QvN Qat Qad Qct.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import alignment.
Import Qcvt.
Section Driver.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(QcvW.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Done s:=(process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.



Local Abbreviation step x y:=(G x ->G y).
Definition reuse_case(call:S):=exists len cap,Ya call(strlit "n")len/\
eval call(Yba(strlit "ev")216)=Some(ValWord cap) /\len<>n2w 0/\w2n len<=w2n cap.

Lemma ordinary_retdata(x z:S)args body ls rt r ev:
mapped x ->YF x ev ->YH ev ->Ybh x ->
QJ.entry_call x(strlit "set_retdata")args body ls rt ->
let call:=set_locals ls(dec_clock x)in
(args<>[Var Local(strlit "empty");panLang.Const(n2w 0)] ->reuse_case call ->step call z) ->
evaluate(body,call)=(r,z) ->Yaf r ->step call z.
Proof.
intros M Ev Fr Ew Enter call Reuse Run Flow(Reg&Cold&Cache).
destruct Ew as(empty&Empty).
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
+destruct(Y6L call z ev empty rv Arg Ev Empty Run)as(Gl&W).
refine(ordinary_keep start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
Owned Room call z hp M Ptr Dom Byte _ _(conj Reg(conj Cold Cache))).
*now rewrite Gl.
*split;[intros;now rewrite Gl|intros a Low;apply W;apply Away;exact Low].
+destruct(YCi call ev 216 M Fr Ev ltac:(lia)eq_refl)as(cap&Cap).
destruct(N.lt_ge_cases(w2n cap)(w2n len))as[Grow|ReuseCase].
2:{ refine(Reuse _(ex_intro _ len(ex_intro _ cap(conj Arg(conj Cap(conj Nonzero ReuseCase))))) (conj Reg(conj Cold Cache))).
intros ->.
destruct(QarG.Ye4a x _ _ ls rt(proj1 M)Enter)as(src&size&Args&_&N2).
cbn[extra.OPT_MMAP]in Args;destruct(eval x(Var Local(strlit "empty")))in Args;[|discriminate].
injection Args as _ E;subst size;change(FLOOKUP ls(strlit "n")=Some(ValWord len))in Arg;exfalso;apply Nonzero;unfold ValWord in N2,Arg;congruence. }
pose proof(Ydgn call z len rv M Arg Run)as Len.
assert(Small:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Len;change(dimword 64)with 18446744073709551616;lia).
pose proof Fr as(Lo&Hi&_);change(w2n ev+280<=2965299200)in Hi.
destruct(Ydg4 call z ev hp len cap rv(proj1 M)Ev Ptr Max Lo ltac:(change(dimword 64)with 18446744073709551616;lia)Arg Cap Grow Small Run)
as(Keys&Bounds&Destination&Used&Capacity&W).
set(top:=Y9w hp len)in*.
assert(Keep:forall a,w2n a+8<=w2n hp ->memory z a=memory call a).
{ intros a Low;apply W;[now left|apply Away;change(w2n hp<=scratchStart)in Max;lia]. }
assert(Frame:table_heap_frame call z hp top).
{ constructor;[exact Ptr|unfold Yo;now rewrite Keys,FLOOKUP_UPDATE|
unfold top,Y9w,Yab;apply aligned_align|lia|now rewrite Keys,FLOOKUP_UPDATE|
now rewrite Keys,FLOOKUP_UPDATE|exact Dom|exact Byte|exact Keep]. }
split.
*refine(YgG call z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp top M Reg Owned Room Frame _ _);now rewrite Keys,FLOOKUP_UPDATE.
*refine(packet_cache_open start call z hp top bs pl rows n bo arr tx log buf msg fence first packet Frame _ Cold Cache).
now rewrite Keys,FLOOKUP_UPDATE.
Qed.
End Driver.

End ClearArea.
End Qcvx.

Module Qcvy.
Import Qad Q3X QoA QZ Qan Qae Qap Qat QaE QhE Qb8.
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
Import Qcvm Q3X QcvW Qir QcvY Qah Qbp QoA.
Import HostMemory.
Import Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcvn Qd1 Qb8j QwA Qh0 QhB QIe Qcvo QcI QkK Qcvt Qcvx.
Section Driver.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(QcvW.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Done s:=(process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.



Local Abbreviation step x y:=(G x ->G y).
Definition ordinary_other(f:funname) (args:list(exp 64)) (call z:S) :=
if bool_decide(f=strlit "set_retdata")then
args<>[Var Local(strlit "empty");panLang.Const(n2w 0)] ->reuse_case call ->step call z
else if bool_decide(f=strlit "rollback_child_access")then
(~exists child,Ya call(strlit "child")child/\YH3(memory call)child 168 264/\YH3(memory call)child 176 272) ->step call z
else if bool_decide(f=strlit "incorporate_child_on_success")then
forall parent,YF call parent ->YH parent ->~Yeva call parent ->step call z
else step call z.

Definition ordinary_heavy_writers(en:S) :=
forall site f args x body ls rt r z,finish_allow f=true ->lreach Qcx.finish_body en site x ->YN site f args ->
QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->Yaf r ->lower<=clock z ->
match YzN f with
|finish_other=>ordinary_other f args call z
|finish_stack|finish_copy=>G call ->YOk x f args
|_=>True end.

Theorem ordinary_writers_from_heavy(en:S):
mapped en ->Ybh en ->
(exists kid rec parent,YF en kid/\FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) /\
memory en rec=panSem.Word parent/\YH kid/\YH parent) ->
ordinary_heavy_writers en ->
ordinary_finish_writers start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns en.
Proof.
intros M Empty(kid&rec&parent&HeadActive&Cur&Par&Fk&Fp)Calls site f args x body ls rt r z Pick Lex Here Enter call Body End Time.
pose proof(Calls site f args x body ls rt r z Pick Lex Here Enter Body End Time)as Site.
destruct(YzN f);try exact Site.
pose proof(Yac _ _ _ _ Lex)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(YbK _ _ _ _ _ _ _ _ _ At Here Enter)as Inside.
destruct(YfSD en x site kid rec parent(proj1 M)HeadActive Cur Par Fk Fp Lex)as(ev&Active&Placed).
unfold ordinary_other in Site.
destruct(bool_decide(f=strlit "set_retdata"))eqn:Rd.
- apply bool_decide_spec in Rd;subst f.
exact(ordinary_retdata start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
Owned Room x z args body ls rt r ev Mx Active Placed(YqJ _ _ _ _ _ At Empty)Enter Site Body End).
- destruct(bool_decide(f=strlit "rollback_child_access"))eqn:UndoAccess.
+apply bool_decide_spec in UndoAccess;subst f.
destruct(YcF x z(strlit "rollback_child_access")args body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)Enter Body End)as(rv& ->).
assert(B:body=Yh guestFn_rollback_child_access)by(rewrite(YDz _ _ _ _ _ _(proj1 Mx)Enter);vm_compute;reflexivity).
subst body.
lazymatch type of Site with(~?P0 ->_)=>destruct(classic P0)as[Matched|Different]end.
*destruct Matched as(child&Ch&Ac&St).
exact(ordinary_scratch_step start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room
_ call z en _ M Inside(YevR call z child rv Mx Ch Ac St Body)Body).
*exact(Site Different).
+destruct(bool_decide(f=strlit "incorporate_child_on_success"))eqn:Success;[|exact Site].
apply bool_decide_spec in Success;subst f.
destruct(YcF x z(strlit "incorporate_child_on_success")args body ls rt r(proj1 Mx)
ltac:(vm_compute;reflexivity)Enter Body End)as(rv& ->).
assert(B:body=Yh guestFn_incorporate_child_on_success)by(rewrite(YDz _ _ _ _ _ _(proj1 Mx)Enter);vm_compute;reflexivity).
subst body.
destruct(classic(Yeva call ev))as[Zero|Other].
2:{ exact(Site ev Active Placed Other). }
exact(ordinary_scratch_step start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room
_ call z en _ M Inside(proj1(Yevb call z ev rv Mx Active Placed Zero Body))Body).
Qed.
End Driver.

End ClearArea.
End Qcvy.

Module Qcvz.
Import QlD Qgd Qct Que Qcvu QcK5 QadN QGX Qam Qcvv QdC Qar QaA QbG Qcvw QciM QcZU Qb8 QmF QfT QcR Qdg QbB Qbe Qag Qeo Qao Qbq Qhz Q7y QdW Q0K QMu QAA QQF Qa2 Q7s QcVf QcVd Q78 Q7T QcVe QAs QOz.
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
Import QaA Qgd Qqp QUF Qar QY QhB Qd1 QU QdC QjB Qcx Qh0 QcZ QaX Qbe QbY QaU Qa4 QQ QaL Qab Qcu QJ Qac QcZ6 QcZI QlD QcZL Qmq Qp7 QcK6 Qjf Qiv QcQY Qie Qia QcJ Qaa QN Qaq Qct QcZM QcZN QG Qan QbG QcZO Q7b Q5n QeN Qkm Qap QMf Q3a QaV Qb6 QaR Qae Qbp QaF QT QcZS.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi.


Import QuN QcZT QwT QWp Q29 QwB QP6 Qbwa QkB Qq9 Qda Qai Qae Qaj Qd4.
Local Opaque guestAst.
Import Qcvy Qcvx QcvW QRK.
Import HostMemory.
Import Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Driver.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(QcvW.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Definition ordinary_rows_with(pub:S->Prop)(en:S) :=
forall site f args x body ls rt r z,finish_allow f=true ->lreach Qcx.finish_body en site x ->YN site f args ->
QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->Yaf r ->lower<=clock z ->
YzN f=finish_other ->f<>strlit "set_retdata" ->
if bool_decide(f=strlit "rollback_child_access")then
(~exists kid,Ya call(strlit "child")kid/\YH3(memory call)kid 168 264/\YH3(memory call)kid 176 272) ->
G call ->Ye3 dir(w2n arr+128) (w2n tx)owns call/\
(forall kid,YF en kid ->Ybg call kid msg)
else if bool_decide(f=strlit "incorporate_child_on_success")then
forall ev,YF call ev ->YH ev ->~Yeva call ev ->G call ->
G z
else if bool_decide(f=strlit "state_restore")then
G call ->FLOOKUP(locals call)(strlit "snap")<>FLOOKUP(globals call)(strlit "journal_n") ->
replay_data bo arr pl rows n bs msg tx log buf dir fence first call
else f=strlit "create_finish" ->G call ->forall v,r=Some(panSem.Return v) ->
(forall kid rec,YF en kid ->FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) ->
Yi04 en bs tx msg fence first kid rec) /\
Yaw en/\pub call.

Definition ordinary_row_writers:=
ordinary_rows_with(ordinary_publications start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns).

Lemma ordinary_rows_resolve(pub:S->Prop) (en:S):
mapped en ->ordinary_rows_with pub en ->
(forall call,reached Qcx.finish_body en(Yh guestFn_create_finish)call ->pub call ->
ordinary_publications start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns call) ->
ordinary_row_writers en.
Proof.
intros M Rows Resolve site f args x body ls rt r z Allow Lex Here Enter call Eval End Cut Kind Diff.
pose proof(Rows site f args x body ls rt r z Allow Lex Here Enter Eval End Cut Kind Diff)as Req.
destruct(bool_decide(f=strlit "rollback_child_access"));[exact Req|].
destruct(bool_decide(f=strlit "incorporate_child_on_success"));[exact Req|].
destruct(bool_decide(f=strlit "state_restore"));[exact Req|].
intros Name Live v Ret;destruct(Req Name Live v Ret)as(Rec&Links&Pub).
split;[exact Rec|split;[exact Links|];apply Resolve;[|exact Pub]].
subst f;pose proof(Yac _ _ _ _ Lex)as Visit.
pose proof(path_mapped _ _ _ _ M Visit)as Mx.
assert(B:body=Yh guestFn_create_finish)by(rewrite(YDz _ _ _ _ _ _(proj1 Mx)Enter);vm_compute;reflexivity).
subst body;exact(reached_child _ _ _ _ _ _ Visit(YdJx site _ args x _ ls rt Here Enter)).
Qed.

Definition ordinary_parent_layout(fin:S)child rec parent prev:=
YEK fin child rec parent prev/\Yj fin parent 216=panSem.Word(n2w 0) /\
(forall sn mid,lreach(Yh guestFn_finish_child)fin Ycr sn ->Yl sn=Yl fin ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") ->evaluate(Ycr,sn)=(None,mid) ->
Yj mid parent 216=panSem.Word(n2w 0)).

Lemma ordinary_writers_from_rows fin child rec parent prev:
(forall b k,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b k ->owns b k) ->
YbM bs tx log bo arr floor ->w2n msg+176<=w2n packet ->
ordinary_parent_layout fin child rec parent prev ->
ordinary_row_writers fin ->
ordinary_heavy_writers start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns fin.
Proof.
intros Base Bounds Room(Facts&Zero&Creation)Rows.
assert(Bs:owns bs 80)by(apply Base;left;left;left;left;auto).
assert(Tx:owns tx 72)by(apply Base;left;left;right;auto).
assert(Msg:owns fence(w2n first-w2n fence))by(apply Base;left;right;auto).
pose proof Facts as(rd&cp&hp&ew&base&sp&cap&fp&H0&H1&H2&H3&H4&H5&H6&H7&H8&H9&H10&H11&H12&H13&H14&H15&H16&H17&H18&H19&H20&H21&H22&H23&H24&H25&H26&H27&H28&H29&H30&H31&H32&H33&H34&H35&H36&H37&H38).
intros site f args x body ls rt r z Allow Lex Here Enter call Eval End Cut.
destruct(YzN f)eqn:Kind;try exact Logic.I.
- pose proof(YhIF _ Kind)as Name;subst f;intros _;unfold YOk;rewrite Kind.
destruct(Yg7z fin x site args rec parent prev hp ew H1 H3 H5 H7 H11
(or_introl Zero)H10 H9 H15 H16 H17 H31 H32
(fun sn mid A B C R=>match H33 sn mid A B C R with conj Pl(conj Room(conj Heap _))=>conj Pl(conj Room Heap)end)
H34 H35 Lex Here)as(Parent&_&Write).
exists parent;auto.
- pose proof(YhIG _ Kind)as Name;subst f;intros _;unfold YOk;rewrite Kind.
exact(YevM x z args body ls rt r(path_mapped _ _ _ _ H1(Yac _ _ _ _ Lex))Enter Eval End
(Yg7h fin x site args rec parent H1 H3 H4 H7 H25 H30 Lex Here)).
- destruct(decide(f=strlit "set_retdata"))as[->|Diff].
2:{ pose proof(Rows site f args x body ls rt r z Allow Lex Here Enter Eval End Cut Kind Diff)as Req.
destruct(bool_decide(f=strlit "rollback_child_access"))eqn:Roll.
2:{ destruct(bool_decide(f=strlit "incorporate_child_on_success"))eqn:Merge.
2:{ destruct(bool_decide(f=strlit "state_restore"))eqn:Undo.
2:{ assert(Name:f=strlit "create_finish").
{ apply NNPP;intro No.
assert(Other:f<>strlit "state_restore")by(intros ->;discriminate Undo).
pose proof(YidX f Allow Kind Other No)as Light.
unfold YidW in Light;rewrite Roll,Merge in Light.
destruct(bool_decide(f=strlit "set_retdata"))eqn:Ret;[apply bool_decide_spec in Ret;contradiction|discriminate]. }
subst f;change(G call ->G z);intro Live.
pose proof(path_mapped _ _ _ _ H1(Yac _ _ _ _ Lex))as Mx.
destruct(YfSD fin x site child rec parent(proj1 H1)H2 H3 H4 H6 H7 Lex)as(ev&Active&Placed).
assert(B:body=Yh guestFn_create_finish)by(rewrite(YDz _ _ _ _ _ _(proj1 Mx)Enter);vm_compute;reflexivity).
subst body.
refine(ordinary_deposit start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
call z ev r Mx(Base _ _(or_intror(conj eq_refl eq_refl)))Room Active Placed _ Eval End Cut Live).
intros v Ret;destruct(Req eq_refl Live v Ret)as(Record&Links&Publish).
destruct(Yi05 fin x site args rec child bs tx msg fence first _ ls rt
(proj1 Mx)H3 H2(Record child rec H2 H3)Lex Here Enter)as(Child&Key).
change(YF x child)in Child;unfold YF in Active,Child.
rewrite Active in Child;injection Child as<-;refine(conj Key(conj _ Publish)).
destruct(Record ev rec H2 H3)as(kind&pm&Tag&Field&_).
destruct(Yi03 fin x site args rec kind ev pm H3 Tag H2 Field Lex Here)
as(_&_&Frame&_).
exact(Yce fin call Frame Links). }
apply bool_decide_spec in Undo;subst f.
pose proof(path_mapped _ _ _ _ H1(Yac _ _ _ _ Lex))as Mx.
destruct(YcF x z(strlit "state_restore")args body ls rt r
(proj1 Mx)restore_quiet Enter Eval End)as(rv& ->).
assert(B:body=Yh guestFn_state_restore)by(rewrite(YDz _ _ _ _ _ _(proj1 Mx)Enter);vm_compute;reflexivity).
subst body;change(G call ->G z);intro Live.
exact(ordinary_replay_call start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
Room call z rv Mx Base Bounds Eval Live(Req Live)). }
apply bool_decide_spec in Merge;subst f;exact Req. }
apply bool_decide_spec in Roll;subst f.
change((~exists kid,Ya call(strlit "child")kid/\YH3(memory call)kid 168 264/\YH3(memory call)kid 176 272) ->G call ->G z).
intros Different Live.
destruct(Req Different Live)as(Limit&Links).
destruct(Yidf fin x child rec parent prev site args body ls rt Facts Lex Here Enter Different)
as(Ch&_&h&ac&sk&Access&_).
pose proof(path_mapped _ _ _ _ H1(Yac _ _ _ _ Lex))as Mx.
destruct(YcF x z(strlit "rollback_child_access")args body ls rt r
(proj1 Mx)ltac:(vm_compute;reflexivity)Enter Eval End)as(rv& ->).
assert(B:body=Yh guestFn_rollback_child_access)by(rewrite(YDz _ _ _ _ _ _(proj1 Mx)Enter);vm_compute;reflexivity).
subst body;destruct Live as(Reg&Cold&Cache).
split.
- exact(Yis0 call bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet)owns(w2n arr+128) (w2n tx)z rv child h ac sk Mx Bs Tx Msg Ch H6 Access(Links child H2)Limit Eval Reg).
- exact(ordinary_access_cache start call z bs pl rows n bo arr tx log buf msg fence first packet child h ac sk rv
Mx Ch H6 Access(Links child H2)Eval Cold Cache). }
change(args<>[Var Local(strlit "empty");panLang.Const(n2w 0)] ->reuse_case call ->G call ->G z).
intros Nonliteral(len&room&Arg&Read&NZ&Fits).
destruct(YfSD fin x site child rec parent(proj1 H1)H2 H3 H4 H6 H7 Lex)as(ev&Active&Placed).
pose proof(Yidd fin x site args rec parent ev H1 H3 H5 H7 Zero H31
(fun ds a T E R=>proj1(H32 ds a T E R))Creation H34 Lex Here Active Nonliteral)as Empty.
pose proof(path_mapped _ _ _ _ H1(Yac _ _ _ _ Lex))as Mx.
rewrite(QRK.YSg call ev 216 _ Mx Placed Active ltac:(cbn;auto)Empty)in Read.
injection Read as<-;change(w2n len<=0)in Fits;exfalso;apply NZ;rewrite<-(n2w_w2n len);f_equal;lia.
Qed.
End Driver.

End ClearArea.
End Qcvz.

Module Qcw0.
Import QfJ QbR QdV Qar.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qcr QZ QaC QgO Qd5 QQ Qab Qbs Qgr Qac QJ QiX QaI QN Qaq Qad Qae.

Open Scope N_scope.

Import Qbj Qbb Qbd Qbt QcF Qdc QaW Qa5 QaR Qb9 QaQ Qfi.

Import QcZV QlD QcTh QayZ QcJ Qct Qes QbNi QcZo QcZm Qme QceY Qar QaA QrX.
Import HostMemory.
Import Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qas QOK QcM Ql7 Qn7 Q3X Qol QhF QNQ QZT QcL.
Import Parameters.


Import QciW QcCd Qb6 QiD Qb47 QciU.
Lemma success_cache_kept(start s t:S)hp top bs pl rows n bo arr tx log buf msg fence first packet
:
Yo s hp ->Yo t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yz ->
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
(forall a,Yis5 s bs a ->memory t a=memory s a) ->
Yb6 s t bs tx msg fence first ->
Ym6 s bs pl rows n bo arr tx log buf msg fence first ->
process_cache_exit start s bs arr tx msg fence first packet ->
Ym6 t bs pl rows n bo arr tx log buf msg fence first/\
process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros H Top Al Grow Dom Byte BG TG W Keep Frame
(world&item&Gaps&Place&Live&Journal&Group)
(u&q&owns&bytes&Region&MsgGap&Owned&End&Work&Placed&L&Gap&Apart&Tables).
destruct(live_cache_unique s world item u q Live L)as(-> & ->).
pose proof Live as(h&Ptr&_&_&Low&Old).
pose proof(Yc0 s hp h H Ptr)as ->.
assert(New:YaC t world item).
{ exists top;refine(conj Top(conj Al(conj(proj2 Grow)(conj Low
(Yis s t hp top world item Old(proj1 Grow)W Dom Byte _))))).
intros b len a Reg C;apply Keep;right;exists world,item,b,len;auto. }
assert(P:Ycd t world bs).
{ destruct Place as(lo&hi&Min&Forest).
pose proof Forest as(tab&_&_&_&_&Eq&Limit&_).
destruct Old as(_& (_&Slot) &Size&Room&_).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
exists lo,hi;split;[exact Min|].
apply(Yrg s t world bs lo hi(Yx item)Forest Eq Room).
intros;apply Keep;left;lia. }
split.
+exists world,item;exact(conj Gaps(conj P(conj New(conj Journal(Frame _ Group))))).
+exists world,item,owns,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Owned(conj End(conj Work(conj P(conj New(conj Gap(conj Apart(Frame _ Tables)))))))).
Qed.

End ClearArea.
End Qcw0.

Module Qcw1.
Import Qfv QcZH Qd5 QayZ.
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
Import QbJ QHg QbNi Q99 QT QU QOz QcR Qm0 Qap QfN QaF QbQe Qn5 QaU QRG QQ Qhz Qy0 QdW Q9K Qao QJ Qp7 QcJ QeN QN Qa2 Qb9p Q87 QLD Qct.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import Qcg QcQZ QcQC.
Import extra.
Import SourceSemantics.

Import QaA Qgd Qb6 Qar QbF Qd4 Qkz QRv QiD Qaz QaQ QciV Qcw0 Qia Qn7 Q3X Qir QbR Qb56 QbAU QbAV Qb47 QbAW QcJ QaI Qas Qaq QQ QG QN QJ Qaf Qaa Qab Qao Qa2 QU QcR QY Qap Qae QaO Qad QT.
Open Scope N_scope.
Import Qb47 Qb9g QbK Qll QaF Qm0 Qah QYq QbAa Qb9p QPV QLD QZ Qax QbAX Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation success:=(Yh guestFn_incorporate_child_on_success).
Local Definition merge_allow f:=existsb(fun k=>bool_decide(k=f))(map strlit["alloc";"trap_with"]++Yf8J).
Local Example YfDk:arena_check Yf8K success=true/\
forallb(fun key=>forallb(Qah.entry_ok key merge_allow)(functions guestAst) &&
Qah.keeps_key key merge_allow success)YfDU=true.
Proof. vm_compute;split;reflexivity. Qed.


Import QcZH QcZo QlD Qaa Qae QcZI QwT Qk8 QbI Qfv QayZ QiD.
Section Body.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).



Lemma ordinary_success(start en x z:state 64 HostMemory.HostMemory)child rec parent prev site args body ls rt r:
YEK en child rec parent prev ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
w2n(YE bs)+59<=w2n tx ->
lreach(Yh guestFn_finish_child)en site x ->YN site(strlit "incorporate_child_on_success")args ->
QJ.entry_call x(strlit "incorporate_child_on_success")args body ls rt ->
let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->Yaf r ->
Ybs call bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw call ->
Ye3 dir(w2n arr+128) (w2n tx)owns call ->
forall ev,YF x ev ->
(YH ev ->Yid5 bs tx msg fence first x ev) ->
(forall previous,YZC msg x[(ev,previous)]) ->
Ym6 call bs pl rows n bo arr tx log buf msg fence first ->
process_cache_exit start call bs arr tx msg fence first packet ->
Ybs z bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\
Ym6 z bs pl rows n bo arr tx log buf msg fence first/\
process_cache_exit start z bs arr tx msg fence first packet.
Proof.
intros Facts Cover KeyGap Lex Here Enter call Body End R Reads ev Active Packet Clear Cold Exit.
destruct Facts as(_&_&_&ew&_&_&_&_&_&M&Ev&Cur&_&Slot&_&Placed&Low&High&_&_&_&_&_&_&_&Emp&_).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Lex))as Mx.
assert(Empty:Ybh x)by exact(YqJ _ _ _ _ _(Yac _ _ _ _ Lex)(ex_intro _ ew Emp)).
assert(Args:Ya x(strlit "child")child/\YF x parent/\site=Ydd).
{ destruct(Yg99 en x site args Lex Here)as[Arm|(ds&P&_&Switch&_& -> &Eq)].
- destruct(Yg9A en x site args Lex Here Arm)as(sn&mid&ds&v&_&_&_&_&P&_&Switch&_& -> &Eq).
split;[|exact(conj(Switch rec parent Cur Slot)Eq)].
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[X|_];[vm_compute in X;discriminate X|].
rewrite(YSX en ds P);exact Ev.
- split;[unfold Ya;rewrite(YSX en ds P);exact Ev|exact(conj(Switch rec parent Cur Slot)Eq)]. }
destruct Args as(Ch&Actual& ->).
unfold YF in Actual,Active;rewrite Actual in Active;injection Active as<-.
destruct Here as(_& <-).
destruct(YcF x z(strlit "incorporate_child_on_success")_ body ls rt r(proj1 Mx)
ltac:(vm_compute;reflexivity)Enter Body End)as(rv& ->).
assert(B:body=success)by(rewrite(YDz _ _ _ _ _ _(proj1 Mx)Enter);vm_compute;reflexivity).
subst body.
assert(Name:Ya call(strlit "child")child).
{ pose proof Enter as(vs&A&Lk&_);rewrite(proj1 Mx)in Lk.
assert(Fn:FLOOKUP Yi(strlit "incorporate_child_on_success")=Some([(strlit "child",One)],(success,One)))by(vm_compute;reflexivity).
destruct(Yd1 _ _ _ _ _ _ _ _ Fn Lk)as(m& -> &Lm&_).
cbn[extra.OPT_MMAP eval]in A;unfold Ya in Ch;rewrite Ch in A;injection A as ->;exact Lm. }
assert(Handles:Yet x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ set(builder:=BuilderKeyBuffer buf).
assert(Rx:Yam x bs pl rows n bo arr tx log builder msg fence first).
{ exact(Ya1 call x bs tx msg fence first eq_refl _
(Yd0 call bs tx msg fence first owns _ Cover(proj1(proj1 R)))). }
split.
- exact(YvE x _ _ _ _ _ _ _ _ _ _ _ _ Rx(Yce call x eq_refl(proj2 R))KeyGap).
- split.
+exact(Yi1i x bs pl rows n bo arr tx log builder msg fence first Rx(Build_record_table 152 20 24 4)(or_introl eq_refl)).
+exact(Yi1i x bs pl rows n bo arr tx log builder msg fence first Rx(Build_record_table 160 52 56 4)(or_intror(or_introl eq_refl))). }

pose proof(proj1(proj1 R))as(hp&old&fresh&warm&L).
change(YF8 call bs tx msg fence first hp old fresh warm owns)in L.
pose proof L as(H&Al&Lim&_).
assert(Gap:w2n child+280<=w2n parent)by lia.

assert(Visit:reached Ydd x success call)by exact(reached_child _ _ _ _ _ _(reached_root _ _)(called_run _ _ _ _ _ _ _ Enter)).
destruct(Yf8L success call z hp _(proj1 YfDk)Mx H Al Lim Body Logic.I)as(top&Stop&Align&Grow).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
pose proof(Yis7 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns x z child parent ls rv hp old fresh warm
Mx Placed Gap Ch Name Actual Empty Handles(Packet Placed)Clear Cold L Cover Visit Body)as Keep.
assert(Keys:forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->
FLOOKUP(globals z)key=FLOOKUP(globals call)key).
{ intros key Inc;pose proof(proj1(forallb_forall _ _)(proj2 YfDk)key Inc)as OK.
apply andb_true_iff in OK as(Closed&Check);exact(Qah.Yap key merge_allow Closed(_,call)(proj1 Mx)Check _ _ Body). }
split.
- exact(proj1(YieG call z bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes hp top old fresh warm parent
Mx L(proj1 R) (proj2 R)Reads Stop Align Grow Keys Dom Byte(fun a A=>Keep a(or_introl A)))).
- refine(success_cache_kept start call z hp top bs pl rows n bo arr tx log buf msg fence first packet
H Stop Align Grow Dom Byte(Keys _(or_introl eq_refl)) (Keys _(or_intror(or_introl eq_refl)))_
(fun a A=>Keep a(or_intror A))_ Cold Exit).
+exact(Yap _ _(proj1 ws_pointer_after_init) (success,call) (proj1 Mx)eq_refl _ _ Body).
+refine(YZl call z bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp top old fresh warm _
Stop Align Grow(Keys _(or_introl eq_refl)) (Keys _(or_intror(or_introl eq_refl)))Dom Byte _).
*destruct L as(Ptr&A&Limit&BsEnd&TxEnd&Fence&Msg&Top&Bs&Ts&Bl&Tr&W&Gr&ND&Bounds).
unfold Ygl;do 13(split;[assumption|]).
split;[split;[|exact(proj2 Gr)]|exact(conj ND(fun b len S=>Bounds b len(Cover b len S)))].
intros q I0;destruct(proj1 Gr q I0)as(Ready&Sep);split;[exact Ready|].
intros b len d size S Reg;exact(Sep b len d size(Cover b len S)Reg).
*intros a A;apply Keep;left;left;left;left;exact A.
Qed.
End Body.

End ClearArea.
End Qcw1.

Module Qcw2.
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
Import QaA QkP Qbrr Qbfx QbrX QbiQ Qb6 Qqp Q82 QUF Qdg Qar QY QT QU QdC QjB Qcx QZ Qap QaF QQ QJ Qac Qag QcZg QcZt QcZe Q7b QMf QcK6 QCo Q5n QeN Qkm QaI QmS QN Qaq Qba Qgn QmE Qad Qbp Qct Qae Qaz QcQF.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Import Qb2 QbiR QbiQ QbiS QbQQ QY QT QU QZ Qap Qbh QaF QaU QQ Qu1 Qab QdA QJ QaV Qag QCo QcJ Qaa QaR Qaq QmE Qad Qbp Qct Qae.

Import Q6Q QcZS Qcij Qcd QcQF.
Import Qcik QcQU QlD QcZm Qbld QcM Q3X Qia QhF Qir QbR ProtectedGlobal Qah QjB QeG.
Lemma returned_merge_inputs(start en sn mid last:T)parent child message result lower
bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop):
mapped en ->YF en child ->YH child ->Y04 en child ->
Yaw en ->owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->
Ybs en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
YjI bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower Yqx ->
YjI bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower(history_setter_heap bs arr tx msg fence first) ->
YjI bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower(YisL start bs) ->
evaluate(Qcx.finish_body,en)=(result,last) ->lower<=clock last ->
returned_deposit en en mid child message ->
(exists target,Yj en message 32=panSem.Word target/\
w2n child+280<=w2n(message+n2w 32)%w/\YiF en bs tx msg fence first target) ->
Yl sn=Yl en ->evaluate(Ycr,sn)=(None,mid) ->
process_cache_exit start en bs arr tx msg fence first packet ->
Ye3 dir(w2n arr+128) (w2n tx)owns en ->
(forall t:T,(forall a,w2n child+280<=w2n a ->memory t a=memory en a) ->
(forall w q,YaC t w q ->YaC en w q) ->
forall previous,YZC msg t[(parent,previous)]) ->
(forall previous,YZC msg mid[(parent,previous)]) /\
Yaw mid/\Ye3 dir(w2n arr+128) (w2n tx)owns mid.
Proof.
intros M A Fr Order Links Owned Room Reg Publish Upper LowKeep Run Time Ret Target Eq Exec Exit Read Gap.
destruct(YisN start en mid last child message result lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
M A Fr Order Links Owned Room Reg Publish Upper LowKeep Run Time Ret Target)as(Caller&Below&Band&High).
assert(Ms:mapped sn)by(change(mapped(Yl sn));now rewrite Eq).
assert(Gl:globals sn=globals en)by exact(f_equal(@globals _ _)Eq).
split.
- refine(Gap mid High _).
intros other row Curr.
destruct Exit as(w&item&region&bytes&_&_&_&_&Space&Place&Cache&_).
pose proof Cache as(_&_&_&_&_&Key& (_&Slot) &_&RoomW&_).
pose proof Curr as(_&_&_&_&_&Key0&_).
pose proof(Yap _ _(proj1 ws_pointer_after_init)(Ycr,sn)(proj1 Ms)eq_refl _ _ Exec)as Ws.
change(FLOOKUP(globals mid)(strlit "ws")=FLOOKUP(globals sn)(strlit "ws"))in Ws.
rewrite Ws,Gl,Key in Key0;injection Key0 as<-.
assert(Same:item=row).
{ apply(YgxE en mid w item row Cache Curr).
destruct Place as(lo&hi&Min&tab&_&_&_&_&EqTab&Limit&_).
unfold Yj in Slot;rewrite EqTab in Slot;injection Slot as ->.
assert(Keep:forall b i,w2n w<=w2n b ->w2n b+i+8<=w2n bs ->
Yj mid b i=Yj en b i).
{ intros b i L U;unfold Yj;apply(Below w Space);
rewrite Yq by(pose proof(w2n_lt bs);lia);lia. }
intros[Bad|(i&I&Bad)];apply Bad;apply Keep;try cbn in I;lia. }
subst row;exact Cache.
- split;[exact Caller|].
destruct(YiIn en sn mid M Eq Exec)as(Dom&Grow).
destruct(evaluate_invariants _ _ _ _ Exec)as(_&_&Byte&_).
refine(YMb dir tx(w2n arr+128)owns en mid M Read _ Dom(eq_trans Byte(f_equal(@be _ _)Eq))_ _ Band).
+intros h H;destruct(proj1 Reg)as(h0&_&_&_&P&_&Max&_).
unfold Yo in H,P;rewrite H in P;injection P as<-.
destruct(Grow(w2n h)(ex_intro _ h(conj H(conj(N.le_refl _)Max))))as(top&Ptr&G&_).
exists top;auto.
+rewrite<-Gl;refine(Yap(strlit "bal_accounts")Yhh _(Ycr,sn)(proj1 Ms)_ _ _ Exec);vm_compute;reflexivity.
+rewrite<-Gl;refine(Yap(Yag false)Yhh _(Ycr,sn)(proj1 Ms)_ _ _ Exec);vm_compute;reflexivity.
Qed.

End ClearArea.
End Qcw2.

Module Qcw3.
Import QciH Q6n QcZE QlD QcZn QcZY QbQc Qbh QJa Qcvz Qgd Qct Que Qcvu QcK5 QadN QGX Qam Qcvv QdC Qar QaA QbG Qcvw QciM QcZU Qb8 QmF QfT QcR Qdg QbB Qbe Qag Qeo Qao Qbq Qhz Q7y QdW Q0K QMu QAA QQF Qa2 Q7s QcVf QcVd Q78 Q7T QcVe QAs QOz.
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
Import QaA Qgd Qqp QUF Qar QY QhB Qd1 QU QdC QjB Qcx Qh0 QcZ QaX Qbe QbY QaU Qa4 QQ QaL Qab Qcu QJ Qac QcZ6 QcZI QlD QcZL Qmq Qp7 QcK6 Qjf Qiv QcQY Qie Qia QcJ Qaa QN Qaq Qct QcZM QcZN QG Qan QbG QcZO Q7b Q5n QeN Qkm Qap QMf Q3a QaV Qb6 QaR Qae Qbp QaF QT QcZS.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi.


Import QuN QcZT QwT QWp Q29 QwB QP6 Qbwa QkB Qq9 Qda Qai Qae Qaj Qd4.
Local Opaque guestAst.
Import Qcvy Qcvx QcvW QRK.
Import HostMemory.
Import Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QciT Q6Q Qcw1 QcZH Qia Qar QaA Qaz Qcia QcZI Qcib Qcic Qbfx QcK5 QmE Qcw2 Qcij Q3X QcM.
Section Driver.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(QcvW.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).

Lemma child_rows_at_entry en child rec parent prev result last:
evaluate(Qcx.finish_body,en)=(result,last) ->lower+1<=clock last ->
Ye3 dir(w2n arr+128) (w2n tx)owns en ->
YbM bs tx log bo arr floor ->
Yico bs pl rows n bo arr tx log buf dir msg fence first en ->
(forall b len,owns b len ->88<=w2n b/\24<=len) ->
YEK en child rec parent prev ->
Yi06 en bs tx msg fence first ->Y04 en child ->
owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->
Ybs en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
YjI bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower Yqx ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
w2n(YE bs)+59<=w2n tx ->
Yaw en ->
Ybg en child msg ->
Yid7 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower ->
(forall t:S,(forall a,w2n child+280<=w2n a ->memory t a=memory en a) ->
(forall w q,YaC t w q ->YaC en w q) ->
forall previous,YZC msg t[(parent,previous)]) ->
process_cache_exit start en bs arr tx msg fence first packet ->
YjI bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower(history_setter_heap bs arr tx msg fence first) ->
YjI bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower(YisL start bs) ->
(forall site x args ls,lreach Qcx.finish_body en site x ->YN site(strlit "state_restore")args ->
replay_data bo arr pl rows n bs msg tx log buf dir fence first(set_locals ls(dec_clock x))) ->
ordinary_rows_with start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns(fun _=>True)en.
Proof.
intros Body Time Covered Bounds Seed Sizes Facts Frames Order Owned Room Reg Publish Cover KeyGap Links Child Packed Through Exit Heap LowKeep Replay
site f args x body ls rt r z Allow Lex Here Enter call Eval End Cut Kind Diff.
destruct(bool_decide(f=strlit "rollback_child_access"))eqn:Roll.
{ apply bool_decide_spec in Roll;subst f.
intros Changed Live.
pose proof Facts as(_&_&_&_&_&_&_&_&_&M&Active&_).
pose proof(Yac _ _ _ _ Lex)as Path.
pose proof(path_mapped _ _ _ _ M Path)as X.
pose proof(Qbh.reached_byte_order _ _ _ _ Path)as Byte.
assert(Site:Ye3 dir(w2n arr+128) (w2n tx)owns x/\Ybg x child msg).
{ destruct(Yg96 en x site args Lex Here)as[Arm|(ds&_&Mem&_&Keys& -> &_)].
2:{ exact(conj(YieC dir tx _ owns en ds M X Byte Mem Keys Covered)
(Ynu en ds child msg Mem Child)). }
pose proof(Yidj en x site args child Active Lex Here Arm)as Fail.
destruct(Yg97 en x site args Lex Here Arm)as(sn&mid&ds&v&At&Eq&Ch&Run&_&Mem&_&Keys& -> &_).
assert(Failed:Yj mid child 160<>panSem.Word(n2w 0)).
{ unfold Yj;rewrite<-Mem;exact Fail. }
assert(After:Ye3 dir(w2n arr+128) (w2n tx)owns mid/\Ybg mid child msg).
{ destruct(decide(FLOOKUP(locals sn)(strlit "kind")=Some(ValWord(n2w 2))))as[K|Other].
2:{ assert(Same:mid=sn).
{ destruct(FLOOKUP(locals sn)(strlit "kind"))as[value|]eqn:Kind0.
- exact(YfS2 sn mid value Kind0 ltac:(congruence)Run).
- rewrite(proj1 Q6n.creation_shape),evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite Kind0 in Run;discriminate. }
subst mid;exact(conj(Ynv _ _ _ _ en sn Eq Covered)
(Ynu en sn child msg(f_equal memory Eq)Child)). }
destruct(classic(Yj sn child 160=panSem.Word(n2w 0)))as[Zero|Dirty].
- exact(Yis4 en sn mid last child rec parent prev result lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
Facts Frames Order Bounds Links Child Seed Owned Room Reg Covered Publish Body ltac:(lia)At Eq K Zero(eq_trans Ch Active)Run Failed).
- pose proof Facts as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fr&_).
exact(proj2(Yiry en sn mid child bs pl rows n bo arr tx log buf dir msg fence first floor owns
M Bounds Links Child Fr Seed Sizes Covered Eq K(eq_trans Ch Active)Dirty Run)). }
destruct After as(C&L).
split;[|exact(Ynu mid _ child msg Mem L)].
assert(Sn:mapped sn)by(change(mapped(Yl sn));now rewrite Eq).
refine(YieC dir tx _ owns mid _(YQ _ _ _ _ Run Sn)X _ Mem Keys C).
rewrite Byte,(QJa.evaluated_byte_order _ _ _ _ Run).
exact(f_equal(@be _ _)(eq_sym Eq)). }
split;[exact(Ynv _ _ _ _ x call eq_refl(proj1 Site))|].
intros kid A;unfold YF in A;rewrite Active in A;injection A as<-.
exact(proj2 Site). }
destruct(bool_decide(f=strlit "incorporate_child_on_success"))eqn:Merge.
{ apply bool_decide_spec in Merge;intros e Act Fr Pop Live.
pose proof(Through en(fun _ _=>eq_refl) (fun _ _ L=>L))as EntryGap.
subst f;pose proof Facts as(_&_&_&_&_&_&_&_&_&M&Active&Cur&_&ReadParent&_).
assert(Prefix:forall sn mid,lreach Qcx.finish_body en Ycr sn ->
Yl sn=Yl en ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals en)(strlit "ev") ->
evaluate(Ycr,sn)=(None,mid) ->memory x=memory mid ->
(forall kid,FLOOKUP(globals en)(strlit "ev")=Some(ValWord kid) ->Yj mid kid 160=panSem.Word(n2w 0)) ->
(forall previous,YZC msg mid[(parent,previous)]) /\
Yaw mid/\Ye3 dir(w2n arr+128) (w2n tx)owns mid).
{ intros sn mid Path Eq Ch Run Mem Clean.
destruct(decide(FLOOKUP(locals sn)(strlit "kind")=Some(ValWord(n2w 2))))as[K|Other].
2:{ assert(Same:mid=sn).
{ destruct(FLOOKUP(locals sn)(strlit "kind"))as[value|]eqn:Kind0.
- exact(YfS2 sn mid value Kind0 ltac:(congruence)Run).
- rewrite(proj1 Q6n.creation_shape),evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite Kind0 in Run;discriminate. }
subst mid;split;[|exact(conj(Yce en sn Eq Links)(Ynv _ _ _ _ en sn Eq Covered))].
intro prev0;change(YZC msg(Yl sn) [(parent,prev0)]);rewrite Eq;apply EntryGap. }
destruct(YisF en sn mid child rec parent prev bs pl rows n bo arr tx log buf dir floor msg fence first owns
Facts Frames Bounds Links Child Seed(proj1 Reg)Sizes Covered Path Eq K(eq_trans Ch Active)Run(Clean child Active))
as(message&Ret&Target).
pose proof Facts as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fc&_).
exact(returned_merge_inputs start en sn mid last parent child message result lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
M Active Fc Order Links Owned Room Reg Publish Heap LowKeep Body ltac:(lia)Ret Target Eq Run Exit Covered Through). }
pose proof(YisE en x site args rec parent msg M Cur ReadParent EntryGap Lex Here
(fun sn mid Path Eq Ch Run Mem Cl=>proj1(Prefix sn mid Path Eq Ch Run Mem Cl))e Act)as Gap.
destruct(YisD dir tx(w2n arr+128)owns en x site args M Covered Links Lex Here
(fun sn mid Path Eq Ch Run Mem Cl=>proj2(Prefix sn mid Path Eq Ch Run Mem Cl)))as(Caller&Reads).
exact(ordinary_success bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns
start en x z child rec parent prev site args body ls rt r Facts Cover KeyGap Lex Here Enter Eval End
(conj(proj1 Live)(Yce x call eq_refl Caller)) (Ynv _ _ _ _ x call eq_refl Reads)e Act(fun _=>Packed site args x body ls rt r z Lex Here Enter Eval End Cut
(conj(proj1 Live)(Yce x call eq_refl Caller))e Act Fr Pop)
Gap(proj1(proj2 Live)) (proj2(proj2 Live))). }
destruct(bool_decide(f=strlit "state_restore"))eqn:Undo.
{ apply bool_decide_spec in Undo;subst f;intros _ _;exact(Replay site x args ls Lex Here). }
destruct Frames as(ev&slot&p&Ev&Slot&_&_&_&Record).
intros _ _ _ _;split;[|exact(conj Links I)].
intros kid k A K;unfold YF in A,Ev;rewrite Ev in A;injection A as<-.
rewrite Slot in K;injection K as<-;exact Record.
Qed.
End Driver.

End ClearArea.
End Qcw3.

Module Qcw4.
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


Import Q6Z Qn7 Qchj Ql7 Qb6 QaR Qas Qaq Qaz QaC QiD Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import QcXG Qk6 QhH Qfn.
Lemma ordinary_pin_return(start a b:S)bs pl rows n bo arr tx log buf msg fence first packet:
YiYJ a b bs pl rows n bo arr tx log buf msg fence first ->
YeP a b bs tx msg fence first ->
Ym6 a bs pl rows n bo arr tx log buf msg fence first ->
process_cache_exit start a bs arr tx msg fence first packet ->
Ym6 b bs pl rows n bo arr tx log buf msg fence first/\
process_cache_exit start b bs arr tx msg fence first packet.
Proof.
intros(ws&kb&X&Bundle&Keep)Pass
(world&item&Loc&_&Live&Journal&Group)
(u&q&owns&bytes&Fence&Gap&Owned&Size&Work&_&L&Clear&Other&Tables).
destruct(YXS bs pl rows n bo arr tx log buf msg fence first ws kb X a Bundle)as(stamp&Pin).
pose proof(proj2(Y6r bs pl rows n bo arr tx log buf msg fence first ws kb X stamp a Pin))as At.
destruct(Y6r bs pl rows n bo arr tx log buf msg fence first ws kb X stamp b(Keep stamp Pin))
as((_&next&addr&rows0& (Place&Prefix) &_) &New).
destruct(live_cache_unique a u q world item L Live)as(-> & ->).
destruct(live_cache_unique a ws(fst stamp)u q At L)as(-> & ->).
destruct(Pass _ Group)as(more&T&Incl).
split.
- exists ws,(fst stamp);exact(conj Loc(conj Place(conj New(conj Journal
(Yej b bs tx msg fence first _ _ T Incl))))).
- destruct(Pass _ Tables)as(wide&R&Sub).
exists ws,(fst stamp),owns,bytes.
exact(conj Fence(conj Gap(conj Owned(conj Size(conj Work(conj Place(conj New(conj Clear(conj Other
(Yej b bs tx msg fence first _ _ R Sub)))))))))).
Qed.

End ClearArea.
End Qcw4.

Module Qcw5.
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


Import Q6Z Qn7 Qchj Ql7 Qb6 QaR Qas Qaq Qaz QaC QiD Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Lemma ordinary_cache_motion(start s t:S)bs pl rows n bo arr tx log buf msg fence first packet frames:
88<=w2n bs ->w2n bs<=w2n arr ->w2n arr+128<=w2n tx ->
w2n msg+176<=w2n packet ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
process_cache_exit start s bs arr tx msg fence first packet ->
YeP s t bs tx msg fence first ->
Yq8 s t ->
YfC bs pl rows n bo arr tx log buf msg fence first t frames ->
Ym6 t bs pl rows n bo arr tx log buf msg fence first/\
process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros Low BA AT MP Ws
(world&item&owns&bytes&Fence&_&Owned&Size&Work&_&Live& (Gap&Area) &Old&Group)
Pass Motion((w&next&Loc&Place&New&NewGroup) &Journal&_).
pose proof Live as(_&_&_&_&_&Name&_).
pose proof New as(_&_&_&_&_&Name' &_).
rewrite Ws,Name in Name';injection Name' as<-.
split.
{ exists world,next;exact(conj Loc(conj Place(conj New(conj(Journal _ _ New)NewGroup)))). }
pose proof Group as(hp&_&_&_&H&_&_&_&TF&FM&MF&FH&_&_&_&_&_&_&_&Bounds).
specialize(Motion hp world item next H Live New).
destruct(Pass _ Group)as(more&T&Incl).
pose proof(Yid t bs tx msg fence first _ _ T NewGroup)as Joined.
exists world,next,(fun b k=>more b k \/Ymo world next bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b k),bytes.
refine(conj(or_introl(Incl _ _ Fence)) (conj _(conj(or_introl(Incl _ _ Owned)) (conj Size
(conj Work(conj Place(conj New(conj _(conj _ Joined))))))))).
- intros b len Seg;exact(proj2(proj2(Loc b len Seg))).
- split.
2:{ intros p len Piece;destruct(Area p len Piece)as((Lo&Fit&Hi) &Apart0).
split;[exact(conj Lo(conj Fit Hi))|].
exact(Motion p len Lo Fit ltac:(lia)Apart0). }
intros b len Seg.
assert(C:forall c k,YZ item c k ->YU bs(w2n arr+128-w2n bs)c k).
{ intros c k Sg;specialize(Gap c k Sg);unfold YU;lia. }
pose proof(Motion bs(w2n arr+128-w2n bs)Low ltac:(lia)ltac:(lia)C b len Seg)as Apart.
unfold YU in Apart;lia.
- intros b len Seg Upper;split;[|right;right;right;exact Seg].
destruct(Bounds _ _ Owned)as(Plo&_&Phi).
assert(C:forall c k,YZ item c k ->YU packet 96 c k).
{ intros c k Sg;destruct(Gap c k Sg)as[Early|Late].
- right;lia.
- pose proof(proj1(Old c k Sg Late))as Sep;unfold YU in*;lia. }
pose proof(Motion packet 96 Plo ltac:(lia)ltac:(lia)C b len Seg)as Apart.
unfold YU in*;lia.
Qed.

End ClearArea.
End Qcw5.

Module Qcw6.
Import Qcw4 QcXG QjT QcXE Qpu QnI QcgF QcgG QcgH Qf5 QcgI Q0o QjZ Qto QcgJ Qia QcgM Qm7 Quo QcgN Qmh Qef QdA QcgU QbM QgZ Qa8 QaU.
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
Import Qgd QfY QiF Qar QU QdC QdV Qb3 Qet QaJ QaX Qbe QbY QaF QoH Qa4 QaL QbP Qkz Qcu QqG Qcg QJ Qac Qag Qcbk QfT Qcbc Qmq Qjf Qiv QlZ QcJ QiI QN Qaq Qas QG Qba Qad Qct Qae QwN Qaz.
Import Qov BBCopy QbM.
Import Qcbn Qm7 Qia Qcby Qru Qef Qmh Qj1 QkC QaA QaR QaC QRv QxL Qaj Qcbz Qd1 QhB Qh0 Qab QQ Qap Qxh Qe4 Quv QcgZ Qwy QjA Qd0 Qan QdX QlD Qut QcgY Qcz Qau Qai QbG Qaa QcgV QkO Qe7 Qvd Qr3 QuN QrT Qfn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA QeC QfY QiF Qdg Qar Qb8 QhB Qd1 QU QdC Qh0 Qan QaJ QaX Qbe QaF QoH Qa4 QQ QaL Qcm Qai Qcu Qer Qew QdK QJ Qag QtQ QuG Qra Qov Qmq Qp7 Qjf Qiv Qso Qlg QqW QuQ Qu8 Qtx Qj1 QkC QkK QcJ Qcf Qcy QaR QN QhQ QG Qba Qaz Qct QtO Qe4 Qsv QfA Qq6 QdD Qie QrS Qlq QuV QrB Qae Qaj QjL Qga Qhl QbB Qab QT QaI Qrz QqX Qvj QuK Qvi QpS QuH QrU QaC Qr9 Qvm QcO Qkt.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qkv QwN QEe QcgW Qur QcgV QGa QxL QG Qap Qaz QaC Qac QcR.
Import SourceSemantics.

Import Qcw5 Qid Qfb Qb6 QbY Qb3 QcvW Qcvm QcWS QcWN QcVM QcWH QcWv QcWu Qru Qir Qah QlZ Q6Z QqW QrS QkP Qs6 Qkm QeN Qet QbR7 QbP Qm7 QcRp QcPX Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition ordinary_storage_entry(start head pre:S)bs pl rows n bo arr tx log buf dir msg fence first
(owns:word 64->N->Prop) (Live:S->Prop):=
Yhf start head bs pl rows n bo arr tx log buf msg fence first Live pre/\
YhP bs pl rows n bo arr tx log buf msg fence first pre/\
Yi4 head msg owns/\
exists sel,Ye3 dir(w2n arr+128) (w2n tx)sel pre/\
Ygj sel pre/\forall p len,sel p len ->owns p len.

Theorem ordinary_storage_dispatch input ctxt s0 k lower(head pre a b:S)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop) (op:word 8):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start YA a ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ygm start YA a ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->
YbM bs tx log bo arr floor ->w2n(YE bs)+64<=w2n log ->
(forall p len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop p len ->owns p len) ->
w2n msg+176<=w2n packet ->
QbB.driver_prefix head pre ->Yao Yar pre=true ->lower+1<=clock pre ->
Yl a=Yl pre ->Ycj a ->
((w2n op=84 \/w2n op=85 \/w2n op=255) \/List.In(w2n op)YnS) ->
(List.In(w2n op)YnS ->Y7 b bs tx msg fence first owns ->Yaw b ->
YiYJ a b bs pl rows n bo arr tx log buf msg fence first) ->
(w2n op=85 ->forall ev rec,Yay a ev rec ->YH ev ->w2n rec+104<=w2n ev ->YwT lower a ev rec) ->
(w2n op=255 ->forall ev rec,Yay a ev rec ->YH ev ->w2n rec+104<=w2n ev ->Yvt a ev rec) ->
eval a Yaq=Some(ValWord(w2w op)) ->evaluate(YA,a)=(None,b) ->lower<=clock b ->
let G:=QcvW.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in
ordinary_storage_entry start head pre bs pl rows n bo arr tx log buf dir msg fence first owns G ->
G a ->G b.
Proof.
intros D start M Site U P Out Nib Sp Pl Bounds Gap Base Room Prefix On Cut Eq Stack Kind Launch Writes Fields Fetch E Time G
(Heads&Storage&Query&sel&ReadSel&Clear&Pick)Live.
pose proof(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns a pre(eq_sym Eq)Live)as Pre.
pose proof Heads as(((ev&rec&tail&root&stack&X&Nest&Spill&_&_&Buf&_) &Keys) & (Full&Pack&Owned&Order0) & (Targets&_) &Journal).
destruct(YaM _ _ _ Nest)as((Fr&Space&_) &_).
assert(Entry:Yay a ev rec)by(change(Yay(Yl a)ev rec);now rewrite Eq).
pose proof(Journal Prefix Pre a Eq)as(Tables&Sponge&Bl&End&Warm&Core&Caller&Jname&Jcap).
pose proof Warm as(e&r&aa&ak&_&_&_&Links).
pose proof Links as((EvA&_) &T&_).
pose proof(proj1(proj1 Entry))as Active.
unfold YF in EvA,Active;rewrite Active in EvA;injection EvA as<-.
pose proof(proj1 X)as(Ev&Cur&_).
assert(Chain:YaK pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&Xi) &_).
pose proof(Yhg pre a root stack ev rec tail l Nest(f_equal(@Yy _)Eq)(f_equal(@memaddrs 64 _)Eq)Xi)as Xa.
pose proof(proj1(Yia start pre bs tx msg fence first Full Pack Owned))as AllRes.
pose proof(Yko pre a bs tx msg fence first _(f_equal(@memory 64 _)Eq)
(f_equal(@globals 64 _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)(proj2 AllRes ev rec tail Chain))as Res.
pose proof(proj1(proj1 Pre))as Rt.
assert(Target:YkZ bs tx msg fence first pre ev).
{ destruct(classic(YsM pre ev rec tail))as[Saved|Fresh].
- exact(YtT pre bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(Yt7 head pre bs tx msg fence first ev owns Query Rt
(Yt8 head bs msg pre ev rec tail Targets Chain Fresh)). }
pose proof(Yh2 bs pl rows n bo arr tx log buf msg fence first pre a _ Eq(Storage ev rec tail Chain))as Old.
assert(BufA:Yad a ev)by(change(Yad(Yl a)ev);now rewrite Eq).
pose proof(YcD pre ev rec X)as Small.
pose proof(proj2(Yia start pre bs tx msg fence first Full Pack Owned)ev rec tail Chain ev rec(or_introl eq_refl))as Log.
assert(Ca:YaK a ev rec tail).
{ pose proof(proj1 Entry)as(Ev0&Cur0&_).
exact(conj Ev0(conj Cur0(Yip pre a ev rec _(f_equal(@memory 64 _)Eq)Spill))). }
pose proof(Yh7 a _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
assert(Order:Yaj bs tx).
{ pose proof T as(ptr&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&SizeM&First&_).
split;[apply YlF|];lia. }
assert(Handler:forall wide:word 64->N->Prop,(forall p len,owns p len ->wide p len) ->
YWq bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)wide a op lower).
{ intros wide Incl.
destruct Kind as[Byte|Start].
2:{ assert(Cases:(w2n op=240 \/w2n op=245) \/ (w2n op=241 \/w2n op=242) \/ (w2n op=244 \/w2n op=250)).
{ unfold YnS in Start;cbn[List.In]in Start;intuition congruence. }
destruct Cases as[Paid|[Paid|Quiet]].
{ pose proof(Yiov(w2n op)input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak
root stack ws dir floor packet stop wide sel D
Site Fetch E Xa Fr Space(proj2 Links)U P
BufA(YfT bs tx msg fence first pre a ev Eq Target)Paid Time Bl Gap End Old
Ca Nest Res(Ysy pre a bs tx msg fence first ev Eq Log)
(Yyo pre a msg Eq Pack)(YAN pre a bs tx msg fence first Eq Owned)
(conj Jname Jcap) (conj Sponge(conj Order Handles))
(fun p len R=>Incl p len(Base p len R)) (fun p len R=>Incl p len(Pick p len R))Room Bounds
(Yibp sel pre a Eq Clear) (Ynv _ _ _ _ pre a Eq ReadSel)
Sponge Out Nib Sp Pl
)as Handler.
unfold YWq.
destruct Paid as[Q|Q];rewrite Q in Handler|- *;cbn[Y6v];cbv zeta.
- intros ls rt res z Enter At Run Good Tz(Reg&_).
assert(Name:Ynw(strlit "op_create")=Yh(Yaz 240))by(vm_compute;reflexivity).
rewrite Name in At,Run;exact(Handler _ z res At eq_refl Run Good Reg).
- intros ls rt res z Enter At Run Good Tz(Reg&_).
assert(Name:Ynw(strlit "op_create2")=Yh(Yaz 245))by(vm_compute;reflexivity).
rewrite Name in At,Run;exact(Handler _ z res At eq_refl Run Good Reg). }
{ pose proof(Yiow(w2n op)input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak
root stack ws dir floor packet stop wide sel D
Site Fetch E Xa Fr Space(proj2 Links)U P
BufA(YfT bs tx msg fence first pre a ev Eq Target)Paid Time Bl Gap End Old
Ca Nest Res(Ysy pre a bs tx msg fence first ev Eq Log)
(Yyo pre a msg Eq Pack)(YAN pre a bs tx msg fence first Eq Owned)
(conj Jname Jcap) (conj Sponge(conj Order Handles))
(fun p len R=>Incl p len(Base p len R)) (fun p len R=>Incl p len(Pick p len R))Room Bounds
(Yibp sel pre a Eq Clear) (Ynv _ _ _ _ pre a Eq ReadSel)
Sponge Out Nib Sp Pl
)as Handler.
unfold YWq.
destruct Paid as[Q|Q];rewrite Q in Handler|- *;cbn[Y6v];cbv zeta.
- intros ls rt res z Enter At Run Good Tz(Reg&_).
assert(Name:Ynw(strlit "op_call")=Yh(Yaz 241))by(vm_compute;reflexivity).
rewrite Name in At,Run;exact(Handler _ z res At eq_refl Run Good Reg).
- intros ls rt res z Enter At Run Good Tz(Reg&_).
assert(Name:Ynw(strlit "op_callcode")=Yh(Yaz 242))by(vm_compute;reflexivity).
rewrite Name in At,Run;exact(Handler _ z res At eq_refl Run Good Reg). }
{ pose proof(Yiox(w2n op)input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak
root stack ws dir floor packet stop wide sel D
Site Fetch E Xa Fr Space(proj2 Links)U P
BufA Quiet Time Bl Gap End Old
Ca Nest Res(Ysy pre a bs tx msg fence first ev Eq Log)
(Yyo pre a msg Eq Pack)(YAN pre a bs tx msg fence first Eq Owned)
(conj Jname Jcap) (conj Sponge(conj Order Handles))
(fun p len R=>Incl p len(Base p len R)) (fun p len R=>Incl p len(Pick p len R))Room Bounds
(Yibp sel pre a Eq Clear) (Ynv _ _ _ _ pre a Eq ReadSel)
Sponge Out Nib Sp Pl
)as Handler.
unfold YWq.
destruct Quiet as[Q|Q];rewrite Q in Handler|- *;cbn[Y6v];cbv zeta.
- intros ls rt res z Enter At Run Good Tz(Reg&_).
assert(Name:Ynw(strlit "op_delegatecall")=Yh(Yaz 244))by(vm_compute;reflexivity).
rewrite Name in At,Run;exact(Handler _ z res At eq_refl Run Good Reg).
- intros ls rt res z Enter At Run Good Tz(Reg&_).
assert(Name:Ynw(strlit "op_staticcall")=Yh(Yaz 250))by(vm_compute;reflexivity).
rewrite Name in At,Run;exact(Handler _ z res At eq_refl Run Good Reg). }
}
destruct Byte as[IsSload|[IsStore|IsDestruct]].
- assert(Fetch84:eval a Yaq=Some(ValWord(n2w 84)))by(unfold w2w in Fetch;now rewrite IsSload in Fetch).
unfold YWq;rewrite IsSload;cbn[Y6v];cbv zeta.
intros ls rt res z Enter At Run Good Tz(Reg&_).
pose(call:=set_locals ls(dec_clock(Ya0 a(w2w op)))).
assert(Name:Ynw(strlit "op_sload")=Yh guestFn_op_sload)by(vm_compute;reflexivity).
rewrite Name in At,Run.
destruct(Yip2 input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak
ws dir floor packet stop wide sel D Site Fetch84 E Xa Fr Space(proj2 Links)U P Time BufA Old
Caller(YfT bs tx msg fence first pre a ev Eq Target)
Gap Bounds Room(fun p len R=>Incl p len(Base p len R)) (fun p len R=>Incl p len(Pick p len R))
(Yibp sel pre a Eq Clear) (Ynv _ _ _ _ pre a Eq ReadSel)
call z res At eq_refl Run Good Reg)as(St&Rz).
split;[exact Rz|exists ev,rec;exact(conj Fr(conj Small(conj Space(proj1(proj1(proj1 St))))) )].
- assert(Fetch85:eval a Yaq=Some(ValWord(n2w 85)))by(unfold w2w in Fetch;now rewrite IsStore in Fetch).
unfold YWq;rewrite IsStore;cbn[Y6v];cbv zeta.
intros ls rt res z Enter At Run Good Tz(Reg&_).
pose(call:=set_locals ls(dec_clock(Ya0 a(w2w op)))).
assert(Name:Ynw(strlit "op_sstore")=Yh guestFn_op_sstore)by(vm_compute;reflexivity).
rewrite Name in At,Run.
destruct(Yioz input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak
((ev,rec)::tail)ws dir floor packet stop wide sel D Site Fetch85 E Xa Fr Space(proj2 Links)U P
Caller(YfT bs tx msg fence first pre a ev Eq Target)Time Bl Gap End Old
(fun p len R=>Incl p len(Base p len R)) (fun p len R=>Incl p len(Pick p len R))Room Bounds
(Yibp sel pre a Eq Clear) (Ynv _ _ _ _ pre a Eq ReadSel)
Sponge Out Nib Sp Pl call z res At eq_refl Run Good Reg)as(Rz&St).
split;[exact Rz|exists ev,rec;exact(conj Fr(conj Small(conj Space St)))].
- assert(Fetch255:eval a Yaq=Some(ValWord(n2w 255)))by(unfold w2w in Fetch;now rewrite IsDestruct in Fetch).
unfold YWq;rewrite IsDestruct;cbn[Y6v];cbv zeta.
intros ls rt res z Enter At Run Good Tz(Reg&_).
pose(call:=set_locals ls(dec_clock(Ya0 a(w2w op)))).
assert(Name:Ynw(strlit "op_selfdestruct")=Yh guestFn_op_selfdestruct)by(vm_compute;reflexivity).
rewrite Name in At,Run.
destruct(Yioy input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak
root stack ws dir floor packet stop wide sel D
Site Fetch255 E Xa Fr Space(proj2 Links)U P
Caller(YfT bs tx msg fence first pre a ev Eq Target)Time Bl Gap End Old
Ca Nest Res(Ysy pre a bs tx msg fence first ev Eq Log)
(Yyo pre a msg Eq Pack)(YAN pre a bs tx msg fence first Eq Owned)
(conj Jname Jcap) (conj Sponge(conj Order Handles))
(fun p len R=>Incl p len(Base p len R)) (fun p len R=>Incl p len(Pick p len R))Room Bounds
(Yibp sel pre a Eq Clear) (Ynv _ _ _ _ pre a Eq ReadSel)
Sponge Out Nib Sp Pl
call z res At eq_refl Run Good Reg)as(Rz&St).
split;[exact Rz|exists ev,rec;exact(conj Fr(conj Small(conj Space St)))]. }
pose proof(path_mapped _ _ _ _ M Site)as Ma.
assert(Writer:List.In(w2n op)Yfw).
{ destruct Kind as[[->|[->| ->]]|Start];try(cbn;tauto).
destruct Start as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];cbn;tauto. }
assert(Transfer:forall wide:word 64->N->Prop,(forall p len,owns p len ->wide p len) ->
Y7 a bs tx msg fence first wide ->
Ybs b bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet(w2n stop-w2n packet) /\Yaw b).
{ intros wide Incl T0.
pose proof(handler_leaf bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)wide a op lower Ma Writer(Handler wide Incl))as Leaf.
exact(proj1(YiG7 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)wide a b op lower
Fetch Ma(Incl _ _(Base _ _(or_intror(conj eq_refl eq_refl))))Room Leaf E Time
(conj(conj(conj T0(proj2(proj1 Live)))Caller)Stack))). }
assert(Move:YeP a b bs tx msg fence first).
{ intros Q T0;pose proof(Yid a bs tx msg fence first owns Q(proj1(proj1 Live))T0)as Both.
eexists;split;[exact(proj1(proj1(Transfer _(fun _ _ H=>or_introl H)Both)))|intros;now right]. }
destruct(Transfer owns(fun _ _ H=>H)(proj1(proj1 Live)))as(Reg&Linked).
split;[exact Reg|].
destruct Kind as[Byte|Start].
2:{ exact(ordinary_pin_return start a b bs pl rows n bo arr tx log buf msg fence first packet
(Launch Start(proj1 Reg)Linked)Move(proj1(proj2 Live))(proj2(proj2 Live))). }
assert(Post:YfC bs pl rows n bo arr tx log buf msg fence first b((ev,rec)::tail) /\Yq8 a b).
{ destruct Byte as[IsRead|[Store|Destruct]].
- assert(ActiveAt:forall x,QbB.driver_prefix head x ->Yao Yar x=true ->lower<=clock x ->
YiX1 start head bs pl rows n bo arr tx log buf msg fence first G x ->
forall z,Yl z=Yl x ->
YlU bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first z).
{ intros x Past _ _((Lx& (_&_&_&J) &_) &_)z F.
destruct(J Past Lx z F)as(_&_&_&_&Act&_);exact Act. }
pose proof(YiUm input ctxt s0 k head lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
(YiX1 start head bs pl rows n bo arr tx log buf msg fence first G)D U P ActiveAt
(YiX2 start head bs pl rows n bo arr tx log buf msg fence first G lower))as Step.
destruct(Step pre Prefix On ltac:(lia) (conj(conj Pre(conj Heads Storage))(conj Keys Targets))a b op Eq Site Fetch E Time Move
ltac:(rewrite IsRead;cbn;intuition discriminate)root stack ev rec tail l Nest Chain AllRes Xa Buf IsRead)as(_&Obs&Keep).
unfold w2w in Fetch;rewrite IsRead in Fetch.
exact(YiWi input ctxt s0 k lower head pre a b ev rec bs pl rows n bo arr tx log buf msg fence first root stack tail l owns
D U P Site Eq Sponge Bl End Query Rt Chain Keys Targets Warm BufA Jname Pack Owned Caller Time Fetch E Move Nest Xa Res Old
(YiWs a b root stack ev rec tail l Nest Xa Obs Keep)).
- specialize(Writes Store ev rec Entry Fr Space).
unfold w2w in Fetch;rewrite Store in Fetch.
destruct(YiXh input ctxt s0 k lower head pre a b ev rec bs pl rows n bo arr tx log buf msg fence first root stack tail l owns
D U P Site Eq Sponge Bl End Query Rt Chain Keys Targets Core Warm BufA Jname Pack Owned Caller Time Writes Fetch E Move Nest Xa Res Old)as(_&Obs&Keep).
exact(YiXg input ctxt s0 k lower head pre a b ev rec bs pl rows n bo arr tx log buf msg fence first root stack tail l owns
D U P Site Eq Sponge Bl End Query Rt Chain Keys Targets Warm BufA Jname Pack Owned Caller Time Writes Fetch E Move Nest Xa Res Old
(YiWs a b root stack ev rec tail l Nest Xa Obs Keep)).
- unfold w2w in Fetch;rewrite Destruct in Fetch.
pose proof(Yk5 input ctxt s0 k a bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D Site Handles)as Layout.
pose proof T as(hp&_&_&_&Ptr&_).
destruct(YiYH input ctxt s0 k a b ev rec lower bs pl rows n bo arr tx log buf msg fence first root stack tail l hp
D U P Site Fetch E Time Layout(proj2(proj2(proj2 Links))) (YfT bs tx msg fence first pre a ev Eq Target)
Jname(Fields Destruct ev rec Entry Fr Space)Bl End Ca Nest Xa Ptr BufA Res(Ysy pre a bs tx msg fence first ev Eq Log)
(YEm pre a Eq Order0)(Yyo pre a msg Eq Pack)
(YAN pre a bs tx msg fence first Eq Owned)Move Old)as(_&Post&Motion).
exact(conj Post Motion). }
pose proof Bounds as(_&LB&BA&AT&_).
change(2701132496<=w2n bs)in Sponge.
exact(ordinary_cache_motion start a b bs pl rows n bo arr tx log buf msg fence first packet((ev,rec)::tail)
ltac:(lia)ltac:(lia)AT Room(Yap _ _(proj1 ws_pointer_after_init)(YA,a)(proj1 Ma)eq_refl _ _ E)
(proj2(proj2 Live))Move(proj2 Post)(proj1 Post)).
Qed.

End ClearArea.
End Qcw6.

Module Qcw7.
Import QfJ QbR QdV Qar.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qcr QZ QaC QgO Qd5 QQ Qab Qbs Qgr Qac QJ QiX QaI QN Qaq Qad Qae.

Open Scope N_scope.

Import Qbj Qbb Qbd Qbt QcF Qdc QaW Qa5 QaR Qb9 QaQ Qfi.

Import QcZV QlD QcTh QayZ QcJ Qct Qes QbNi QcZo QcZm Qme QceY Qar QaA QrX.
Import HostMemory.
Import Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qas QOK QcM Ql7 Qn7 Q3X Qol QhF QNQ QZT QcL.
Import Parameters.


Import QciW QcCd Qb6 QiD Qb47.

Import QbA Qcd.
 
Lemma cache_after_reserved_writes(start s t:S)bs pl rows n bo arr tx log buf msg fence first packet:
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
Yb6 s t bs tx msg fence first ->
(forall more,Y7 s bs tx msg fence first more ->
forall b l watch,more b l ->w2n arr+128<=w2n b ->YB b l watch ->
memory t watch=memory s watch) ->
(forall world,FLOOKUP(globals s)(strlit "ws")=Some(ValWord world) ->
Ya9 start world ->forall a,w2n world<=w2n a ->w2n a+8<=w2n bs ->
memory t a=memory s a) ->
Ym6 s bs pl rows n bo arr tx log buf msg fence first ->
process_cache_exit start s bs arr tx msg fence first packet ->
Ym6 t bs pl rows n bo arr tx log buf msg fence first/\
process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros Dom Byte W Frame Upper Below
(world&item&Gaps&Place&Live&Journal&Group)
(u&q&owns&bytes&Region&MsgGap&Owned&End&Work&Placed&L&Gap&Apart&Tables).
destruct(live_cache_unique s world item u q Live L)as(-> & ->).
pose proof Live as(h&Ptr&_&_&Low&Old).
pose proof Old as(Name& (_&Slot) &_&Fit&Ready).
pose proof Place as(lo&hi&Min&Forest).
pose proof Forest as(tab&_&_&_&_&Eq&Room&_).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
specialize(Below world Name Work).
assert(P:Ycd t world bs).
{ exists lo,hi;split;[exact Min|].
apply(Yrg s t world bs lo hi(Yx item)Forest Eq Fit).
intros;apply Below;lia. }
assert(New:YaC t world item).
{ destruct(Frame _ Group)as(top&os&fs&ws&H&Al&Max&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
assert(Bound:w2n(array_order(table_arrays_at item))+(YcZ(table_arrays_at item)+1)*8<=w2n top).
{ refine(proj2(proj2(Bounds(array_order(table_arrays_at item)) ((YcZ(table_arrays_at item)+1)*8)_))).
right;right;right;right;right;auto. }
assert(R:YbU s top world item).
{ destruct Old as(Nm&Slot0&Size&Older&Base&Width&Wide&Half&Ak&An&Ao&_&Shape).
exact(conj Nm(conj Slot0(conj Size(conj Older(conj Base(conj Width(conj Wide(conj Half(conj Ak(conj An(conj Ao(conj Bound Shape)))))))))))). }
exists top;refine(conj H(conj Al(conj Max(conj Low
(Yis s t top top world item R(N.le_refl _)W Dom Byte _))))).
intros b len a Reg C.
destruct Reg as[(-> & ->)|Seg].
- apply Below;unfold YB in C;lia.
- destruct(proj1 Gap b len Seg)as[Early|Late].
+pose proof(Yda s h item b len Ready Seg).
apply Below;unfold YB in C;lia.
+exact(Upper _ Group b len a(or_intror(or_intror Seg))Late C). }
split.
+exists world,item;exact(conj Gaps(conj P(conj New(conj Journal(Frame _ Group))))).
+exists world,item,owns,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Owned(conj End(conj Work(conj P(conj New(conj Gap(conj Apart(Frame _ Tables)))))))).
Qed.

End ClearArea.
End Qcw7.

Module Qcw8.
Import QfJ QfY Qcu QZ5 QcM Qgd Qaa Qfb QU QT QfN QZ QaR Qpu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qe7 BBCopy QbS2 QbS5 Qto Qbcd Qb6 QHg QY QgA Qet QcA QaJ QbY QbM QQ QbP Qab QjZ Qzg QJ Qac Qag QcRp Q7N Q0o QlZ QHC QeN Qkm QN QG Qad Qav.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters SourceSemantics.
Import Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import QbNn Qto Qdg QcR Qb3 Qap QaF QfT QvL QcgX QcgV Qbm.
Import lemmas.
Import asm.
Import list.
Import extra.


Import QcgY QcPX QcvW Qia QcWI Qfy Qn7 Ql7 Qjg QV5 QhF Qfn Q3X Qmq QcJ QaI Qar Qaz QaA Qaq Qad Qae Qcw7 QvV Qct.
Import ListNotations.

Definition ordinary_log_entry(start pre:S)bs tx msg fence first dir:=
Yaw pre/\Yuw start pre/\Yr5 pre msg/\
YrT pre bs tx msg fence first/\Y8 pre/\
YyI pre dir(w2n tx) /\
forall ev rec tail,YaK pre ev rec tail ->YZC msg pre((ev,rec)::tail).

Theorem ordinary_log_dispatch(start pre a b:S)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop) (op:word 8)lower:
mapped start ->reached QG.entry_call start YA a ->
List.In(w2n op)YmX ->Yl a=Yl pre ->
YbR start pre ->ordinary_log_entry start pre bs tx msg fence first dir ->
Yd8 a ->Ycj a ->
owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n(YE bs) ->
eval a Yaq=Some(ValWord(w2w op)) ->evaluate(YA,a)=(None,b) ->lower<=clock b ->
let G:=live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in
G a ->G b.
Proof.
intros M Site In Same Bank(Links&Full&Floor&Own&Arena&Limit&Gap)Copy Stack Owned Room Bound Fetch Call Cut G
(Reg& (world&item&Loc&Placed&Cache&Journal&Group) &
(u&q&more&bytes&Region&MsgGap&Packet&Size&Work&Place&L&Away&Clear&Tables)).
destruct(live_cache_unique a world item u q Cache L)as(-> & ->).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
assert(Writer:List.In(w2n op)Yfw)by(destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];cbn;tauto).
assert(Transfer:forall wide:word 64->N->Prop,wide packet(w2n stop-w2n packet) ->
Y7 a bs tx msg fence first wide ->
Ybs b bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet(w2n stop-w2n packet)).
{ intros wide P T.
pose proof(YipL start pre a bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)wide op lower
M Site In Same Bank Full Floor Own Arena Copy Limit)as Handler.
pose proof(handler_leaf bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)wide a op lower Ma Writer Handler)as Leaf.
exact(proj1(proj1(YiG7 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)wide a b op lower
Fetch Ma P Room Leaf Call Cut(conj(conj(conj T(proj2 Reg))(Yce pre a Same Links))Stack)))). }
assert(Move:forall X,Y7 a bs tx msg fence first X ->Y7 b bs tx msg fence first X).
{ intros X T;pose proof(Yid a bs tx msg fence first owns X(proj1 Reg)T)as Both.
exact(Yej b bs tx msg fence first X _(proj1(Transfer _(or_introl Owned)Both))(fun p k H=>or_intror H)). }
split;[exact(Transfer owns Owned(proj1 Reg))|].
assert(Key:Yfab world item bs/\w2n world+40<=w2n bs).
{ pose proof Cache as(top&_&_&_&_&_& (_&Tab) &_&Fit&_).
pose proof Placed as(lo&hi&_&tab&bound&kinds&live&child&Slot&End&_).
unfold Yj in Tab;rewrite Slot in Tab;injection Tab as Eq;subst tab.
split;[|lia].
intros p len[(-> & ->)|Seg];unfold YU;[lia|].
destruct(Loc p len Seg)as([Low|High] &_);lia. }
destruct Key as(Apart&Small).
assert(Prefix:YbF a world item(YE bs)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ refine(YO2 a world item _ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Cache Apart _ Group).
intros p len R;specialize(Apart p len R);unfold YU in*;lia. }
destruct Bank as(ev&rec&tail&root&stack&X&Nest&Spill&_&_&Buf&_).
assert(Chain:YaK pre ev rec tail)
by exact(conj(proj1(proj1 X))(conj(proj1(proj2(proj1 X)))Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&Inv) &_).
pose proof(proj2(Yia start pre bs tx msg fence first Full Floor Own)
ev rec tail Chain ev rec(or_introl eq_refl))as Res.
assert(Range:160<=w2n op<=164)by(generalize In;generalize(w2n op);clear;intros v H;cbn in H;lia).
assert(Ia:xinv ev rec tail l a)by(change(xinv ev rec tail l(Yl a));now rewrite Same).
assert(Ba:Yad a ev)by(change(Yad(Yl a)ev);now rewrite Same).
assert(Aa:Y8 a)by(change(Y8(Yl a));now rewrite Same).
assert(Ga:YZC msg a((ev,rec)::tail)).
{ change(YZC msg(Yl a) ((ev,rec)::tail));rewrite Same;exact(Gap ev rec tail Chain). }
destruct(YiWj start a b root stack ev rec tail l(w2n op)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first world item(YE bs)
M Site Range Fetch Nest Ia Ba Aa Copy(Ysy pre a bs tx msg fence first ev Same Res)Ga Small Loc Prefix Placed Call)as(Pl&Li).
split.
- exists world,item;exact(conj Loc(conj Pl(conj Li(conj Journal(Move _ Group))))).
- exists world,item,more,bytes;exact(conj Region(conj MsgGap(conj Packet(conj Size(conj Work(conj Pl(conj Li(conj Away(conj Clear(Move _ Tables)))))))))).
Qed.

End ClearArea.
End Qcw8.

Module Qcw9.
Import QaI Qir Qag QdB QbR.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjl Qeo QjA QkP QbVy QXV QbHP QOu QbHK Qar Qe2 QU Qke Qnk Qau Qan QZ Qap QcH Qaj Qn5 QgL QaU Qbq QqH QdX QQ QbT QbP QeF Qab Qai Qcg QJ QeI Qac Q9q Qcbd Qaa QaR QN QkE QG QEo Qxe Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import Qmq QlD QceT QcJ Qct Qoy Qaq Qad Qcin Qcvt Qcw7 Qcvm QcvW QcgO Qcd Qah Qb6 QoA Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Section Account.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(stop:word 64)(owns:word 64->N->Prop).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Variable initial:S.
Let bytes:=w2n stop-w2n packet.
Let G:=QcvW.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns initial.
Let Active:=fun s:S=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\
Yaw s/\Ye3 dir(w2n arr+128) (w2n tx)owns s.
Variables ev rec:word 64.
Let Ready:=fun s:S=>(Active s/\Ya3 s ev rec) /\G s.
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.


Lemma cache_frame s t:Yl t=Yl s ->Ready s ->Ready t.
Proof.
intros Same(A&C);split.
- exact(account_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ev rec s t Same A).
- exact(live_child_frame initial bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s t Same C).
Qed.

Lemma cache_stack stmt s t fuel r:
Yef(effect_function YcH fuel)stmt=true ->mapped s ->YH ev ->
evaluate(stmt,s)=(r,t) ->YaW r ->Ready s ->Ready t.
Proof.
intros Static M Fr Run Flow(Init&C);split.
- exact(Yip5 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ev rec Owned Room stmt s t fuel r Static M Fr Run Flow Init).
- destruct(Ys5 stmt s t ev rec fuel r Static M Fr(proj2 Init)Run Flow)as(St&Keys&W).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
pose proof(proj1(proj1 C))as(hp&os&fs&wm&Ptr&_).
refine(ordinary_keep initial bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room s t hp M Ptr D B
(YisO stmt s t fuel r Static M Run Flow)_ C).
split;[intros i I;apply Keys;apply in_or_app;now right|exact W].
Qed.

Lemma cache_operand s t:mapped s ->Yle s t ->Ya3 t ev rec ->Ready s ->Ready t.
Proof.
intros M Op St(R&C);split.
- exact(account_operand bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ev rec Owned Room s t M Op St R).
- destruct Op as(K&D&B&W).
pose proof(proj1(proj1 C))as(hp&os&fs&wm&Ptr&_).
refine(ordinary_keep initial bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room s t hp M Ptr D B _ _ C).
+now rewrite K.
+split;[intros;now rewrite K|exact W].
Qed.

Theorem cache_account_tail input ctxt s0 k fb T chg(ext:bool)h t r lower root stack tail l(builder:Qar.builder_region)a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[]
(panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")]
(panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")]
(panLang.Seq chg(panLang.Seq Yxz(panLang.DecCall(if ext then strlit "code" else strlit "a")(YPX ext)(YwD ext)[panLang.Var Local(strlit "addr")]T))))) ->
Yef(effect_function YcH 3)T=true ->
(Yef(effect_function YcH 2)chg=true/\
keeps_local(strlit "addr")chg=true/\keeps_local(strlit "c")chg=true) ->
reached QG.entry_call start fb h ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->Ready h ->
Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YG<=w2n bs ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(fb,h)=(r,t) ->Yaf r ->lower<=clock t ->

(forall en z v aa ak,
reached fb h(YAW ext)en ->reached QG.entry_call start(YAW ext)en ->lower<=clock z ->
Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak en ->
Ya en(strlit "addr")(ev+n2w 240)%w ->evaluate(YAW ext,en)=(Some(panSem.Return v),z) ->
Ready en ->Ready z) ->
Ready t.
Proof.
intros D start Shape Ct Ch Root BsR TxR MsgR Init Bh Sponge U P Run Good Low Code.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N&_).
destruct(YaM _ _ _ N)as((Fr&_&_) &_).
rewrite Shape in Root,Run,Code.
pose proof Run as Run0.
assert(Lf:YaW r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
destruct(YfgD _ h h t h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)
as[(Final& (_&Done) &_)|(u1&l1&_&S1&M1&B1& (_&Keep1) &_&_&R1&F1)];[exact(cache_operand h t Ms Done(proj1(proj1(proj2(proj2 Final))))Init)|apply(cache_frame l1 t F1)].
pose proof(cache_operand h u1 Ms Keep1(proj1(proj1(proj2(proj2 B1))))Init)as Rows1.
destruct(YfgG _ h u1 l1 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)
as(u2&l2&S2&M2&B2& (_&Keep2) &_&A2&_&R2&F2);apply(cache_frame l2 l1 F2).
pose proof(cache_operand u1 u2 M1 Keep2(proj1(proj1(proj2(proj2 B2))))Rows1)as Rows2.
destruct(YfgE _ h u2 l2 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S2 B2 R2 Good)
as[(Final& (_&Done) &_)|(u3&l3&c&S3&M3&B3& (_&Keep3) &_&Loc3&R3&F3)];[exact(cache_operand u2 l2 M2 Done(proj1(proj1(proj2(proj2 Final))))Rows2)|apply(cache_frame l3 l2 F3)].
pose proof(cache_operand u2 u3 M2 Keep3(proj1(proj1(proj2(proj2 B3))))Rows2)as Rows3.
assert(A3:Ya u3(strlit "addr")(ev+n2w 240)%w).
{ unfold Ya in*;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:Ya u3(strlit "c")c)by(unfold Ya;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_&I3&LF3&LH3).
destruct Ch as(Cc&Ka&Kc).
destruct(YkM _ h u3 l3 _ _ r S3 R3)as[(o&E& ->)|(u4&E&S4&R4)].
{ exact(cache_stack chg u3 l3 2 _ Cc M3 Fr E Lf Rows3). }
pose proof(cache_stack chg u3 u4 2 _ Cc M3 Fr E Logic.I Rows3)as Rows4.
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
destruct(YM5 u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "c")Arena M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5&Arena5&_&Keep5&aa&ak&B5).
assert(Rows5:Ready u5).
{ pose proof(YimG bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
u4 u5 h root stack ev rec tail l builder a b c(strlit "c")M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5 BsR TxR MsgR(proj1(proj1 Rows4)))as Post.
split;[exact(conj Post(proj1(proj1(proj2(proj2 B5)))))|].
pose proof(Yij4 u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "c")M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as Keep.
destruct(proj2 Rows4)as(Reg&Cold&Cache).
split;[exact(proj1 Post)|].
destruct(evaluate_invariants _ _ _ _ E5)as(Dom&_&Byte&_).
refine(cache_after_reserved_writes initial u4 u5 bs pl rows n bo arr tx log buf msg fence first packet Dom Byte
(Yap _ _(proj1 ws_pointer_after_init)(Yxz,u4)(proj1 M4)eq_refl _ _ E5)
(fun more R=>proj1(Keep more R)) (fun more R p len x O _=>proj2(Keep more R)p len x O)_ Cold Cache).
intros world _(Front&_)addr Lo Hi.
assert(Base:Yam u4 bs pl rows n bo arr tx log builder msg fence first)by exact(proj1(proj2 LF4)).
refine(proj2(Keep _ Base)(n2w 88)(w2n bs+80-88)addr _ _).
- left;left;right;right;right;right;right;auto.
- unfold YB;change(w2n(n2w 88:word 64))with 88.
change(2701132496<=w2n world)in Front;lia. }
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
apply(cache_frame last l3 Ft).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ya6 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(Yf6 h u5 en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl B5)as Ben.
pose proof(Qaa.Yn _ _ _ _ _ _ Root In)as Site.
pose proof(Code en z v aa ak In Site ltac:(lia)Ben Kaddr Body(cache_frame u5 en eq_refl Rows5))as HZ.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in*end.
exact(cache_stack T u6 last 3 r Ct(path_mapped _ _ _ _ Ms Next)Fr Tail Lf
(cache_frame z u6 eq_refl HZ)).
Qed.
End Account.

End ClearArea.
End Qcw9.

Module QcwA.
Import Qaf Qciq Qcid Qcih QcvV Qir.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QaA Qar Q1X QdC Qau QbG Qan Qaj QQ Qai QdA QJ QMf QcbW QcbV Qwy QN QG Qaz Qd0 QV6 Qcc2 QcZO QcZN QcZM QcJ QaR Qaq QU Qb6 QiD QT Qct Qad Qae Qab.
Open Scope N_scope.

Import SourceSemantics.
Import panProps.

Local Opaque evaluate Yi guestAst.


Import Qcw7 Qcvu QcvW Qcc8 Qir Qcd Qah Qaa Qac.
Import finite_map.
Import HostMemory.

Import Qcip Qcig Q1s Qceg Qef Qfn QgL Q9q QayZ Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Theorem ordinary_getter_cache input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop)en mid val key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=floor ->w2n pl<=w2n arr+128 ->
Ygm start(Yh guestFn_get_account)en ->reached QG.entry_call start(Yh guestFn_get_account)en ->
evaluate((Yh guestFn_get_account),en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->

Ya en(strlit "addr")key ->w2n(YE bs)+59<=w2n tx ->w2n bs<=w2n arr+128 ->Ycv bs tx msg fence first en key ->
YdR en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
let G:=live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in
Yaw en ->G en ->Yaw mid/\G mid.
Proof.
intros D start U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included Arg Gap Base Query Ix G Links(Reg&Cold&Cache).
destruct(YisQ input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val key
D U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included Arg Gap Query Reg Links)as(R&L&Low).
split;[exact L|split;[exact R|]].
assert(Frame:Yb6 en mid bs tx msg fence first).
{ intros more T.
set(wide:=fun p l=>owns p l \/more p l).
pose proof(Yid en bs tx msg fence first owns more(proj1 Reg)T)as Both.
destruct(YisQ input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide en mid val key
D U P Nib Sponge Pl Floor Arr Origin Root Run Time Room(fun p l Q=>or_introl(Included p l Q))Arg Gap Query
(conj Both(proj2 Reg))Links)as(Rw&_).
exact(Yej mid bs tx msg fence first more wide(proj1 Rw)(fun p l H=>or_intror H)). }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(YP _ start(evaluate_decls_functions _ guestAst s0 D)_ _ Root)as M.
refine(cache_after_reserved_writes start en mid bs pl rows n bo arr tx log buf msg fence first packet Dom Byte
(Yap _ _(proj1 ws_pointer_after_init)(Yh guestFn_get_account,en)M eq_refl _ _ Run)
Frame _(fun world _=>Low world)Cold Cache).
intros more T b len a O H(Lo&Hi).
pose proof(Ywd bs tx msg fence first en key Query(proj2(proj2 Ix)))as Read.
refine(history_getter_tracked input ctxt s0 k en mid val lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D Root U P Run Time ltac:(lia)key Read Arg Ix more T a _).
split;[lia|exists b,len;exact(conj O(conj Lo Hi))].
Qed.

End ClearArea.
End QcwA.

Module QcwB.
Import Qaf Qciq Qcid Qcih QcvV Qir.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QaA Qar Q1X QdC Qau QbG Qan Qaj QQ Qai QdA QJ QMf QcbW QcbV Qwy QN QG Qaz Qd0 QV6 Qcc2 QcZO QcZN QcZM QcJ QaR Qaq QU Qb6 QiD QT Qct Qad Qae Qab.
Open Scope N_scope.

Import SourceSemantics.
Import panProps.

Local Opaque evaluate Yi guestAst.


Import Qcw7 Qcvu QcvW Qcc8 Qir Qcd Qah Qaa Qac.
Import finite_map.
Import HostMemory.

Import Qcip Qcig Q1s Qceg Qef Qfn QgL Q9q QayZ.

Import Qcis.

Import Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Theorem ordinary_get_code_cache(start en mid:state 64 HostMemory.HostMemory)val bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop):
mapped en ->FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord(YE bs)) ->
w2n(YE bs)+64<=w2n arr+128 ->YbM bs tx log bo arr floor ->
w2n msg+176<=w2n packet ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
evaluate(Yh guestFn_get_code,en)=(Some(panSem.Return val),mid) ->
let G:=live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in
Yaw en ->G en ->Yaw mid/\G mid.
Proof.
intros M Sk Early Bounds Room Included Run G Links(Reg&Cold&Cache).
destruct(YisR bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
Included Room Bounds en mid val M Sk Early(conj Reg Links)Run)as((R&L) &Low).
split;[exact L|split;[exact R|]].
assert(Both:forall more,Y7 en bs tx msg fence first more ->
Y7 mid bs tx msg fence first more/\
forall b len a,more b len ->YB b len a ->w2n arr+128<=w2n a ->memory mid a=memory en a).
{ intros more T.
set(wide:=fun p l=>owns p l \/more p l).
pose proof(Yid en bs tx msg fence first owns more(proj1 Reg)T)as All.
destruct(YisR bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide
(fun p l Q=>or_introl(Included p l Q))Room Bounds en mid val M Sk Early(conj(conj All(proj2 Reg))Links)Run)
as((Rw&_) &Keep).
split;[exact(Yej mid bs tx msg fence first more wide(proj1 Rw)(fun p l H=>or_intror H))|].
intros b len a O C H;exact(Keep b len a(or_intror O)C(or_intror H)). }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(cache_after_reserved_writes start en mid bs pl rows n bo arr tx log buf msg fence first packet Dom Byte
(Yap _ _(proj1 ws_pointer_after_init)(Yh guestFn_get_code,en) (proj1 M)eq_refl _ _ Run)
(fun more T=>proj1(Both more T))_ _ Cold Cache).
- intros more T b len a O Hi C;exact(proj2(Both more T)b len a O C(N.le_trans _ _ _ Hi(proj1 C))).
- intros world _(Front&_)a Lo Hi.
refine(Low(n2w 88)(w2n bs+80-88)a _ _(or_introl Hi)).
+apply Included;left;left;left;right;right;right;right;right;auto.
+unfold YB;change(w2n(n2w 88:word 64))with 88.
change(2701132496<=w2n world)in Front;lia.
Qed.

End ClearArea.
End QcwB.

Module QcwC.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjl QwP QjA QbXj Qc1F Qb6 Qar QT QU QbHN Qan Qaj QO4 QOs QgL Qr2 QQ QbT Qa8 Qab Qai QJ QeI Qgr Qac Qcbe Qcbf Q9q Qaa QaI QN QG Qaz Qam Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.


Import Qcef Qcen QceR QceV QdC QcJ Qct Qwy QbG QaA Qd0 QcwA QcwB QcvW Qcvm Qgd QRv Qfn Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Section Lookup.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let base:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Hypothesis Cover:forall b len,base b len ->owns b len.
Hypothesis Room:w2n msg+176<=w2n packet.
Hypothesis Bounds:YbM bs tx log bo arr floor.

Theorem ordinary_external_cache input ctxt s0 k ex ef v lower target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygm start(Yh guestFn_ext_code_of)ex ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock ef ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->
w2n(YE bs)+64<=w2n arr+128 ->
Ya ex(strlit "addr")target ->w2n Yz<=w2n target ->w2n target+20<=dimword 64 ->
evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->
let Live:=fun x=>Yaw x/\QcvW.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start x in
Live ex ->Live ef.
Proof.
intros D start(out&Init&Path)U P Time Nib Sp Pl Early Addr Hi Fit Run Live Gex.
assert(Move:forall s t,Yl t=Yl s ->Live s ->Live t).
{ intros s t E(L&C);exact(conj(Yce s t E L)
(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s t E C)). }
pose proof(Qaa.Yn _ _ _ _ _ _ Init Path)as At.
pose proof Bounds as(BL&LB&BA&AT&AF).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
pose proof At as AtF.
assert(Sh:exists q,Yh guestFn_ext_code_of=panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]q)by(eexists;reflexivity).
destruct Sh as(q&Sh).
rewrite Sh in At,Run,Path.
pose proof Run as Run0.
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 ex)as S0 end.
destruct(Yh0 _ ex ex ef _ _ _ _ q _ S0 Run Logic.I)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
destruct Cases as[(v1& -> &Next&last1&Tail&Ft1)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.

pose proof(Ya6 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(Move ex en eq_refl Gex)as Gen.
pose proof(YvE en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
(Yej en bs tx msg fence first _ owns(proj1(proj1(proj2 Gen))) (fun p l Q=>Cover p l(or_introl Q))) (proj1 Gen)ltac:(lia))as Ix.
pose proof(ordinary_getter_cache input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en z v1 target
D U P Nib Sp Pl ltac:(lia)ltac:(lia)
(ex_intro _ out(conj Init(Qaa.Yn _ _ _ _ _ _ Path In)))
(Qaa.Yn _ _ _ _ _ _ At In)Body ltac:(lia)Room Cover eq_refl ltac:(lia)ltac:(lia) (or_introl(or_intror(conj Hi Fit)))Ix(proj1 Gen)(proj2 Gen))as Gz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in*end.
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
apply(Move last1 ef Ft1).
assert(Sh2:exists r2,q=panLang.DecCall(strlit "c")(Comb[One;One])(strlit "get_code")r2(panLang.Return(panLang.Var Local(strlit "c")))).
{ assert(Q:Yh guestFn_ext_code_of=Yh guestFn_ext_code_of)by reflexivity.
rewrite Sh in Q at 1;injection Q as Eq;rewrite Eq;eexists;reflexivity. }
destruct Sh2 as(r2& ->).
destruct(Yh0 _ ex u1 last1 _ _ _ _ _ _ Next Tail Logic.I)as(bd2&ls2&rt2&r02&z2&Entry2&In2&Body2&Fl2&Cases2).
destruct Cases2 as[(v2& -> &Next2&last2&Tail2&Ft2)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry2 as(vs2&A2&L2&_).
assert(Fn2:exists ps,FLOOKUP Yi(strlit "get_code")=Some(ps,(Yh guestFn_get_code,Comb[One;One])))by(exists[(strlit "code_hash",One);(strlit "addr",One)];vm_compute;reflexivity).
destruct Fn2 as(ps&Fn2).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M1)Fn2 L2)as ->.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(en2:=st)in*end.
assert(Me2:mapped en2)by exact M1.

pose proof(Move z en2 eq_refl Gz)as Ge2.
assert(In2f:reached(Yh guestFn_ext_code_of)ex(Yh guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(YOh input ctxt s0 k ex _ en2 D AtF In2f)as(bs' &Bs' &Sk).
pose proof(proj1(proj1(proj2 Ge2)))as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs2&_).
rewrite Bs2 in Bs';injection Bs' as<-.

pose proof(ordinary_get_code_cache start en2 z2 v2 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Me2 Sk Early Bounds Room Cover Body2(proj1 Ge2) (proj2 Ge2))as G2.
apply(Move last2 last1 Ft2).
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in*end.
assert(Final:Yl last2=Yl u2).
{ rewrite evaluate_eqn in Tail2;cbn[evaluate_body eval]in Tail2.
destruct(FLOOKUP _ _)as[w|]in Tail2;[destruct(_<=?_)in Tail2|];injection Tail2 as _<-;reflexivity. }

apply(Move u2 last2 Final).
exact(Move z2 u2 eq_refl G2).
Qed.
End Lookup.

End ClearArea.
End QcwC.

Module QcwD.
Import Qcg.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qeo QjA QbHP QZq QbZp QbHK Qpm Qar Qe2 QY QU Qau QcH QbM Qaj Qn5 QaU Qbq QqH QdX QQ QbT QbP QeF Qab Qai QJ Qac Qcbe Qcbd Qbo Qaa QN QG Qav.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import QcgO Qmq QlD QceT QcJ Qct Qoy Qaq Qad Qcw9 Qcvt Qcw7 QcvW Qcd Qah Qb6 QoA QaI Qir Qcbd Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Section Account.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(stop:word 64)(owns:word 64->N->Prop).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Variable initial:S.
Let bytes:=w2n stop-w2n packet.
Let G:=QcvW.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns initial.
Let Active:=fun s:S=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\
Yaw s/\Ye3 dir(w2n arr+128) (w2n tx)owns s.
Variables ev rec:word 64.
Let Ready:=fun s:S=>(Active s/\Ya3 s ev rec) /\G s.
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.


Theorem ordinary_copy_charge input ctxt s0 k q h t r lower root stack tail l(builder:builder_region)a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(copy_prefix q)h ->Yad h ev ->
Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->Ready h ->evaluate(copy_prefix q,h)=(r,t) ->Yaf r ->lower<=clock t ->
Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t/\Ready t \/
YzL(copy_prefix q)h ev(strlit "warm_after_charge") /\
(exists u last aa ak,reached(copy_prefix q)h q u/\mapped u/\Yad u ev/\Y8 u/\
Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak u/\Ready u/\
Ya u(strlit "addr")(ev+n2w 240)%w/\evaluate(q,u)=(r,last) /\Yl t=Yl last).
Proof.
intros D start Root Buf Bh U P BsR TxR MsgR Init Run0 Good Low.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N&_).
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
assert(Lf:YaW r)by(destruct r as[o|];[exact Good|contradiction]).
unfold copy_prefix in Run0,Root.
destruct(YgW9 h t _ r root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ms Buf Bh Run0 Good)
as[(Done& (K&H) &_)|(u3&l3&c&S3&M3&Buf3&B3& (K3&H3) &A3&C3&R3&F3)].
{ left;exact(conj Done(cache_operand bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns initial ev rec Owned Room h t Ms H(proj1(proj1(proj2(proj2 Done))))Init)). }
pose proof(cache_operand bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns initial ev rec Owned Room h u3 Ms H3(proj1(proj1(proj2(proj2 B3))))Init)as W3.
assert(Ch:Yef(effect_function YcH 2)Ye8=true/\
keeps_local(strlit "addr")Ye8=true/\keeps_local(strlit "acc")Ye8=true)by(vm_compute;repeat split;reflexivity).
pose proof B3 as(_&I3&LF3&LH3).
destruct Ch as(Cc&Ka&Kc).
destruct(YkM _ h u3 l3 _ _ r S3 R3)as[(o&E& ->)|(u4&E&S4&R4)].
{ left;split.
2:{ exact(cache_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns initial ev rec l3 t F3
(cache_stack bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns initial ev rec Owned Room Ye8 u3 l3 2 _ Cc M3 Fr E Lf W3)). }
apply(Yf6 h l3 t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b F3);exact(YO1 h u3 l3 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ye8 2 _ Cc M3 B3 E Lf). }
pose proof(cache_stack bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns initial ev rec Owned Room Ye8 u3 u4 2 _ Cc M3 Fr E Logic.I W3)as W4.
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
exists u5,l3,aa,ak;split;[exact S5|split;[exact M5|split;[exact(Keep5 Buf4)|split;[exact Arena5|split;[exact B5|]]]]].
split;[|exact(conj A5(conj R5 F3))].
{ pose proof(YimG bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
u4 u5 h root stack ev rec tail l builder a b c(strlit "acc")M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5 BsR TxR MsgR(proj1(proj1 W4)))as Post.
split;[exact(conj Post(proj1(proj1(proj2(proj2 B5)))))|].
pose proof(Yij4 u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "acc")M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as Keep.
destruct(proj2 W4)as(Reg&Cold&Cache).
split;[exact(proj1 Post)|].
destruct(evaluate_invariants _ _ _ _ E5)as(Dom&_&Byte&_).
refine(cache_after_reserved_writes initial u4 u5 bs pl rows n bo arr tx log buf msg fence first packet Dom Byte
(Yap _ _(proj1 ws_pointer_after_init)(YGw,u4)(proj1 M4)eq_refl _ _ E5)
(fun more R=>proj1(Keep more R)) (fun more R p len x O _=>proj2(Keep more R)p len x O)_ Cold Cache).
intros world _(Front&_)addr Lo Hi.
assert(Base:Yam u4 bs pl rows n bo arr tx log builder msg fence first)by exact(proj1(proj2 LF4)).
refine(proj2(Keep _ Base)(n2w 88)(w2n bs+80-88)addr _ _).
- left;left;right;right;right;right;right;auto.
- unfold YB;change(w2n(n2w 88:word 64))with 88.
change(2701132496<=w2n world)in Front;lia. }
Qed.
End Account.

End ClearArea.
End QcwD.

Module QcwE.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qeo QjA QZq Q8s QbVf Qo2 Qpm Qe2 QY QT Qng Qh2 QbHW QZ QbM Qx6 QaU QgF Qbq QqH QQ QbP QeF Qi7 QwZ Qab Qao QJ Qbw Qag Qcbe QS8 QN QkE QdB QG Qd8 Qad Qam Qav.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import QcgO Qcg QeG QbR Qmq QlD QceT QcJ Qct Qoy Qaq Qad Qcw9 Qcvt Qcw7 QcvW Qcd Qah Qb6 QoA QaI Qir Qcbd Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Section Account.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(stop:word 64)(owns:word 64->N->Prop).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Variable initial:S.
Let bytes:=w2n stop-w2n packet.
Let G:=QcvW.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns initial.
Let Active:=fun s:S=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\
Yaw s/\Ye3 dir(w2n arr+128) (w2n tx)owns s.
Variables ev rec:word 64.
Let Ready:=fun s:S=>(Active s/\Ya3 s ev rec) /\G s.
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.


Lemma ordinary_copy_expand(start x t o:S)root stack tail l(builder:Qar.builder_region)a b args ls rt rv:
let site:=panLang.Call(Some(None,None))(strlit "extend_memory")args in
panSem.code start=Yi ->reached QG.entry_call start site x ->mapped x ->
Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->
Yad x ev ->Y8 x ->
QJ.entry_call x(strlit "extend_memory")args Yc9 ls rt ->
evaluate(Yc9,set_locals ls(dec_clock x))=(Some(panSem.Return rv),t) ->
Ready x ->Ready t.
Proof.
intros site Cs Root M(N& (Xx&Res&Ox) & (_&Links) &Handles)Bf Ba Enter Body.
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Yc9 u).
{ eapply reached_child;[exact Root|econstructor;exact Enter]. }
pose proof(proj1 Xx)as Sx.
destruct(YrP start u Cs Hit)as(amount&Arg&Small).
destruct(Ypm u t ev rec amount rv M Fe Gap Ba Bf Sx Arg Small Body)as(Sz&_&_&Keys&Hz&Low).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Be&_).
assert(K:forall k,List.In k YlS ->FLOOKUP(globals t)k=FLOOKUP(globals x)k)
by(intros k I;apply Keys;cbn in I|-*;tauto).

assert(All:forall key,List.In key Yiy ->FLOOKUP(globals t)key=FLOOKUP(globals x)key).
{ intros key I;apply in_app_or in I as[A|[<-|[<-|[]]]].
- exact(K key A).
- refine(Yap(strlit "bal_accounts")Yhh _(Yc9,u)(proj1 M)_ _ _ Body);vm_compute;reflexivity.
- refine(Yap(Yag false)Yhh _(Yc9,u)(proj1 M)_ _ _ Body);vm_compute;reflexivity.
}
intros(W&C);split.
2:{ pose proof(proj1(proj1 C))as(hp&os&fs&wm&Ptr&_).
refine(ordinary_keep initial bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room x t hp M Ptr Dom Be
(Yap _ _(proj1 ws_pointer_after_init)(Yc9,u)(proj1 M)eq_refl _ _ Body)_ C).
split;[exact All|exact Low]. }
exact(Yip4 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ev rec Owned Room x t M Dom Be All Low(proj1 Sz)W).
Qed.
End Account.

End ClearArea.
End QcwE.

Module QcwF.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qeo QjA QZq Q8s QbVf Qo2 Qpm Qe2 QY QT Qng Qh2 QbHW QZ QbM Qx6 QaU QgF Qbq QqH QQ QbP QeF Qi7 QwZ Qab Qao QJ Qbw Qag Qcbe QS8 QN QkE QdB QG Qd8 Qad Qam Qav.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import HostMemory.
Import QcgO Qcg QbMw QhT Qa2 QdP Qbw Qmq QlD QceT QcJ Qct Qoy Qaq Qad Qcw9 Qcvt Qcw7 QcvW Qcd Qah Qb6 QoA QaI Qir Qcbd Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Section Account.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(stop:word 64)(owns:word 64->N->Prop).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Variable initial:S.
Let bytes:=w2n stop-w2n packet.
Let CacheLive:=QcvW.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns initial.
Let Active:=fun s:S=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\
Yaw s/\Ye3 dir(w2n arr+128) (w2n tx)owns s.
Variables ev rec:word 64.
Let Ready:=fun s:S=>(Active s/\Ya3 s ev rec) /\CacheLive s.
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.


Context(h:S)(root:word 64)(stack:list(word 64))(tail:list(word 64*word 64))(l:word 64).
Hypothesis Nest:nested_frames root stack((ev,rec)::tail).
Definition copy_end_ready(x:S):=
rj_inv h ev rec tail l bs tx msg fence first x/\Yad x ev/\Ready x.
Lemma ordinary_buffer_end(x z:S)args p ls rt r:
mapped x ->copy_end_ready x ->copy_span x ev args ->
QJ.entry_call x(strlit "buffer_read")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->copy_end_ready z.
Proof.
intros Mx(J&Buf&Cell)Span En Body Flow;pose proof(proj1 Mx)as Cy.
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
- exact(cache_operand bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns initial ev rec Owned Room x z Mx
(conj G(conj D(conj B Low))) (proj1(proj1(proj1 Jz)))Cell).
Qed.

Lemma ordinary_copy_end(x z:S)r:
mapped x ->copy_end_ready x ->
(forall site args u,reached copy_guard x site u ->YN site(strlit "buffer_read")args ->
Yad u ev ->copy_span u ev args) ->
evaluate(YzO,x)=(r,z) ->Yaf r ->copy_end_ready z.
Proof.
intros M B Span Run Good.
assert(Lf:YaW r)by(destruct r as[o|];[exact Good|contradiction]).
set(P:=copy_end_ready).
assert(Move:forall s t,mapped s ->Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Ms E D H(I&Fp&K);pose proof(YTE h s t root stack ev rec tail l bs tx msg fence first Nest E D H I)as It;exact(conj(YTE h s t root stack ev rec tail l bs tx msg fence first Nest E D H I)
(conj(Yen s t ev E Fp)(cache_operand bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns initial ev rec Owned Room s t Ms
(conj(f_equal snd E)(conj D(conj H(fun a _=>f_equal(fun mem=>mem a) (f_equal fst E:memory t=memory s))))) (proj1(proj1(proj1 It)))K))). }
set(Allow:=fun f=>bool_decide(f=strlit "buffer_read")).

assert(Check:Yef Allow copy_guard=true)by(vm_compute;reflexivity).
set(Lift:=fun y:S=>exists u,mapped u/\P u/\Yy y=Yy u/\memaddrs y=memaddrs u/\be y=be u).
assert(Shift:forall u v,Yy v=Yy u ->memaddrs v=memaddrs u ->be v=be u ->Lift u ->Lift v).
{ intros u v E D B0(w&Mw&Pw&Ew&Dw&Bw);exists w;rewrite E,D,B0;auto. }
assert(Extract:forall u,Lift u ->P u).
{ intros u(w&Mw&Pw&Ew&Dw&Bw);exact(Move w u Mw Ew Dw Bw Pw). }
assert(Calls:forall site f args,Allow f=true ->YN site f args ->YcE copy_guard x Lift site f args).
{ intros site f args A Here u p ls rt o y At L Entry Body Flow.
destruct(Extract u L)as(I&Fp&K).
unfold Allow in A;apply bool_decide_spec in A;subst f.
pose proof(path_mapped _ _ _ _ M At)as Mu.
exists y;split;[exact(YQ _ _ _ _ Body Mu)|split;[|auto]].
exact(ordinary_buffer_end u y args p ls rt o Mu
(conj I(conj Fp K))(Span site args u At Here Fp)Entry Body Flow). }
assert(Guard:forall r t,P x ->evaluate(copy_guard,x)=(r,t) ->YaW r ->P t).
{ intros o t Px E Flow;apply Extract.
exact(Yup copy_guard x Lift Shift Allow Calls M copy_guard Check x o t
(reached_root _ _)(ex_intro _ x(conj M(conj Px(conj eq_refl(conj eq_refl eq_refl)))))E Flow). }
destruct(YkM _ x x z copy_guard copy_pc r(reached_root _ _)Run)as[(o&E& ->)|(y&E&S&R)].
- exact(Guard _ _ B E Lf).
- destruct(Guard _ _ B E Logic.I)as(I&Buf&K).
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(path_mapped _ _ _ _ M S)as My.
assert(CheckPC:Yef(effect_function YcH 3)copy_pc=true)by(vm_compute;reflexivity).
split;[exact(Ytc y z h root stack ev rec tail l bs tx msg fence first copy_pc 3 r CheckPC My Nest I R Lf)|].
split;[exact(proj2(Ysl copy_pc y z ev rec 3 r CheckPC My Fr(conj(proj1(proj1(proj1 I)))Buf)R Lf))|].
exact(cache_stack bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns initial ev rec Owned Room copy_pc y z 3 r CheckPC My Fr R Lf K).
Qed.
End Account.

End ClearArea.
End QcwF.

Module QcwG.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy QjA QZq QbHV QbSD QbSI QbSJ Q8s QbY3 Qar QY QT QU Qke Qnk Qh2 QVE Qan QZ QbM Qaj QaU QgF QqH Qkb Q7t QQ QbT Qa8 QbP Qab Qai Qao QJ Qag Qcbe Qcbh Qcbi Qcbg QS8 Qbo Qaa QN QG Qd8 Qaz Qam Qav Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import QcgP QcgQ QcgR Qcg Qar QcgS QVE QdC Qa8 Qaz Qwy Qag QdB QbR.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjl Qeo QjA QkP QbVy QXV QbHP QOu QbHK Qar Qe2 QU Qke Qnk Qau Qan QZ Qap QcH Qaj Qn5 QgL QaU Qbq QqH QdX QQ QbT QbP QeF Qab Qai Qcg QJ QeI Qac Q9q Qcbd Qaa QaR QN QkE QG QEo Qxe Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import Qmq QlD QceT QcJ Qct Qoy Qaq Qad.

Import Qcef QSs Qg7 Qa3 QaA QbG Qd0 Qh4 Qan Qaj QT QcgT QcgO QbSC Qcw9 QcwC QcvW QcwD QcwE QcwF Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Section Account.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(stop:word 64)(owns:word 64->N->Prop).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Let Active:=fun s:S=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\
Yaw s/\Ye3 dir(w2n arr+128) (w2n tx)owns s.
Variables ev rec:word 64.
Let Ready:=fun s:S=>Active s/\Ya3 s ev rec.



Theorem ordinary_copy_handler input ctxt s0 k lower h root stack tail l aa ak fb z0 r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->
YbM bs tx log bo arr floor ->Yaj bs tx ->w2n(YE bs)+64<=w2n arr+128 ->
Ygm start fb h ->w2n msg+176<=w2n packet ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->

fb=Yh guestFn_op_extcodecopy ->Yd8 h ->Yad h ev ->
Ycc h root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak h ->
evaluate(fb,h)=(r,z0) ->Yaf r ->lower<=clock z0 ->
let G:=QcvW.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in
(Ready h/\G h) ->Ready z0/\G z0.
Proof.

intros D start U P Nib Sp Pl Bounds Order Early(out&Init&Path)Room Sub ->Copy Buf Bh Run Good Low G Rh.
pose proof(Qaa.Yn _ _ _ _ _ _ Init Path)as Root.
set(fb:=Yh guestFn_op_extcodecopy)in*.
set(builder:=BuilderKeyBuffer buf)in*.
assert(Sponge:w2n YG<=w2n bs)by lia.
assert(Own:owns packet(w2n stop-w2n packet))by(apply Sub;right;auto).
assert(B:owns bs 80)by(apply Sub;left;left;left;left;auto).
assert(T:owns tx 72)by(apply Sub;left;left;right;auto).
assert(Fn:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
pose proof Bh as(N&_).
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).

destruct(ordinary_copy_charge bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start ev rec Own Room input ctxt s0 k YxD h z0 r lower root stack tail l builder aa ak
D Root Buf Bh U P B T Fn Rh Run Good Low)as[Done|(Warm&x&last&a1&b1&S&M&Bf&Ba&Bx&WatchX&Addr&Rx&F)].
{ exact(proj2 Done). }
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
pose proof(ordinary_copy_expand bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start ev rec Own Room start x y h root stack tail l builder a1 b1 _ ls0 rt0 rv
C Hit M Bx Bf Ba Ent Eval WatchX)as WatchY.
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
assert(FnCode:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),FnCode in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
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

pose proof(cache_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start ev rec y en Frame WatchY)as WatchEn.
assert(O:Ygm start(Yh guestFn_ext_code_of)en).
{ exists out;exact(conj Init(Yn _ _ _ _ _ _ Path In)). }
pose proof(YipB bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ev rec
input ctxt s0 k lower h root stack tail l a1 b1 en z v D U P Nib Sp Pl Bounds Order Early O Room Sub
CodeSite ltac:(lia)Ben Kaddr Body(proj1 WatchEn))as ReadyZ.
pose proof(ordinary_external_cache bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Sub Room Bounds
input ctxt s0 k en z v lower _ D O U P ltac:(lia)Nib Sp Pl Early Kaddr Hi Fit Body
(conj(proj1(proj2(proj1(proj1 WatchEn))))(proj2 WatchEn)))as Gz.
pose proof(conj ReadyZ(proj2 Gz))as WatchZ.
pose proof(path_mapped _ _ _ _ Ms Root)as Mh.
assert(Span:forall site args w,reached copy_guard u site w ->YN site(strlit "buffer_read")args ->
Yad w ev ->copy_span w ev args).
{ intros site args w Here AtCall Bw.
exact(Y6N h ev rec Mh Fr Gap(proj1(proj1(proj1(proj2 Bh))))Buf Copy h eq_refl
(Y8g h ev(proj1 Mh)Warm Code)u Next site args w Here AtCall Bw). }

destruct(ordinary_copy_end bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start ev rec Own Room h root stack tail l N u fin r
(path_mapped _ _ _ _ Mh Next)
(conj(Yji z u h root stack ev rec tail l bs tx msg fence first N eq_refl Jz)(conj Bz
(cache_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start ev rec z u eq_refl WatchZ)))
Span Tail Good)as(_&_&Field).
exact(cache_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start ev rec fin z0(eq_trans F Ft)Field).
Qed.
End Account.

End ClearArea.
End QcwG.

Module QcwH.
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
Import QXd Qeo Qbg QbY4 Qxf QbMw QbHk QbHn QbHm QY QT QU Qkv QeZ Qd3 Qfb Qb3 QGW QAT QGa QaJ QZ Qap QFs Qaj QwN QEe QaC QaU QgF Qoo QcJp QQ Qa8 QCY Qbm Qab QaE QJ Qgr Qac Qag QWR QhT Qiu QN QGL Qa2 QG Qat QkM Qaz Qby Qgy Qae QS8 QcJr QaI.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate Yi dispatcher guestAst.

Import Qgd Qah Qb5u QmT QbF QaF QQ QaL QaE Qcu Qac Qmq QCo Qoy Qb5q QcJ QiI Qpk QN Qat Qad Qbp Qct.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qb5P QbB Qcm Qa4 Qbe Qps Qb4 Qjo QaD Qcg Qaa Qaf Qac Qae Qap Qat QaE Qiv.
Import HostMemory.
Import Qcvm QcvW Qir QcvY Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcvt QbT.
Section Driver.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(QcvW.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Done s:=(process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.


Local Abbreviation move:=(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns).

 
Lemma ordinary_routed_cache(a out:S)ev rec op name body:
(exists n,Ygc(n2w op)dispatcher=Some(n,Some(handler_leaf name))) ->
FLOOKUP Yi name=Some([], (body,One)) ->
eval a Yaq=Some(ValWord(n2w op)) ->mapped a ->
YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
(forall h y r,reached YA a body h ->
Yl h=Yl a ->evaluate(body,h)=(r,y) ->Yaf r ->
lower<=clock y ->G h ->Ya3 y ev rec/\G y) ->
evaluate(YA,a)=(None,out) ->lower<=clock out ->G a ->G out.
Proof.
intros Route Lookup Fetch M Fe Gap Low Body Call Time Live.
set(en:=Ya0 a(n2w op)).
pose proof(YiO YA a a out _(proj1 M)(reached_root _ _)Fetch Call)as Dispatch.
set(P:=fun x:S=>Ya3 x ev rec/\G x).
assert(Pcl:forall x y:S,Yl y=Yl x ->P x ->P y).
{ intros x y SF(St&R);split;[change(Ya3(Yl y)ev rec);now rewrite SF|exact(move x y SF R)]. }
assert(Act:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->P z).
{ intros z r Run Good.
assert(Hop:Ya en(strlit "op")(n2w op)).
{ unfold Ya,en,Ya0;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(Yzw YA a en z op _ _ ret Route Lookup(proj1 M)Hop Dispatch Run)
as(h&y&val&Visit&Eq&Eval&Fin).
exact(Pcl y z Fin(Body h y _ Visit Eq Eval Logic.I(N.le_trans _ _ _ Time(Ya6 _ _ _ _ _ _ _ _ Visit Call Eval))(move a h Eq Live))).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(Yzv YA a en z op _ _ exn Route Lookup(proj1 M)Hop Dispatch Run)
as(h&y&Visit&Eq&Eval&Fin).
exact(Pcl y z Fin(Body h y _ Visit Eq Eval eq_refl(N.le_trans _ _ _ Time(Ya6 _ _ _ _ _ _ _ _ Visit Call Eval))(move a h Eq Live))).
}
destruct(YaN YI YA a)as(k&W).
destruct(Yhj a out _ k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(move z(set_locals(locals a)z)eq_refl(proj2(Act z _ Run Logic.I))).
- destruct(Act z _ Run eq_refl)as((Ez&Cz&Bz&Sz) &Rz).
pose proof(YQ _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhs caught out exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Exec&End).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(Ytt entry u ev rec err v Mz Bz Ez Fe Cz Low Gap Arg Exec)as(Keys&Words).
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom&_&Byte&_).
pose proof(proj1(proj1 Rz))as(hp&os&fs&warm&Ptr&_).
apply(move u out End).
refine(ordinary_keep start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
Owned Room entry u hp Mz Ptr Dom Byte _ _(move z entry eq_refl Rz)).
+exact(Yap _ _(proj1 ws_pointer_after_init) (Yh guestFn_frame_exception,entry) (proj1 Mz)eq_refl _ _ Exec).
+split;[exact Keys|intros p Bound;apply Words;lia].
Qed.
End Driver.

End ClearArea.
End QcwH.

Module QcwI.
Import Qgd QT QY QU.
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
Import Qef QbgK QL3 Qfb Qb3 Qan QaJ Qap QSs QFs Qaj QgL QgF Quo QQ QbT Qbm Qab QA1 QVg Q5v Qai QJ Qag Q9q QS8 QUG Qaa QaR QN Qaq QkE Q7Y QG Qae.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Import Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qcef Qceg Q1s Qwy QaA QbG Qar QcJ Qct Qd0 QceV Qmq Qoy QEo Qaz Qfn Qcg QaU QdC Qac Qb3.

Import Qcin Qcvt QcwA QcvW Qcvm QoA.
Section Self.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:S=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let base:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Hypothesis Cover:forall b len,base b len ->owns b len.
Hypothesis Room:w2n msg+176<=w2n packet.

Theorem ordinary_selfbalance_handler input ctxt s0 k lower(h t:S)ev rec r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ygm start(Yh guestFn_op_selfbalance)h ->
Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->
YbM bs tx log bo arr floor ->w2n(YE bs)+59<=w2n tx ->
Yay h ev rec ->YH ev ->w2n rec+104<=w2n ev ->
YdR h bs pl rows n bo arr tx log builder msg fence first ->
YcB bs tx msg fence first h ev ->
let CacheLive:=QcvW.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in
(Yaw h/\CacheLive h) ->evaluate(Yh guestFn_op_selfbalance,h)=(r,t) ->Yaf r ->lower<=clock t ->
Yay t ev rec/\(Yaw t/\CacheLive t).
Proof.
intros D start builder U P(out&Init&Path)Nib SpongePl Pl(BL&LB&BA&AT&AF)GapKey St Fr Gap Ix T CacheLive Rh Body Good Low.
pose proof(Yn _ _ _ _ _ _ Init Path)as Root.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Root)as Mh.
assert(Sponge:w2n YG<=w2n bs)by lia.
assert(Own:owns packet bytes)by(apply Cover;right;auto).
destruct T as(cm&target&Ptr&Name&Key&Lim).
assert(Range:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Lim as[->|L];[left|now right].
pose proof(proj1 Ix)as(hp&_&_&_&_&_&Cap&_&_&_&Fit&CapEnd&_).
change(w2n Yz)with scratchStart in Cap;lia. }

refine(Ygn3 _ h h t ev cm target r
(fun x=>Yay x ev rec/\(Yaw x/\CacheLive x)) (reached_root _ _)Mh Fr Range Ptr Name
(fun x Q=>proj1(proj1(proj1 Q)))_ _ _(conj St Rh)Body Good).
- intros x y Eq(Stx&Rx);split.
+change(Yay(Yl y)ev rec);now rewrite Eq.
+split.
*exact(Qgd.Yce x y Eq(proj1 Rx)).
*exact(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns x y Eq(proj2 Rx)).
- intros stmt x y o fuel Check Mx(Stx&Rx)Step Flow.
destruct(Ys5 stmt x y ev rec fuel o Check Mx Fr(proj1 Stx)Step Flow)as(_&Keys&W).
destruct(evaluate_invariants _ _ _ _ Step)as(Dom&_&Bt&_).
split.
+assert(L:w2n(n2w 0:word 64)+8<=scratchStart)by(vm_compute;discriminate).
destruct(YT9 x ev rec _ Fr Gap Stx L)as(Clear&_&Cell).
exact(proj1(Y1v stmt x y ev rec fuel o _ _ Check Mx Fr Gap Clear Cell Step Flow)).
+pose proof(proj1(proj1(proj2 Rx)))as(hp&os&fs&wm&H&_&Max&_).
assert(K:forall i,List.In i Yiy ->FLOOKUP(globals y)i=FLOOKUP(globals x)i).
{ intros i I;apply Keys;apply in_or_app;now right. }
split.
*refine(proj2(Yi0J bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns x y hp
Mx Own Room Dom Bt H K _(conj(proj1(proj2 Rx))(proj1 Rx)))).
intros p Bound;apply W;exact(N.le_trans _ _ _ Bound Max).
*refine(ordinary_keep start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
Own Room x y hp Mx H Dom Bt(YisO stmt x y fuel o Check Mx Step Flow)_(proj2 Rx)).
split;[exact K|exact W].
- intros en z v Site(mid&Fee&Eq)Arg Q Get.
pose proof(YiAo h mid en ev Mh(proj1(proj1 St))Fr Fee Eq)as Outer.
pose proof Outer as(Dom&B&Keys&Words).
pose proof(proj1(proj1 St))as A;pose proof(proj1(proj1(proj1 Q)))as Ae.
pose proof(YE0 ev bs pl rows n bo arr tx log builder msg fence first h en
(conj A Ix)Keys(eq_trans Ae(eq_sym A))Dom B(fun q H=>Words q(or_introl H)))as EnIx.
pose proof EnIx as(_&Live&_&Reads).
pose proof(proj2(YBE h en ev bs pl rows n bo arr tx log builder msg fence first(proj1 Ix)Outer))as Pass.
pose proof(Ywd bs tx msg fence first en target
(Ylm bs tx msg fence first h en target Pass Key)Reads)as Query.
assert(Phase:YGd true en tx target).
{ destruct Query as[[L|H]|[R _]].
- left;right;exact(Yi3j en bs pl rows n bo arr tx log builder msg fence first target Live Reads L).
- left;left;exact(conj(proj1 Reads)H).
- right;exact R. }
destruct(YeV en ev rec(proj1 Q))as(sp&Sp&SpBound&Cap).
pose proof(Ya6 _ _ _ _ _ _ _ _ Site Body Get)as Time.
pose proof(Yn _ _ _ _ _ _ Root Site)as Hit.
pose proof(path_mapped _ _ _ _ Map Hit)as Men.
assert(High:forall x,w2n rec<=w2n x ->memory z x=memory en x)
by(intros x X;exact(YIF input ctxt s0 k en z v x sp lower bs pl rows n bo arr tx log builder msg fence first D Hit Live target Phase Arg Sp ltac:(lia)ltac:(lia)U P Get ltac:(lia))).
assert(Gk:forall k0,List.In k0 frame_keys ->FLOOKUP(globals z)k0=FLOOKUP(globals en)k0).
{ intros k0 Ik;cbn[frame_keys List.map List.In]in Ik.
destruct Ik as[<-|[<-|[<-|[<-|[<-|[]]]]]].
+exact(YsV en z _(proj1 Men)Get _(or_introl eq_refl)).
+exact(YsV en z _(proj1 Men)Get _(or_intror(or_introl eq_refl))).
+exact(YsV en z _(proj1 Men)Get _(or_intror(or_intror(or_introl eq_refl)))).
+exact(YsV en z _(proj1 Men)Get _(or_intror(or_intror(or_intror eq_refl)))).
+pose proof(YKC en z sp v Men Sp Get)as Sz;transitivity(Some(ValWord sp));[exact Sz|symmetry;exact Sp]. }
pose proof(YJf en z ev rec Fr Gap Gk High(proj1 Q))as Stack.

split;[exact Stack|].
assert(O:Ygm start(Yh guestFn_get_account)en).
{ exists out;exact(conj Init(Yn _ _ _ _ _ _ Path Site)). }
exact(ordinary_getter_cache input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en z v target
D U P Nib SpongePl Pl ltac:(lia)ltac:(lia)O Hit Get ltac:(lia)Room Cover Arg GapKey ltac:(lia)
(Ylm bs tx msg fence first h en target Pass Key) (proj2 EnIx) (proj1(proj2 Q))(proj2(proj2 Q))).
Qed.
End Self.

End ClearArea.
End QcwI.

Module QcwJ.
Import QcwC QgZ QcgS QVE QdC Qa8 Qaz Qwy Qag QdB QbR.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjl Qeo QjA QkP QbVy QXV QbHP QOu QbHK Qar Qe2 QU Qke Qnk Qau Qan QZ Qap QcH Qaj Qn5 QgL QaU Qbq QqH QdX QQ QbT QbP QeF Qab Qai Qcg QJ QeI Qac Q9q Qcbd Qaa QaR QN QkE QG QEo Qxe Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import Qmq QlD QceT QcJ Qct Qoy Qaq Qad.

Import Qcef QSs Qg7 Qa3 QaA QbG Qd0 Qh4 Qan Qaj QT QcgT QcgO QbSC Qcw9 QcwA QcvW Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Section Account.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(stop:word 64)(owns:word 64->N->Prop).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Let Active:=fun s:S=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\
Yaw s/\Ye3 dir(w2n arr+128) (w2n tx)owns s.
Variables ev rec:word 64.
Let Ready:=fun s:S=>Active s/\Ya3 s ev rec.


Theorem ordinary_balance_handler input ctxt s0 k lower h root stack tail l aa ak fb z r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->
YbM bs tx log bo arr floor ->w2n(YE bs)+64<=w2n arr+128 ->
Ygm start fb h ->w2n msg+176<=w2n packet ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
(fb=Yh guestFn_op_balance \/fb=Yh guestFn_op_extcodehash \/fb=Yh guestFn_op_extcodesize) ->
Ycc h root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak h ->
evaluate(fb,h)=(r,z) ->Yaf r ->lower<=clock z ->
let Live:=live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in
(Ready h/\Live h) ->Ready z/\ Live z.
Proof.
intros D start U P Nib Sponge Pl Bounds Early(out&Init&In)Room Sub Kind Bh Run Good Time Live Rh.
pose proof(Qaa.Yn _ _ _ _ _ _ Init In)as Visit.
assert(Own:owns packet(w2n stop-w2n packet))by(apply Sub;right;auto).
assert(B:owns bs 80)by(apply Sub;left;left;left;left;auto).
assert(T:owns tx 72)by(apply Sub;left;left;right;auto).
assert(Fn:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
pose proof Bounds as(BL&LB&BA&AT&AF).
assert(Core:forall en t v a b,
reached fb h(Yh guestFn_get_account)en ->
reached QG.entry_call start(Yh guestFn_get_account)en ->lower<=clock t ->
Ycc h root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b en ->
Ya en(strlit "addr")(ev+n2w 240)%w ->evaluate(Yh guestFn_get_account,en)=(Some(panSem.Return v),t) ->
(Ready en/\Live en) ->Ready t/\Live t).
{ intros en t v a b Site Root Low Inv Key Body(Re&Ce).
assert(Origin:Ygm start(Yh guestFn_get_account)en)
by exact(ex_intro _ out(conj Init(Qaa.Yn _ _ _ _ _ _ In Site))).
split.
- exact(YipC bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ev rec
input ctxt s0 k lower h root stack tail l a b en t v D U P Nib Sponge Pl ltac:(lia)ltac:(lia)ltac:(lia)Origin Room Sub Root Low Inv Key Body Re).
- pose proof Inv as(N&Ien&_&Ix&_).
destruct(YaM _ _ _ N)as((Fr&_&_) &_).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yz<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yz)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
exact(proj2(ordinary_getter_cache input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en t v _
D U P Nib Sponge Pl ltac:(lia)ltac:(lia)Origin Root Body Low Room Sub Key ltac:(lia)ltac:(lia)
(or_introl(or_intror(conj Hi Fit)))Ix(proj1(proj2(proj1 Re)))Ce)). }
destruct Kind as[->|[->| ->]].
- exact(cache_account_tail bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start ev rec Own Room
input ctxt s0 k _ YCl Yj1 false h z r lower root stack tail l _ aa ak
D op_balance_shape(proj1 account_tails_checked)YyA Visit B T Fn Rh Bh ltac:(lia)U P Run Good Time Core).
- exact(cache_account_tail bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start ev rec Own Room
input ctxt s0 k _ QjA.hash_tail Yj1 false h z r lower root stack tail l _ aa ak
D op_extcodehash_shape(proj2 account_tails_checked)YyA Visit B T Fn Rh Bh ltac:(lia)U P Run Good Time Core).
- refine(cache_account_tail bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start ev rec Own Room
input ctxt s0 k _ size_tail YBo true h z r lower root stack tail l _ aa ak
D op_extcodesize_shape(proj1 size_checks) (proj2 size_checks)Visit B T Fn Rh Bh ltac:(lia)U P Run Good Time _).
intros en t v a b Site Root Low Inv Key Body(Re&Ce).
assert(Origin:Ygm start(Yh guestFn_ext_code_of)en)
by exact(ex_intro _ out(conj Init(Qaa.Yn _ _ _ _ _ _ In Site))).
pose proof(proj1(proj1 Ce))as(hp&os&fs&wm&Ptr&_&Max&BT&TF&FM&MF&Fh&_).
assert(Order:Yaj bs tx)by(split;[apply YlF|];lia).
split.
+exact(YipB bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ev rec
input ctxt s0 k lower h root stack tail l a b en t v D U P Nib Sponge Pl Bounds Order Early Origin Room Sub Root Low Inv Key Body Re).
+pose proof Inv as(N&Ien&_&Ix&_).
destruct(YaM _ _ _ N)as((Fr&_&_) &_).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yz<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yz)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
exact(proj2(ordinary_external_cache bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Sub Room Bounds
input ctxt s0 k en t v lower _ D Origin U P Low Nib Sponge Pl Early Key Hi Fit Body(conj(proj1(proj2(proj1 Re)))Ce))).
Qed.
End Account.

End ClearArea.
End QcwJ.

Module QcwK.
Import QcwG BBCopy QbM QgZ Qa8.
Import QaF Qgd QT QY QU.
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
Import Qef QbgK QL3 Qfb Qb3 Qan QaJ Qap QSs QFs Qaj QgL QgF Quo QQ QbT Qbm Qab QA1 QVg Q5v Qai QJ Qag Q9q QS8 QUG Qaa QaR QN Qaq QkE Q7Y QG Qae.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Import Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qcef Qceg Q1s Qwy QaA QbG Qar QcJ Qct Qd0 QceV Qmq Qoy QEo Qaz Qfn Qcg QaU QdC Qac Qb3.

Import Qcin Qcvt QcwA Qcvm QoA.

Import Qdg QbP QcwH QcwI QRv QGL.


Import QjA QcwJ QlD.


Import Qcj9 QcgW QcJX Qcw7 Qcd Qah QGW QGa QwN QEe Qkv Qb6 QbHm QaI Qaq QaC QiD Qir QAT Qoo QkM QcvW.
Import Parameters.

Theorem ordinary_tstore_dispatch input ctxt s0 k lower(pre a b:S)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start YA a ->
YbM bs tx log bo arr floor ->w2n(YE bs)+64<=w2n log ->Ybt a log ->
(forall p len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop p len ->owns p len) ->
w2n msg+176<=w2n packet ->
Yl a=Yl pre ->Yaw pre ->YbR start pre ->
eval a Yaq=Some(ValWord(n2w 93)) ->evaluate(YA,a)=(None,b) ->lower<=clock b ->
let G:=live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in
G a ->G b.
Proof.
intros D start M0 Site Bounds KeyGap Names Base Room Equal Links(ev&rec&tail&root&stack&X&Nest&_)Fetch Call Cut G Ga.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YcD pre ev rec X)as Floor.
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof(proj1(proj1 Ga))as(hp&_&_&_&_&_&Top&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(Yfr input ctxt s0 k a bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(Yjt input ctxt s0 k a D Site)as(block&kb&Low&Al&B&Key&Hi).
rewrite Bs in B;injection B as<-.
destruct(Ylp input ctxt s0 k a _ _ D Site(reached_root _ _))as(bs0&B&K0).
rewrite Bs in B;injection B as<-.
assert(Lo:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
assert(Own:owns packet(w2n stop-w2n packet))by(apply Base;right;auto).
assert(Simple:List.In 93 YAT)by(cbn;tauto).
refine(ordinary_routed_cache start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Own Room
a b ev rec 93 _ _(YFI 93 Simple)(YFH 93 Simple)Fetch M Fr Gap Floor _ Call Cut Ga).
intros h y r At Frame Body Good Tick(Reg&Cold&Cache).
change(reached YA a(Yh guestFn_op_tstore)h)in At.
change(evaluate(Yh guestFn_op_tstore,h)=(r,y))in Body.
pose proof(Yn _ _ _ _ _ _ Site At)as Hit.
pose proof(eq_trans Frame Equal)as E.
pose proof(Yce pre h E Links)as L.
pose proof(Yer pre h ev rec(f_equal(@Yy _)E)X)as St.
assert(Gl:globals h=globals a)by exact(f_equal(@globals _ _)Frame).
assert(J:Ybt h log)by(unfold Ybt;rewrite Gl;exact Names).
rewrite<-Gl in Key,K0.
assert(Keep:forall more,Y7 h bs tx msg fence first more ->
Ybs y bs pl rows n bo arr tx log buf ws dir floor msg fence first more packet(w2n stop-w2n packet) /\Ya3 y ev rec).
{ intros more T.
set(wide:=fun p l=>owns p l \/more p l).
pose proof(Yid h bs tx msg fence first owns more(proj1 Reg)T)as All.
destruct(YipG bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide
(fun p l Q=>or_introl(Base p l Q))Room Bounds start h y ev rec kb r M0 Hit Fr Gap Key Lo Hi KeyGap J K0 Order
(proj1 St)(conj(conj All(proj2 Reg))L)Body Good)as(((Rw&Cat) &_) &End).
exact(conj(conj(Yej y bs tx msg fence first more wide Rw(fun p l H=>or_intror H))Cat)End). }
destruct(Keep owns(proj1 Reg))as(R&End);split;[exact End|split;[exact R|]].
assert(Msg:Yam h bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)
by(exact(Yej h bs tx msg fence first _ owns(proj1 Reg) (fun p len A=>Base p len(or_introl A)))).
pose proof(YRQ h bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb Lo Hi)as Apart.
pose proof(YRS h bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev kb
(YRR h _ _ _ _ _ _ _ _ _ _ _ _ _ Msg Apart))as Ready.
pose proof Bounds as(BL&LB&BA&AT&_).
pose proof(proj1 Order)as BK.
change(w2n hp<=scratchStart)in Top.
assert(W:forall addr,w2n kb+32<=w2n addr ->YisV h bs tx log msg fence first addr ->memory y addr=memory h addr).
{ intros addr Past Mode.
assert(Small:w2n addr+8<=scratchStart).
{ destruct Mode as(more&p&len& (top&_&_&_&_&_&Lim&_&_&_&_&_&_&_&_&_&_&_&_&Bound) &O&_&Cell).
pose proof(proj2(proj2(Bound p len O)))as Limit;change(w2n top<=scratchStart)in Lim;unfold YB in Cell;lia. }
destruct(YT9 h ev rec addr Fr Gap St Small)as(Clear&_&Live).
exact(proj2(proj2(Yisi h y bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev rec kb r addr
(path_mapped _ _ _ _ M0 Hit)Ready(proj1(proj1 St))Fr Gap Key ltac:(lia)BL ltac:(lia)
(proj1 J)(proj2 J)K0 Order Floor St Body Good ltac:(lia)Past Clear Live Mode))). }
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
refine(cache_after_reserved_writes start h y bs pl rows n bo arr tx log buf msg fence first packet Dom Byte
(Yap _ _(proj1 ws_pointer_after_init)(Yh guestFn_op_tstore,h) (proj1(path_mapped _ _ _ _ M0 Hit))eq_refl _ _ Body)
(fun more T=>proj1(proj1(Keep more T)))_ _ Cold Cache).
- intros more T p len addr O High Cell;pose proof(proj1 Cell).
apply W;[lia|exists more,p,len;split;[exact T|split;[exact O|split;[split;[right;lia|lia]|exact Cell]]]].
- intros world Name _ addr From To.
rewrite Gl in Name,Key.
pose proof(proj2(Yhxq input ctxt s0 k a world kb D Site Name Key)).
apply W;[lia|exists owns,(n2w 88),(w2n bs+80-88);split;[exact(proj1 Reg)|split]].
+apply Base;left;left;left;right;right;right;right;right;auto.
+unfold YB;change(w2n(n2w 88:word 64))with 88;lia.
Qed.

End ClearArea.
End QcwK.

Module QcwL.
Import QcwG BBCopy QbM QgZ Qa8.
Import QaF Qgd QT QY QU.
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
Import Qef QbgK QL3 Qfb Qb3 Qan QaJ Qap QSs QFs Qaj QgL QgF Quo QQ QbT Qbm Qab QA1 QVg Q5v Qai QJ Qag Q9q QS8 QUG Qaa QaR QN Qaq QkE Q7Y QG Qae.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Import Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qcef Qceg Q1s Qwy QaA QbG Qar QcJ Qct Qd0 QceV Qmq Qoy QEo Qaz Qfn Qcg QaU QdC Qac Qb3.

Import Qcin Qcvt QcwA QcvW Qcvm QoA.

Import Qdg QbP QcwH QcwI QRv QGL.


Import QjA QcwJ QlD.

Definition ordinary_balance_entry(pre:S)bs pl rows n bo arr tx log buf dir msg fence first owns:=
Yaw pre/\Ye3 dir(w2n arr+128) (w2n tx)owns pre/\
exists root stack ev rec tail l aa ak,
Ycc pre root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak pre.

Theorem ordinary_balance_dispatch input ctxt s0 k lower(pre a b:S)op bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ygm start YA a ->mapped a ->
Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->
YbM bs tx log bo arr floor ->w2n(YE bs)+64<=w2n bo ->
(forall p len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop p len ->owns p len) ->
w2n msg+176<=w2n packet ->
Yl a=Yl pre ->
ordinary_balance_entry pre bs pl rows n bo arr tx log buf dir msg fence first owns ->
YbR start pre ->(op=60 ->Yd8 a) ->
(op=60 \/(op=49 \/op=63 \/op=59)) ->eval a Yaq=Some(ValWord(n2w op)) ->evaluate(YA,a)=(None,b) ->lower<=clock b ->
let G:=QcvW.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in
G a ->G b.
Proof.
intros D start U P(out&Init&Reach)M Nib Sponge Pl Bounds Key Base Room Equal
(Links&Covered&root&stack&ev&rec&tail&l&aa&ak&Inv)Bank Copy Byte Fetch Call Time G Ga.
pose proof Inv as(Nest& ( (X&_) &_) &_).
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YcD pre ev rec X)as Floor.
assert(Own:owns packet(w2n stop-w2n packet))by(apply Base;right;auto).
assert(Simple:List.In op YAT)by(destruct Byte as[->|[->|[->| ->]]];cbn;tauto).
refine(ordinary_routed_cache start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Own Room
a b ev rec op _ _(YFI op Simple)(YFH op Simple)Fetch M Fr Gap Floor _ Call Time Ga).
intros h y r At Frame Body Good Low Gh.
pose proof(eq_trans Frame Equal)as E.
pose proof(Yf6 pre pre h root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak E Inv)
as(N& (Xh&Res&_) &Handles).
pose proof(Yce pre h E Links)as L.
pose proof(Ynv dir(w2n arr+128) (w2n tx)owns pre h E Covered)as C.
pose proof Bounds as(_&_&BA&_).
destruct Byte as[IsCopy|Byte].
{ subst op.
destruct Bank as(e&d&rest&rt&st& ((Act&_) &_) &_&_&_&_&Buf&_).
pose proof(proj1(proj1 X))as Act0;unfold YF in Act,Act0;rewrite Act0 in Act;injection Act as<-.
assert(Bf:Yad h ev)by(change(Yad(Yl h)ev);now rewrite E).
assert(Cp:Yd8 h).
{ intros child A;change(Yyf(memory(Yl h))child=true);rewrite Frame.
apply(Copy eq_refl);change(YF(Yl h)child)in A;now rewrite Frame in A. }
pose proof(proj1(proj1 Gh))as(hp&os&fs&wm&Ptr&_&Max&BT&TF&FM&MF&Fh&_).
pose proof Bounds as(_&_&_&AT&_).
assert(Order:Yaj bs tx)by(split;[apply YlF|];lia).
destruct(ordinary_copy_handler bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ev rec
input ctxt s0 k lower h root stack tail l aa ak _ y r D U P Nib Sponge Pl Bounds Order ltac:(lia)
(ex_intro _ out(conj Init(Yn _ _ _ _ _ _ Reach At)))Room Base eq_refl Cp Bf
(conj N(conj(conj Xh(conj Res(fun _ _=>eq_refl)))Handles))Body Good Low
(conj(conj(conj(proj1 Gh)(conj L C))(proj1(proj1 Xh)))Gh))as((_&Stack) &Post).
exact(conj Stack Post). }
assert(Kind:Yh(YtW op)=Yh guestFn_op_balance \/Yh(YtW op)=Yh guestFn_op_extcodehash \/Yh(YtW op)=Yh guestFn_op_extcodesize)
by(destruct Byte as[->|[->| ->]];[left|right;left|right;right];reflexivity).
destruct(ordinary_balance_handler bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ev rec
input ctxt s0 k lower h root stack tail l aa ak _ y r D U P Nib Sponge Pl Bounds ltac:(lia)
(ex_intro _ out(conj Init(Yn _ _ _ _ _ _ Reach At)))Room Base Kind
(conj N(conj(conj Xh(conj Res(fun _ _=>eq_refl)))Handles))Body Good Low
(conj(conj(conj(proj1 Gh)(conj L C))(proj1(proj1 Xh)))Gh))as((_&Stack) &Post).
exact(conj Stack Post).
Qed.

End ClearArea.
End QcwL.

Module QcwM.
Import QaF Qgd QT QY QU.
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
Import Qef QbgK QL3 Qfb Qb3 Qan QaJ Qap QSs QFs Qaj QgL QgF Quo QQ QbT Qbm Qab QA1 QVg Q5v Qai QJ Qag Q9q QS8 QUG Qaa QaR QN Qaq QkE Q7Y QG Qae.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Import Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qcef Qceg Q1s Qwy QaA QbG Qar QcJ Qct Qd0 QceV Qmq Qoy QEo Qaz Qfn Qcg QaU QdC Qac Qb3.

Import Qcin Qcvt QcwA QcvW Qcvm QoA.

Import Qdg QbP QcwH QcwI QRv QGL.

Theorem ordinary_self_dispatch input ctxt s0 k lower(pre a b:S)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ygm start YA a ->mapped a ->
Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->
YbM bs tx log bo arr floor ->w2n(YE bs)+64<=w2n bo ->
(forall p len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop p len ->owns p len) ->
w2n msg+176<=w2n packet ->
YbR start pre ->Yl a=Yl pre ->
Yaw pre ->(forall ev,YF pre ev ->YcB bs tx msg fence first pre ev) ->
eval a Yaq=Some(ValWord(n2w 71)) ->evaluate(YA,a)=(None,b) ->lower<=clock b ->
let G:=QcvW.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in
G a ->G b.
Proof.
intros D start U P(out&Init&Reach)M Nib Sponge Pl Bounds Key Base Room
(ev&rec&tail&root&stack&X&Nest&_)Equal Links Target Fetch Call Time G Ga.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YcD pre ev rec X)as Floor.
assert(Own:owns packet(w2n stop-w2n packet))by(apply Base;right;auto).
refine(ordinary_routed_cache start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Own Room
a b ev rec 71 _ _(YFI 71(or_introl eq_refl))(YFH 71(or_introl eq_refl))Fetch M Fr Gap Floor _ Call Time Ga).
intros h y r At Frame Body Good Low Gh.
pose proof(eq_trans Frame Equal)as E.
assert(St:Yay h ev rec)by(change(Yay(Yl h)ev rec);now rewrite E).
pose proof(Yce pre h E Links)as L.
pose proof Bounds as(_&_&BA&End&_).
assert(K:w2n(YE bs)+59<=w2n tx)by lia.
pose proof(YvE h bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
(Yej h bs tx msg fence first _ owns(proj1(proj1 Gh))(fun p len R=>Base p len(or_introl R)))L K)as Ix.
destruct(ordinary_selfbalance_handler bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Base Room
input ctxt s0 k lower h y ev rec r D U P
(ex_intro _ out(conj Init(Yn _ _ _ _ _ _ Reach At)))Nib Sponge Pl Bounds K St Fr Gap Ix
(YfT bs tx msg fence first pre h ev E(Target ev(proj1(proj1 X))))
(conj L Gh)Body Good Low)as(Stack&_&Post).
exact(conj(proj1 Stack)Post).
Qed.

End ClearArea.
End QcwM.

Module QcwN.
Import Qcid Qcih QcvV Qir.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QaA Qar Q1X QdC Qau QbG Qan Qaj QQ Qai QdA QJ QMf QcbW QcbV Qwy QN QG Qaz Qd0 QV6 Qcc2 QcZO QcZN QcZM QcJ QaR Qaq QU Qb6 QiD QT Qct Qad Qae Qab.
Open Scope N_scope.

Import SourceSemantics.
Import panProps.

Local Opaque evaluate Yi guestAst.


Import Qcw7 Qcvu QcvW Qcc8 Qir Qcd Qah Qaa Qac.
Import finite_map.
Import HostMemory.

Import Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Theorem ordinary_code_from_inputs input ctxt s0 k lower en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(protected:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=w2n arr+128 ->w2n pl<=floor ->
(forall b size,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b size ->protected b size) ->
w2n(YE bs)+64<=w2n arr+128 ->YbM bs tx log bo arr floor ->Ybt en log ->

Ygm start(Yh guestFn_create_finish)en ->
reached QG.entry_call start(Yh guestFn_create_finish)en ->w2n msg+176<=w2n packet ->
ordinary_publications start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop protected en.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Protect KeyEnd Geo Names Origin Root Room
x y hp len rv At Target Code Len Small Range Exec Cut Links Live.
destruct Live as(Reg&Cold&Cache).
assert(J:YUG(Yh guestFn_create_finish))by(split;reflexivity).
pose proof(YHj input ctxt s0 k lower _ en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected
D U P Nib Sponge Bl Arr Floor Protect KeyEnd Geo Names J Origin Root Room
x y hp len rv At Target Code Len Small Range Exec Cut(conj Reg Links))as(New&_).
split;[exact New|].
destruct(history_publication_heap input ctxt s0 k lower _ en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected
D U P Nib Sponge Bl Arr Floor Protect KeyEnd Geo Names J Origin Root Room
x y hp len rv At Target Code Len Small Range Exec Cut Reg Links)as(Frame&Upper).
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom&_&Byte&_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root At))as Mx.
refine(cache_after_reserved_writes start x y bs pl rows n bo arr tx log buf msg fence first packet Dom Byte
(Yap _ _(proj1 ws_pointer_after_init)(Yh guestFn_set_code,x)(proj1 Mx)eq_refl _ _ Exec)
Frame Upper _ Cold Cache).
intros world _(Front&_&_&nib&K&Bound)a Lo Hi.
assert(Order:Ybc start a).
{ intros q Q;rewrite K in Q;injection Q as<-;lia. }
destruct Target as(key&region&Address&Tgt&Size&Cover).
set(wide:=fun b size=>protected b size \/region b size).
pose proof(Yqu x bs tx msg fence first protected region(proj1 Reg)Tgt)as Tables.
assert(Query:Yb5 20 wide key).
{ split;[exact Size|intros c W;destruct(Cover c W)as(b&l&O&FitW);exists b,l;exact(conj(or_intror O)FitW)]. }
assert(Base:forall b l,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b l ->wide b l)
by(intros b l H;left;apply Protect;exact H).
assert(Prefix:wide(n2w 88)(w2n bs+80-88))by(apply Base;left;left;left;right;right;right;right;right;auto).
assert(Cell:YB(n2w 88)(w2n bs+80-88)a).
{ unfold YB;change(w2n(n2w 88:word 64))with 88.
change(2701132496<=w2n world)in Front;lia. }
refine(YidN _ en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet)wide start a M(Yae _ _ _ D)Root Prefix
(Base _ _(or_intror(conj eq_refl eq_refl)))ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)
(ex_intro _ _(ex_intro _ _(conj Prefix Cell)))_
x y hp len rv At(ex_intro _ key(conj Address Query))Code Len Small Range Exec Cut(conj(conj Tables(proj2 Reg))Links)).
refine(YisG _ en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide a
(path_mapped _ _ _ _ M Root)Base Geo Names J Room _ _ Prefix Hi Cell _).
exact(YisK input ctxt s0 k lower _ en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide
D U P Nib Sponge Bl Arr Floor Base KeyEnd Geo Names J Origin Root Room _ _ a Prefix Cell Hi ltac:(lia)Order).
Qed.

End ClearArea.
End QcwN.

Module QcwO.
Import QrX QY Qcd QbUv QiF QhQ.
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

Import Qoy QaA QgG QbA QgZ QbR Qar Qd7 Qah Qb46 QdC QdV QaJ Qa9 QayU QEe Qd5 QQ Qab Qcu QJ QvV QcJ QayZ QqP QRc Qbj QaI QN Qaq QG Qaz Qby Qfg Qad QbDb Qct.
Open Scope N_scope.

Import QcvW QcvV Q3X QcVh Qi4 Qdg QbB Qai Qir Qaa Qac QaL Qbe QaF Qan Qae QU Qao.
Local Opaque evaluate Yi guestAst.

Import Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

 
Lemma ordinary_dispatch_interval input ctxt s0 k s t bs pl rows n bo arr tx log buf cell dir floor msg fence first(owns:word 64->N->Prop)packet stop:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start YA s ->
(forall world hp,Ya9 start world ->Yo s hp ->w2n hp<=w2n Yz ->
(forall key,List.In key Yiy ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\
forall a,w2n world<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
evaluate(YA,s)=(None,t) ->
(forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->
YbM bs tx log bo arr floor ->
let Live:=QcvW.live_child_cache bo arr pl rows n bs cell msg tx log buf dir floor fence first packet stop owns start in
Live s ->Live t.
Proof.
intros D start M0 Site Frame Call Sub(BLg&LBo&BoArr&TxEnd&Low)Live(Reg&Cold&Cache).
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof Reg as(G&Cat).
pose proof G as(hp&old&fresh&warm&L).
change(YF8 s bs tx msg fence first hp old fresh warm owns)in L.
pose proof L as(H&Al&Max&BL&TL&MF&Fst&Limit&Bs&TG&Block&Tx&Warm&Gr&ND&Bounds).
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;left;right;right;right;right;right;auto).

pose proof Cache as(world&item&owner&size&_&_&_&_&Work&Place&CLive&_).
pose proof CLive as(h&Ptr&_&_&_&Name& (_&Slot) &_&Room&_).
pose proof Place as(lo&hi&_&tab&_&_&_&_&Eq&Limit0&_).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
destruct(Frame world hp Work H Max)as(Keys&W).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
assert(Stop:Yo t hp)by(unfold Yo;rewrite Keys by(cbn;tauto);exact H).
pose proof(Yap _ _(proj1 ws_pointer_after_init)(YA,s)(proj1 M)eq_refl _ _ Call)as Ws.
destruct(packet_interval start s t hp hp bs pl rows n bo arr tx log buf msg fence first packet owns world H Stop Al
(conj(N.le_refl _)Max)Dom Byte(Keys(strlit "bs")ltac:(cbn;tauto)) (Keys(strlit "ts")ltac:(cbn;tauto))
Ws Name(fun a Bound End=>W a ltac:(lia)End)G Cold Cache)as(GroupT&ColdT&CacheT).
split;[split;[exact GroupT|]|exact(conj ColdT CacheT)].
assert(RowWords:forall items,YcY s hp owns items ->
forall a,Yh9 bs tx msg items a ->memory t a=memory s a).
{ intros items Group a[C|[C|[C|(r&b&len&R&Seg&C)]]];unfold YB in C;try solve[apply W;lia].
destruct(proj1 Group r R)as(Ready&Apart).
pose proof(Yet3 s hp r bs b len Ready Seg(Apart _ _ b len Prefix Seg)).

destruct Ready as(Base&_&Str&Ready0).
pose proof(YcA s hp _ _ _ _ Ready0 Base Str b len Seg).
apply W;lia. }
refine(Yesx s t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet)hp hp old fresh warm
M Cat L _ Stop(N.le_refl _) (Keys(strlit "bal_accounts")ltac:(cbn;tauto)) (Keys(Yag false)ltac:(cbn;tauto))Dom Byte _ _).
+intros a[C|[C|[C|(r&b&len&In&S&C)]]];apply(RowWords _ Gr);[now left|right;now left|right;right;now left|].
right;right;right;exists r,b,len;split;[apply in_or_app;now left|auto].
+intros ps rs zs Dir Floors b len Piece a C.
pose proof(Ync _ _ _ _ _ _ Dir b len Piece);destruct Dir as(_&_&_&_&_&Lists).
pose proof(YuU s hp dir ps rs zs floor Lists Floors b len Piece).
unfold YB in C;apply W;lia.
+intros ix IxName Ready Start b len Seg a C.
pose proof(Yda s hp ix b len Ready Seg).
unfold YB in C;apply W;lia.
Qed.


Lemma ordinary_memory_dispatch input ctxt s0 k head pre s t lower v bs pl rows n bo arr tx log buf cell dir floor msg fence first(owns:word 64->N->Prop)packet stop:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start driver head ->reached driver head YA s ->
QbB.driver_prefix head pre ->lower+1<=clock pre ->Yl s=Yl pre ->
YbR start pre ->Ycj s ->Ymr s v ->
eval s Yaq=Some(ValWord(n2w v)) ->evaluate(YA,s)=(None,t) ->
(forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->
YbM bs tx log bo arr floor ->
let Live:=QcvW.live_child_cache bo arr pl rows n bs cell msg tx log buf dir floor fence first packet stop owns start in
Live s ->Live t.
Proof.
intros D start M U P Root At Prefix Cut Eq Bank Stack Kind Fetch Call Sub Bounds Live R.
refine(ordinary_dispatch_interval input ctxt s0 k s t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet stop
D M(Yn _ _ _ _ _ _ Root At)_ Call Sub Bounds R).
intros world hp(Front&_)H Lim.
destruct(YiVb input ctxt s0 k head pre s t lower v hp D M U P Root At Prefix Cut Eq Bank H Lim Stack Kind Fetch Call)as(_&Keys&W).
split;[exact Keys|intros;apply W;lia].
Qed.

Lemma ordinary_arithmetic_dispatch input ctxt s0 k s t op bs pl rows n bo arr tx log buf cell dir floor msg fence first(owns:word 64->N->Prop)packet stop:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start YA s ->
Ycj s ->Ykf op ->
eval s Yaq=Some(ValWord(w2w op)) ->evaluate(YA,s)=(None,t) ->
(forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->
YbM bs tx log bo arr floor ->
let Live:=QcvW.live_child_cache bo arr pl rows n bs cell msg tx log buf dir floor fence first packet stop owns start in
Live s ->Live t.
Proof.
intros D start M Site Stack Ar Fetch Call Sub Bounds Live R.
refine(ordinary_dispatch_interval input ctxt s0 k s t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet stop
D M Site _ Call Sub Bounds R).
intros world hp(_&_& (digits&Ptr&Bound) &_)H Lim.
assert(Dig:YhA start world).
{ intros q Q;assert(q=digits)by exact(Yc0 _ digits q Ptr Q);subst q;exact Bound. }
destruct(YgLY input ctxt s0 k s t op world D M Site Ar Fetch Call Dig Stack)as(_&Keys&_&_&W).
split;[exact Keys|intros;apply W;change(w2n hp<=scratchStart)in Lim;lia].
Qed.

End ClearArea.
End QcwO.

Module QcwP.
Import QfJ QbR QdV Qar.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qcr QZ QaC QgO Qd5 QQ Qab Qbs Qgr Qac QJ QiX QaI QN Qaq Qad Qae.

Open Scope N_scope.

Import Qbj Qbb Qbd Qbt QcF Qdc QaW Qa5 QaR Qb9 QaQ Qfi.

Import QcZV QlD QcTh QayZ QcJ Qct Qes QbNi QcZo QcZm Qme QceY Qar QaA QrX.
Import HostMemory.
Import Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qas QOK QcM Ql7 Qn7 Q3X Qol QhF QNQ QZT QcL.
Import Parameters.


Import QciW QcCd Qb6 QiD Qb47.

Import QTS QbUq QcPT QdC QaJ QcvW Qir Qah Qao Qcu QbA QG.
Local Opaque evaluate Yi.
Lemma ordinary_blockhash start(s t:S)bs pl rows n bo arr tx log buf cell dir floor msg fence first(other:word 64->N->Prop)packet stop:
mapped start ->reached QG.entry_call start YA s ->
Ycj s ->eval s Yaq=Some(ValWord(n2w 64)) ->evaluate(YA,s)=(None,t) ->
(forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->other x len) ->
YbM bs tx log bo arr floor ->
let Live:=QcvW.live_child_cache bo arr pl rows n bs cell msg tx log buf dir floor fence first packet stop other start in
Live s ->Live t.
Proof.
intros M0 Site(ev&rec&Fr&Small&Space&Stack)Fetch Call Sub Geo Live((More&Cat) &
(world&item&Gaps&Place&Cache&Journal&Group) &
(u&q&owns&bytes&Region&MsgGap&Owned&End&Work&Placed&L&Gap&Apart&Tables)).
destruct(live_cache_unique s world item u q Cache L)as(-> & ->).
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof More as(hp&os&fs&warm&H&Al&Max&BL&TL&MF&Fst&Limit&Bs&_).
change(w2n hp<=scratchStart)in Max.
destruct(YgLO start s t ev rec _ bs M0 Site ancestor_byte_checked Fetch Fr Small Space Stack Bs ltac:(lia)Call)
as(St&Keys&W).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
assert(Transfer:forall X,(forall b len,other b len ->X b len) ->Y7 s bs tx msg fence first X ->
Ybs t bs pl rows n bo arr tx log buf cell dir floor msg fence first X packet(w2n stop-w2n packet)).
{ intros X Covered R.
exact(YiFt s t bs pl rows n bo arr tx log buf cell dir floor msg fence first X packet(w2n stop-w2n packet)
M(conj R Cat) (fun b len B=>Covered _ _(Sub b len B))Geo Keys Dom Byte W). }
split;[exact(Transfer other(fun _ _ O=>O)More)|].
assert(Frame:forall X,Y7 s bs tx msg fence first X ->
Y7 t bs tx msg fence first X).
{ intros X RT.
pose proof(Yid s bs tx msg fence first other X More RT)as Both.
exact(Yd0 t bs tx msg fence first _ X(fun _ _ O=>or_intror O)
(proj1(Transfer _(fun _ _ O=>or_introl O)Both))). }
pose proof Cache as(h&Ptr&_&_&Low&Old).
pose proof(Yc0 s hp h H Ptr)as ->.
pose proof Place as(lo&hi&Min&Forest).
pose proof Forest as(tab&_&_&_&_&Eq&Room&_).
pose proof Old as(_& (_&Slot) &_&Fit&Ready).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
assert(P:Ycd t world bs).
{ exists lo,hi;split;[exact Min|].
apply(Yrg s t world bs lo hi(Yx item)Forest Eq Fit).
intros;apply W;unfold YOB;lia. }
assert(New:YaC t world item).
{ assert(Top:Yo t hp)by(unfold Yo;rewrite Keys by(cbn;tauto);exact H).
pose proof(Yap _ _(proj1 ws_pointer_after_init)(YA,s)(proj1 M)eq_refl _ _ Call)as Ws.
exists hp;refine(conj Top(conj Al(conj Max(conj Low
(Yis s t hp hp world item Old(N.le_refl _)Ws Dom Byte _))))).
intros b len a Reg C;unfold YB in C.
destruct Reg as[(-> & ->)|Seg].
- apply W;unfold YOB;lia.
- pose proof(Yda s hp item b len Ready Seg).
pose proof(proj1 Gap b len Seg);destruct Geo as(Bl&Lb&Ba&_).
apply W;unfold YOB;lia. }
split.
+exists world,item;exact(conj Gaps(conj P(conj New(conj Journal(Frame _ Group))))).
+exists world,item,owns,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Owned(conj End(conj Work(conj P(conj New(conj Gap(conj Apart(Frame _ Tables)))))))).
Qed.

End ClearArea.
End QcwP.

Module QcwQ.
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

Import Qoy QaA QgG QbA QgZ QbR Qar Qd7 Qah Qb46 QdC QdV QaJ Qa9 QayU QEe Qd5 QQ Qab Qcu QJ QvV QcJ QayZ QqP QRc Qbj QaI QN Qaq QG Qaz Qby Qfg Qad QbDb Qct.
Open Scope N_scope.
Local Example tload_keeps_bs:keeps_key(strlit "bs")Ydj YA=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate Yi guestAst.
Import QfJ QbR QdV Qar.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qcr QZ QaC QgO Qd5 QQ Qab Qbs Qgr Qac QJ QiX QaI QN Qaq Qad Qae.

Open Scope N_scope.

Import Qbj Qbb Qbd Qbt QcF Qdc QaW Qa5 QaR Qb9 QaQ Qfi.

Import QcZV QlD QcTh QayZ QcJ Qct Qes QbNi QcZo QcZm Qme QceY Qar QaA QrX.
Import HostMemory.
Import Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qas QOK QcM Ql7 Qn7 Q3X Qol QhF QNQ QZT QcL.
Import Parameters.


Import QciW QcCd Qb6 QiD Qb47.

Import QTS QbUq QcPT QdC QaJ QcvW Qir Qah Qao Qcu QbA QG.
Local Opaque evaluate Yi.

Import QcJX.
Theorem ordinary_key_window input ctxt s0 k s t bs pl rows n bo arr tx log buf cell dir floor msg fence first(owns:word 64->N->Prop)packet bytes:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start YA s ->
(forall hp,Yo s hp ->w2n hp<=scratchStart ->Ycj s ->Ycj t/\
(forall key,List.In key Yiy ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\
forall a,w2n bs<=w2n a ->(w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a) ->
w2n a+8<=w2n hp ->memory t a=memory s a) ->evaluate(YA,s)=(None,t) ->
(forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->
w2n(YE bs)+64<=w2n arr+128 ->YbM bs tx log bo arr floor ->
Ybs s bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes ->
Ycj s ->Ybs t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes.
Proof.
intros D start M0 Site Frame Call Sub End(_&_&_&TxEnd&Low)Reg Stack.
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof Reg as(G&Cat).
pose proof G as(hp&old&fresh&warm&L).
change(YF8 s bs tx msg fence first hp old fresh warm owns)in L.
pose proof L as(H&Al&Max&BL&TL&MF&Fst&Limit&Bs&TG&Block&Tx&Warm&Gr&ND&Bounds).
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;left;right;right;right;right;right;auto).
assert(Own:owns(YE bs)64)by(apply Sub;left;apply active_key_region).
assert(Lower:w2n bs+80<=w2n(YE bs))by(apply YlF;lia).
change(w2n hp<=scratchStart)in Max.
destruct(Frame hp H Max Stack)as(Post&Keys&W).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
assert(Stop:Yo t hp)by(unfold Yo;rewrite Keys by(cbn;tauto);exact H).
assert(RowWords:forall items,YcY s hp owns items ->
forall a,Yh9 bs tx msg items a ->memory t a=memory s a).
{ intros items Group a[C|[C|[C|(r&b&len&R&Seg&C)]]];unfold YB in C;try solve[apply W;lia].
destruct(proj1 Group r R)as(Ready&Apart).
pose proof(Yet3 s hp r bs b len Ready Seg(Apart _ _ b len Prefix Seg)).
pose proof(Apart _ _ b len Own Seg)as Far;unfold YU in Far.
destruct Ready as(Base&_&Str&Ready0).
pose proof(YcA s hp _ _ _ _ Ready0 Base Str b len Seg).
apply W;lia. }
split.
- destruct(Yzg s bs tx msg fence first hp owns G H)as(os&fs&ws&_&_&_&Group&Recover).
exact(Recover t hp Stop Al(conj(N.le_refl _)Max) (Keys(strlit "bs")ltac:(cbn;tauto)) (Keys(strlit "ts")ltac:(cbn;tauto))Dom Byte(RowWords _ Group)).
- refine(Yesx s t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes hp hp old fresh warm
M Cat L _ Stop(N.le_refl _) (Keys(strlit "bal_accounts")ltac:(cbn;tauto)) (Keys(Yag false)ltac:(cbn;tauto))Dom Byte _ _).
+intros a[C|[C|[C|(r&b&len&In&S&C)]]];apply(RowWords _ Gr);[now left|right;now left|right;right;now left|].
right;right;right;exists r,b,len;split;[apply in_or_app;now left|auto].
+intros ps rs zs Dir Floors b len Piece a C.
pose proof(Ync _ _ _ _ _ _ Dir b len Piece);destruct Dir as(_&_&_&_&_&Lists).
pose proof(YuU s hp dir ps rs zs floor Lists Floors b len Piece).
unfold YB in C;apply W;lia.
+intros ix Name Ready Start b len Seg a C.
pose proof(Yda s hp ix b len Ready Seg).
unfold YB in C;apply W;lia.
Qed.

Lemma ordinary_tload input ctxt s0 k(s t:S)bs pl rows n bo arr tx log buf cell dir floor msg fence first(other:word 64->N->Prop)packet stop:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start YA s ->
Ycj s ->eval s Yaq=Some(ValWord(n2w 92)) ->evaluate(YA,s)=(None,t) ->
(forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->other x len) ->
w2n(YE bs)+64<=w2n bo ->YbM bs tx log bo arr floor ->
let Live:=QcvW.live_child_cache bo arr pl rows n bs cell msg tx log buf dir floor fence first packet stop other start in
Live s ->Live t.
Proof.
intros D start M0 Site(ev&rec&Fr&Small&Space&Stack)Fetch Call Sub KeyBo Geo Live((More&Cat) &
(world&item&Gaps&Place&Cache&Journal&Group) &
(u&q&owns&bytes&Region&MsgGap&Owned&End&Work&Placed&L&Gap&Apart&Tables)).
destruct(live_cache_unique s world item u q Cache L)as(-> & ->).
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof More as(hp&os&fs&warm&H&Al&Max&BL&TL&MF&Fst&Limit&Bs&_).
change(w2n hp<=scratchStart)in Max.

pose proof Geo as(Bl&Lb&Ba&TxEnd&Floor).
assert(Lower:w2n bs+80<=w2n(YE bs))by(apply YlF;change(w2n bs<=scratchStart);lia).
destruct(YJZ input ctxt s0 k s D Site)as(bs0&kb&A&B&Key&Before).
rewrite Bs in B;injection B as<-.
assert(Sk:forall q u,reached YA s q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros q u R;destruct(Ylp input ctxt s0 k s q u D Site R)as(b' &B' &K').
rewrite(proj2(Yak _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 M)tload_keeps_bs R))in B'.
rewrite Bs in B';injection B' as<-;exact K'. }
destruct(Y6l input ctxt s0 k s t ev rec kb(YE bs)D Site Fetch Fr Small Space Stack Key Sk ltac:(lia)ltac:(lia)Call)as(St1&Keys&W).


pose proof Cache as(_&_&_&_&_&World&_).
pose proof(proj2(Yhxq input ctxt s0 k s world kb D Site World Key))as BeforeWorld.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
assert(Transfer:forall X,(forall b len,other b len ->X b len) ->Y7 s bs tx msg fence first X ->
Ybs t bs pl rows n bo arr tx log buf cell dir floor msg fence first X packet(w2n stop-w2n packet)).
{ intros X Covered R.

refine(ordinary_key_window input ctxt s0 k s t bs pl rows n bo arr tx log buf cell dir floor msg fence first X packet(w2n stop-w2n packet)
D M0 Site _ Call(fun b len B=>Covered _ _(Sub b len B))ltac:(lia)Geo(conj R Cat)
(ex_intro _ ev(ex_intro _ rec(conj Fr(conj Small(conj Space Stack)))))).
intros top Top Bound _;split;[exists ev,rec;exact(conj Fr(conj Small(conj Space St1)))|split;[exact Keys|]].
intros a X0 Y Z;apply W;[unfold YSv;lia|lia]. }
split;[exact(Transfer other(fun _ _ O=>O)More)|].
assert(Frame:forall X,Y7 s bs tx msg fence first X ->
Y7 t bs tx msg fence first X).
{ intros X RT.
pose proof(Yid s bs tx msg fence first other X More RT)as Both.
exact(Yd0 t bs tx msg fence first _ X(fun _ _ O=>or_intror O)
(proj1(Transfer _(fun _ _ O=>or_introl O)Both))). }
pose proof Cache as(h&Ptr&_&_&Low&Old).
pose proof(Yc0 s hp h H Ptr)as ->.
pose proof Place as(lo&hi&Min&Forest).
pose proof Forest as(tab&_&_&_&_&Eq&Room&_).
pose proof Old as(_& (_&Slot) &_&Fit&Ready).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
assert(P:Ycd t world bs).
{ exists lo,hi;split;[exact Min|].
apply(Yrg s t world bs lo hi(Yx item)Forest Eq Fit).
intros;apply W;unfold YSv;lia. }
assert(New:YaC t world item).
{ assert(Top:Yo t hp)by(unfold Yo;rewrite Keys by(cbn;tauto);exact H).
pose proof(Yap _ _(proj1 ws_pointer_after_init)(YA,s)(proj1 M)eq_refl _ _ Call)as Ws.
exists hp;refine(conj Top(conj Al(conj Max(conj Low
(Yis s t hp hp world item Old(N.le_refl _)Ws Dom Byte _))))).
intros b len a Reg C;unfold YB in C.
destruct Reg as[(-> & ->)|Seg].
- apply W;unfold YSv;lia.
- pose proof(Yda s hp item b len Ready Seg).
pose proof(proj1 Gap b len Seg).
apply W;unfold YSv;lia. }
split.
+exists world,item;exact(conj Gaps(conj P(conj New(conj Journal(Frame _ Group))))).
+exists world,item,owns,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Owned(conj End(conj Work(conj P(conj New(conj Gap(conj Apart(Frame _ Tables)))))))).
Qed.

End ClearArea.
End QcwQ.

Module QcwR.
Import Qcvv QdC Qar QaA QbG Qcvy Qcvz QwT Qao QU QN QaJ QaX QJ Qab Qf4.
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
Import Qb5P QbB Qcm Qa4 Qbe Qps Qb4 Qjo QaD Qcg Qaa Qaf Qac Qae Qap Qat QaE Qiv.
Import HostMemory.
Import Qcvm QcvW Qir QcvY Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcvn Qd1 Qb8j QwA Qh0 QhB QIe Qcvo QcI QkK.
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
Import QcfO Qcvt Qcx Qap QaF QbI.
Section Driver.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(QcvW.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Done s:=(process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.


Local Abbreviation move:=(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns).
Lemma ordinary_cached_catch(s t:S):
mapped s ->evaluate(Yw5,s)=(None,t) ->G s ->Ycj s ->G t.
Proof.
intros Ms Run Gs(ev&rec&Fr&Low&Gap&Ez&Cz&Bz&Sz).
destruct(YbC _ _ s t None Run Logic.I)as(vs&b&ls&sh&rv&u&Args&Look&Body&_& ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "err2")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals s)(strlit "err2"))as[ex|];[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "frame_exception")=Some([(strlit "err",One)],(Yh guestFn_frame_exception,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool eqn:B;[injection Look as<- <- <-|discriminate Look].
apply andb_true_iff in B as[_ Shape];apply bool_decide_spec in Shape;destruct(YayN _ _ Shape)as(err& ->).
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in*end.
assert(Me:mapped en)by exact Ms.
destruct(move s en eq_refl Gs)as(Re&Cold&Cache).
apply(move u(set_locals(locals s)u)eq_refl).
destruct(Ytt en u ev rec err rv Me Bz Ez Fr Cz Low Gap eq_refl Body)as(Keys&Words).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
pose proof(proj1 Re)as(hp&os&fs&warm&Ptr&Al&Max&_);change(w2n hp<=scratchStart)in Max.
assert(Frame:table_heap_frame en u hp hp).
{ constructor;[exact Ptr|unfold Yo;rewrite Keys by(cbn;tauto);exact Ptr|exact Al|exact(conj(N.le_refl _)Max)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|intros a Bound;apply Words;lia]. }
split.
+refine(YgG en u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp Me Re Owned Room Frame _ _);apply Keys;cbn;tauto.
+exact(packet_cache_open start en u hp hp bs pl rows n bo arr tx log buf msg fence first packet Frame
(Yap _ _(proj1 ws_pointer_after_init) (Ymy,en) (proj1 Me)eq_refl _ _ Body)Cold Cache).
Qed.

Definition ordinary_finish_body(ep:S):=
forall en r z,reached YfL ep finish_body en ->
child_run YHC(set_var(strlit "err2")(ValWord(n2w 0))ep)finish_body en ->Yl en=Yl ep ->
evaluate(finish_body,en)=(r,z) ->Yaf r ->lower<=clock z ->G en ->G z/\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycj z).

Definition ordinary_finish_sites(ep:S):=
forall en r z,reached YfL ep finish_body en ->
child_run YHC(set_var(strlit "err2")(ValWord(n2w 0))ep)finish_body en ->Yl en=Yl ep ->
evaluate(finish_body,en)=(r,z) ->Yaf r ->lower<=clock z ->G en ->
((exists kid rec parent prev,ordinary_parent_layout en kid rec parent prev/\
ordinary_row_writers start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns en) \/
(Ybh en/\
(exists kid rec parent,YF en kid/\FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) /\
memory en rec=panSem.Word parent/\YH kid/\YH parent) /\
ordinary_heavy_writers start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns en)) /\
(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycj z).

Lemma ordinary_body_from_sites(ep:S):
(forall b k,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b k ->owns b k) ->
YbM bs tx log bo arr floor ->
mapped ep ->ordinary_finish_sites ep ->ordinary_finish_body ep.
Proof.
intros Base Bounds M Sites en r z Hit Edge Eq Run Flow Cut Ge.
destruct(Sites en r z Hit Edge Eq Run Flow Cut Ge)as(Site&Raised).
split;[|exact Raised].
pose proof(path_mapped _ _ _ _ M Hit)as Men.
assert(Ready:Ybh en/\
(exists kid rec parent,YF en kid/\FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) /\
memory en rec=panSem.Word parent/\YH kid/\YH parent) /\
ordinary_heavy_writers start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns en).
{ destruct Site as[(kid&rec&parent&prev&Layout&Rows)|Direct];[|exact Direct].
pose proof Layout as((rd&cp&hp&ew&base&sp&cap&fp&_&_&Ac&Cur&Par&_&Fc&Fp&_&_&_&_&_&_&_&_&_&Ew&_) &_).
split;[exists ew;exact Ew|split].
- exists kid,rec,parent;auto.
- exact(ordinary_writers_from_rows start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
en kid rec parent prev Base Bounds Room Layout Rows). }
destruct Ready as(Empty&Frames&Calls).
exact(ordinary_finish_effects start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
Owned Room en z r Men Empty Frames
(ordinary_writers_from_heavy start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
Owned Room en Men Empty Frames Calls)Run Flow Cut Ge).
Qed.
Lemma ordinary_child_arm ep t:
mapped ep ->evaluate(YfL,ep)=(None,t) ->lower<=clock t ->
G ep ->ordinary_finish_body ep ->G t.
Proof.
intros M Arm Cut Gp Body.
destruct(YbMQ _ _ _ _ _ _ _ _(reached_root YfL ep)Arm)as(v&u& [= <-] &Invoke&Run& ->).
destruct(Yg9o _ _ _ _(proj1(path_mapped _ _ _ _ M Invoke))Invoke Run)as(en&Here&Edge&Entry&Out).
change(Yl en=Yl ep)in Entry.
assert(Ge:G en).
{ exact(move ep en Entry Gp). }
change(lower<=clock u)in Cut.
destruct Out as[(rv&z&Ret&Exit&Time)|(exn&z&Throw& (h&last&Caught&H&Err&Hand&End) &Time)].
- exact(move z(YcQ ep u(strlit "err2"))Exit(proj1(Body en _ z Here Edge Entry Ret Logic.I ltac:(lia)Ge))).
- apply(move last(YcQ ep u(strlit "err2"))End).
destruct(Body en _ z Here Edge Entry Throw eq_refl ltac:(lia)Ge)as(Gz&Stack).
exact(ordinary_cached_catch h last(path_mapped _ _ _ _ M Caught)Hand
(move z h H Gz) (registered_stack_frame z h H(Stack exn eq_refl))).
Qed.
End Driver.

End ClearArea.
End QcwR.

Module QcwS.
Import QlB QcjG.

Import Qcvz QcZq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbVo QlT QbVi QT QU Qdh Qc4 QaX Qbe Qb4 QcO QbB Qa4 QQ QaL Qcm Qab QaE QaD Qbp9 QJ Qac QN Qat.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qdg Qiv Qmq Qcgk QbvS Qdh QhB Qd1 QfA Q7h QG Qaa.
Import SourceSemantics Parameters.


Import QKd Qix Qcx Qb3 Qro Qcu Qcg QaF QwT Qai Qcgl.


Import Qcgm Qcgn QY QaU.

Import QcjH QcwR QcvW Qi2 Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Section Driver.
Variables(bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G start:=(QcvW.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Lemma ordinary_returning_sites input ctxt s0 k cut head(mid ep b last:state 64 HostMemory.HostMemory)rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygi start(cut+1) ->YD QG.entry_call start(cut+1) ->YC QG.entry_call start(cut+1) ->
YvN start cut ->mapped head ->reached QG.entry_call start driver head ->
evaluate(driver,head)=(Some(panSem.Return rv),last) ->cut<=clock last ->
reached driver head Ybv mid ->Ya mid(strlit "done")(n2w 1) ->
evaluate(Ybv,mid)=(None,b) ->YdD(G start)head mid cut ->
(forall u,live_history(G start)head u ->Yao Yar u=true ->cut+1<=clock u ->YbR start u) ->
evaluate(Qd1.epilogue_call,mid)=(None,ep) ->evaluate(YfL,ep)=(None,b) ->
reached Ybv mid YfL ep ->
(forall en r z,reached YfL ep Qcx.finish_body en ->
child_run YHC(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcx.finish_body en ->
Yl en=Yl ep ->evaluate(Qcx.finish_body,en)=(r,z) ->
Yaf r ->cut+1<=clock z ->G start en ->Ycj z ->
forall child rec parent prev,ordinary_parent_layout en child rec parent prev ->
ordinary_row_writers start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns en) ->
ordinary_finish_sites start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ep.
Proof.
intros D start Layout U P Clean M Root Driver Time Hit Done Run Origin Heads Epi Arm Path Rows en r z Visit Edge Frame Body Exit Low Live.
pose proof(Yisk head mid ep b last rv M Driver Hit Run Epi Arm)as Extra.
pose proof(YA5 _ _ _ _ Visit)as End;rewrite Arm,Body in End;cbn[snd]in End.
destruct(Yisj input ctxt s0 k cut head mid ep b en z r(G start)D Layout U P Clean M Root Hit Done Run
ltac:(lia)Origin Heads Epi Arm Edge Body Path Visit ltac:(lia))as(Stack&child&rec&parent&prev&Facts).
split;[left|intros;exact Stack].
exists child,rec,parent,prev;split;[exact Facts|exact(Rows en r z Visit Edge Frame Body Exit ltac:(lia)Live Stack child rec parent prev Facts)].
Qed.
End Driver.

End ClearArea.
End QcwS.

Module QcwT.
Import Qcj3 QlZ QkO QlD Qcz Qau QcO Qov QcPS Qcj6 QqW Qcvm QjT QciA Qxh Qe4 Qcw6 Qb3 Qru Qap Qcw8 Qe7 QgZ Qae QcwK QcwL QcwM Qef QcwN Qwy Qd0 Qan Qaa.
Import QcwO QcwP QcwQ QiF QfY Qi4 BBCopy Qlx Qaz.
Import Qcgn QcwS Qcvz QdD Qai Qdg Qbe Qa4 QaU QhB.
Import SourceSemantics.
Import Qcvv QdC Qar QaA QbG Qchq Qia QcwR Qao QU QN QaJ QaX QJ Qab Qf4.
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
Import Qb5P QbB Qcm Qa4 Qbe Qps Qb4 Qjo QaD Qcg Qaa Qaf Qac Qae Qap Qat QaE Qiv.
Import HostMemory.
Import Qcvm QcvW Qir QcvY Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcvn Qd1 Qb8j QwA Qh0 QhB QIe Qcvo QcI QkK QaA Qgd Qar QT QdC QbG QSD QGX Qxs QQ Qab QdW Qao QJ QfT QcZ9 QcYp QcYq Qp7 Qb8g QcJ QiI QN Qam QadN Qct.
Open Scope N_scope.

Import alignment.
Import Qcvq Qcvp Qcvr QcZB.
Section Driver.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(QcvW.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Done s:=(process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.


Definition ordinary_cache_inputs(s:S) :=
(forall u,live_history G s u ->Yao Yar u=true ->lower+1<=clock u ->YbR start u) /\
(forall a b,reached driver s Ybv a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybv,a)=(None,b) ->
lower<=clock b ->YdD G s a lower ->G a ->
(forall q args x ls rt v z,reached Qd1.epilogue_call a q x ->
YN q(strlit "state_restore")args ->
QJ.entry_call x(strlit "state_restore")args(Yh guestFn_state_restore)ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(Yh guestFn_state_restore,call)=(Some(panSem.Return v),z) ->
lower<=clock z ->Yl call=Yl a ->G call ->FLOOKUP(locals call)(strlit "snap")<>FLOOKUP(globals call)(strlit "journal_n") ->
((Yaw a/\YyI a dir(w2n tx) /\
exists frames,YfC bs pl rows n bo arr tx log buf msg fence first a frames) \/
(Yaw call/\YyI call dir(w2n tx) /\cache_journal_clear call bs arr tx log/\
exists address,YjT call bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n tx)))) /\
(forall ep,evaluate(Qd1.epilogue_call,a)=(None,ep) ->
eval ep YkW=Some(ValWord(n2w 0)) ->reached Ybv a YfL ep ->
evaluate(YfL,ep)=(None,b) ->G ep ->
(forall en r z,reached YfL ep Qcx.finish_body en ->
child_run YHC(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcx.finish_body en ->
Yl en=Yl ep ->evaluate(Qcx.finish_body,en)=(r,z) ->
Yaf r ->lower+1<=clock z ->G en ->Ycj z ->
forall child rec parent prev,ordinary_parent_layout en child rec parent prev ->
ordinary_rows_with start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
(fun _=>True)en))) /\
(forall a b(op:word 8),reached driver s YA a ->eval a Yaq=Some(ValWord(w2w op)) ->
~YeJ a op ->Ycj a ->evaluate(YA,a)=(None,b) ->lower<=clock b ->
YdD G s a lower ->G a ->
YwL G s a b lower ->
forall pre,QbB.driver_prefix s pre ->live_history G s pre ->Yao Yar pre=true ->
lower+1+1<=clock pre ->Yl a=Yl pre ->
(List.In(w2n op)Yfw ->
ordinary_storage_entry start s pre bs pl rows n bo arr tx log buf dir msg fence first owns G) /\
((w2n op=60 \/List.In(w2n op)YmX \/List.In(w2n op)YgCi) ->Y7O pre)).

Lemma ordinary_cache_from_inputs(s:S)input ctxt s0 k last rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->
Ygm start driver s ->(forall p x,reached driver s p x ->Ybt x log) ->
mapped start ->Yb1 start lower ->reached QG.entry_call start driver s ->
evaluate(driver,s)=(Some(panSem.Return rv),last) ->lower<=clock last ->
mapped s ->(forall b k,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b k ->owns b k) ->
w2n(YE bs)+64<=w2n log ->w2n(YE bs)+64<=w2n bo ->YbM bs tx log bo arr floor ->ordinary_cache_inputs s ->
ordinary_cache_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s.
Proof.
intros Decl Eq U P Nib Sponge Pl Out Names M0 Seeds Root Driver TimeLast M Base KeyLog KeyBo Bounds(Heads&Branches&Other).
destruct(Seeds lower(N.le_refl _))as(_&_&_&_& (_&_&DestructReady&_&_&StoreReady&_) &Launch&Layout&Clean).
assert(U1:YD QG.entry_call start(lower+1)).
{ intros p st f args body ls sh Full Hit Here Enter Tick;exact(U p st f args body ls sh Full Hit Here Enter ltac:(lia)). }
assert(P1:YC QG.entry_call start(lower+1)).
{ intros tag st scratch frame Hit Tick;exact(P tag st scratch frame Hit ltac:(lia)). }
apply(ordinary_cache_split start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room s M).
split.
2:{ intros a b op At Fetch No Body Cut Edge Origin Ga.
pose proof Origin as(pre&Past&On&Time&Same&Hist).
pose proof(Yipd start pre a(Heads pre Hist On Time)(eq_sym Same))as Stack.
assert(NP:~YeJ a op)by(intro Test;exact(No(conj Test Stack))).
subst start.
pose proof(Yn _ _ _ _ _ _ Root At)as Site.
destruct(classic(Ykf op))as[Ar|NotAr].
{ exact(ordinary_arithmetic_dispatch input ctxt s0 k a b op bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet stop
Decl M0 Site Stack Ar Fetch Body(fun x len X=>Base x len(or_introl X))Bounds Ga). }
destruct(N.eq_dec(w2n op)64)as[Hash|Hash].
{ change(eval a Yaq=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Hash in Fetch.
exact(ordinary_blockhash _ a b bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet stop
M0 Site Stack Fetch Body(fun x len X=>Base x len(or_introl X))Bounds Ga). }
destruct(N.eq_dec(w2n op)92)as[Temp|Temp].
{ change(eval a Yaq=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Temp in Fetch.
exact(ordinary_tload input ctxt s0 k a b bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet stop
Decl M0 Site Stack Fetch Body(fun x len X=>Base x len(or_introl X))KeyBo Bounds Ga). }
pose proof(YgCu a op NotAr Hash Temp NP)as Cases.
pose proof(Yirw _ s a b lower Edge)as High.
pose proof Edge as(q&pc&Prefix&History&OnQ&Iter&Again&Extra&SameQ&Pc&NC).
assert(EqQ:Yl a=Yl q)by(rewrite SameQ;reflexivity).
assert(HQ:lower+1+1<=clock q).
{ pose proof(evaluate_clock _ _ _ _ Iter)as Bound;change(clock b<=clock q-1)in Bound;lia. }
assert(TimeQ:lower+1<=clock q)by lia.
destruct(Other a b op At Fetch NP Stack Body Cut Origin Ga Edge q Prefix History OnQ HQ EqQ)as(Entry&Meter).
pose proof(fun H=>YGa _ a q(proj1 M0)Site EqQ(Meter H))as Metered.
destruct(classic(List.In(w2n op)Yfw))as[Writer|Reader].
{ pose proof(Entry Writer)as PreData.
pose proof(live_child_frame _ bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns a q(eq_sym EqQ)Ga)as Pre.
pose proof PreData as(Active&Storage&Query&sel&Cover&Clear&Incl).
pose proof(YOc q _ _ _ _ _ Incl Cover)as Covered.
pose proof(YisS _ s q bs pl rows n bo arr tx log buf dir msg fence first owns _
Prefix Pre Active Query(proj1(proj1 Pre))Covered)as(Self&Balance).
assert(AtLog:ordinary_log_entry(set_clock k s0)q bs tx msg fence first dir).
{ pose proof Active as(_& (Full&Pack&Owner&_) &_).
pose proof(Ymq _ q Yca lower M0(Qau.Yae guestAst _ s0 Decl)U P eq_refl
(Yn _ _ _ _ _ _ Root(Yck s q Prefix))ltac:(lia))as Arena.
refine(conj(proj1 Self)(conj Full(conj Pack(conj Owner(conj Arena(conj(Y4S _ _ _ _ _ Covered)_)))))).
intros ev rec tail Chain.
exact(proj1(proj2(proj2(Storage ev rec tail Chain)))
(proj2(proj1(Yia _ q bs tx msg fence first Full Pack Owner))ev rec tail Chain)). }
destruct(N.eq_dec(w2n op)71)as[IsSelf|OtherByte].
{ destruct(Self)as(Links&Target).
change(eval a Yaq=Some(ValWord(n2w(w2n op))))in Fetch;rewrite IsSelf in Fetch.
destruct Out as(out&Init&Head).
exact(ordinary_self_dispatch input ctxt s0 k lower q a b bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
Decl U P(ex_intro _ out(conj Init(Yn _ _ _ _ _ _ Head At))) (path_mapped _ _ _ _ M At)
Nib Sponge Pl Bounds KeyBo Base Room(Heads q History OnQ TimeQ)EqQ Links Target Fetch Body Cut Ga). }
destruct(classic(w2n op=60 \/(w2n op=49 \/w2n op=63 \/w2n op=59)))as[IsBalance|NotBalance].
{ destruct Out as(out&Init&Head).
exact(ordinary_balance_dispatch input ctxt s0 k lower q a b(w2n op)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
Decl U P(ex_intro _ out(conj Init(Yn _ _ _ _ _ _ Head At))) (path_mapped _ _ _ _ M At)
Nib Sponge Pl Bounds KeyBo Base Room EqQ Balance(Heads q History OnQ TimeQ) (fun Eq=>proj1(Metered(or_introl Eq)))IsBalance Fetch Body Cut Ga). }
destruct(N.eq_dec(w2n op)93)as[TempStore|NotTempStore].
{ change(eval a Yaq=Some(ValWord(n2w(w2n op))))in Fetch;rewrite TempStore in Fetch.
exact(ordinary_tstore_dispatch input ctxt s0 k lower q a b bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
Decl M0 Site Bounds KeyLog(Names _ _ At)Base Room EqQ(proj1 Self)
(Heads q History OnQ TimeQ)Fetch Body Cut Ga). }
destruct(classic(List.In(w2n op)YmX))as[IsLog|NotLog].
{ pose proof(proj1(Metered(or_intror(or_introl IsLog))))as Ready.
assert(BK:w2n bs+80<=w2n(YE bs)).
{ pose proof(proj1(proj1 Ga))as(hp&_&_&_&_&_&Max&BT&TF&FM&MF&FH&_).
apply YlF;lia. }
exact(ordinary_log_dispatch _ q a b bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns op lower
M0 Site IsLog EqQ(Heads q History OnQ TimeQ)AtLog Ready Stack Owned Room BK Fetch Body Cut Ga). }
assert(IsStorage:(w2n op=84 \/w2n op=85 \/w2n op=255) \/List.In(w2n op)YnS).
{ destruct(classic(w2n op=84 \/w2n op=85 \/w2n op=255))as[Is|Outside];[now left|right].
refine(YiLS _ Writer _ NotLog _);[|tauto].
unfold YiLO;cbn[List.In];intuition congruence. }
pose proof(Yii3 _ s a b _ lower op 85(YwT(lower+1))Root Heads StoreReady
Edge At Fetch NP Writer Body)as Writes.
pose proof(Yii3 _ s a b _ lower op 255 Yvt Root Heads DestructReady
Edge At Fetch NP Writer Body)as Fields.
destruct Out as(out&Init&Head).
refine(ordinary_storage_dispatch input ctxt s0 k(lower+1)s q a b bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns op
Decl M0 Site U1 P1(ex_intro _ out(conj Init(Yn _ _ _ _ _ _ Head At)))Nib Sponge Pl Bounds KeyLog Base Room
Prefix OnQ HQ EqQ Stack IsStorage _ Writes Fields Fetch Body High PreData Ga).
intros Byte Tables Linked.
refine(YisU input ctxt s0 k lower s q a b bs pl rows n bo arr tx log buf msg fence first owns _ op
Decl Root U1 P1 Query Launch(fun p len R=>Base p len(or_introl R))Prefix OnQ _ Pre Active Storage
Site Fetch Body NP Writer Byte(proj1(proj1 Pre))Tables Linked).
exists pc;refine(conj Iter(conj Again(conj _(conj SameQ(conj Pc NC)))));lia. }
assert(Kind:Ymr a(w2n op)).
{ unfold Ymr.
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
exact(ordinary_memory_dispatch input ctxt s0 k s pre a b lower(w2n op)bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet stop
Decl M0 U P Root At Past Time Same(Heads pre Hist On Time)Stack Kind Fetch Body(fun x len X=>Base x len(or_introl X))Bounds Ga). }
intros a b At D E Cut Origin Ga.
destruct(Branches a b At D E Cut Origin Ga)as(Replay&Child).
split.
2:{ intros ep Epi Kind Path Arm Ge.
pose proof(Child ep Epi Kind Path Arm Ge)as Rows.
assert(Sites:ordinary_finish_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ep).
{ subst start.
refine(ordinary_returning_sites bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k lower
s a ep b last rv Decl Layout U1 P1 Clean M Root Driver TimeLast At D E Origin Heads Epi Arm Path _).
intros en r z Visit Edge Frame Body Flow End Live Stack kid rec parent prev Facts.
pose proof(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Path Visit))as Here.
refine(ordinary_rows_resolve(set_clock k s0)lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns _ en
(path_mapped _ _ _ _ M Here) (Rows en r z Visit Edge Frame Body Flow End Live Stack kid rec parent prev Facts)_).
intros call Reach _.
pose proof(Yn _ _ _ _ _ _ Here Reach)as Site.
destruct Out as(out&Init&Head).
pose proof Bounds as(BL&LB&BA&AT&AF).
exact(ordinary_code_from_inputs input ctxt s0 k lower call bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
Decl U P Nib Sponge Pl ltac:(lia)ltac:(lia)Base ltac:(lia)Bounds(Names _ _ Site)
(ex_intro _ out(conj Init(Yn _ _ _ _ _ _ Head Site)))
(Yn _ _ _ _ _ _ Root Site)Room). }
exact(ordinary_child_arm start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
Owned Room ep b(path_mapped _ _ _ _(path_mapped _ _ _ _ M At)Path)Arm Cut Ge
(ordinary_body_from_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
Owned Room ep
Base Bounds
(path_mapped _ _ _ _(path_mapped _ _ _ _ M At)Path)Sites)). }
intros q args x body ls rt v z Hit Here Enter call Ev Time Same Gc.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M At) (Yn _ _ _ _ _ _(YhqX a D)Hit))as Ms.
assert(Fn:FLOOKUP Yi(strlit "state_restore")=Some([(strlit "snap",One)],(Yh guestFn_state_restore,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&Args&Lookup&Tick).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Lookup)as ->.
refine(ordinary_replay_call start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
Room call z v Ms Base Bounds Ev Gc _).
intro Ne.
destruct(Replay q args x ls rt v z Hit Here Enter Ev Time Same Gc Ne)as[(L&Lim&frames&Head)|Direct];[|exact Direct].
exact(YirQ a call bs pl rows n bo arr tx log buf msg fence first frames dir Same L Lim Head).
Qed.
End Driver.

End ClearArea.
End QcwT.

Module QcwU.
Import QcZm QciF Qcvs QvL QcZE QOu QcZF Qa2 Qcw3 QcZ6 QcZr Qkt QcK6 Qb8 Qgd QwT QcwT QbY Qcj3 QlZ QkO QlD Qcz Qau QcO Qov QcPS Qcj6 QqW Qcvm QjT QciA Qxh Qe4 Qcw6 Qb3 Qru Qap Qcw8 Qe7 QgZ Qae QcwK QcwL QcwM Qef QcwN Qwy Qd0 Qan Qaa.
Import QcwO QcwP QcwQ QiF QfY Qi4 BBCopy Qlx Qaz.
Import Qcgn QcwS Qcvz QdD Qai Qdg Qbe Qa4 QaU QhB.
Import SourceSemantics.
Import Qcvv QdC Qar QaA QbG Qchq Qia QcwR Qao QU QN QaJ QaX QJ Qab Qf4.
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
Import Qb5P QbB Qcm Qa4 Qbe Qps Qb4 Qjo QaD Qcg Qaa Qaf Qac Qae Qap Qat QaE Qiv.
Import HostMemory.
Import Qcvm QcvW Qir QcvY Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcvn Qd1 Qb8j QwA Qh0 QhB QIe Qcvo QcI QkK QaA Qgd Qar QT QdC QbG QSD QGX Qxs QQ Qab QdW Qao QJ QfT QcZ9 QcYp QcYq Qp7 Qb8g QcJ QiI QN Qam QadN Qct.
Open Scope N_scope.

Import alignment.
Import Qcvq Qcvp Qcvr QcZB Q6Q QcZS Qqp Qaz QcjL QcZI QcjM Qcij QcM.
Section Driver.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(QcvW.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).

 
Definition ordinary_head_inputs(s:S) :=
(forall u,live_history G s u ->Yao Yar u=true ->lower+1<=clock u ->
ordinary_storage_entry start s u bs pl rows n bo arr tx log buf dir msg fence first owns G) /\
Ykb s(lower+1)G.

Lemma ordinary_head_adapter s:mapped s ->YbM bs tx log bo arr floor ->
owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->
(forall en,reached driver s Qcx.finish_body en ->YjI bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower Yqx) ->
(forall en,reached driver s Qcx.finish_body en ->YjI bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower
(history_setter_heap bs arr tx msg fence first)) ->
(forall en,reached driver s Qcx.finish_body en ->YjI bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower
(YisL start bs)) ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
w2n(YE bs)+59<=w2n tx ->
ordinary_head_inputs s ->
ordinary_cache_inputs start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s.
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
assert(Chain:YaK pre ev rec tail)by exact(conj EvHead(conj Cur Spill)).
split.
2:{ intros ep Epi Kind Path Arm Ge en r z Here Edge Entry Run Flow End Gn Stack child slot parent prev Layout.
pose proof(path_mapped _ _ _ _ M At)as Ma.
pose proof(Yh2 bs pl rows n bo arr tx log buf msg fence first pre a _ Eq(Storage ev rec tail Chain))as Data.
pose proof(Yce pre a Eq Caller)as Ca.
destruct(Y9A a ep bs pl rows n bo arr tx log buf msg fence first _ floor
Ma Bounds Ca Data Epi)as(Links&Protected&_).
pose proof(Yce ep en Entry Links)as Cen.
pose proof(Yi08 start pre a ep en bs tx msg fence first(proj1 Ma)Eq(proj1(proj1 Active))
(Yi0A bs tx msg fence first pre(proj2(proj1 Active)))Epi Kind Entry Protected)as Frames.
assert(Child:Ybg en child msg).
{ destruct(Journal Prefix Pre a Eq)as(_&_&_&_&Warm&_&_).
destruct Warm as(kid&idx&aa&ak&Fc&_&_& (Ev&_) &_&_&L).
pose proof(proj1 Layout)as(_&_&_&_&_&_&_&_&_&_&Act&_).
unfold YF in Ev.
change(FLOOKUP(globals(Yl en))(strlit "ev")=Some(ValWord child))in Act;rewrite Entry in Act.
change(FLOOKUP(globals ep)(strlit "ev")=Some(ValWord child))in Act.
rewrite(proj1(proj2 Protected))in Act by(cbn;tauto);rewrite Ev in Act;injection Act as<-.
exact(Ynu ep en kid msg(f_equal memory Entry)
(YieK a ep bs pl rows n bo arr tx log buf msg fence first _ floor kid Ma Bounds Ca Data Epi Fc L)). }
pose proof(YAg pre a dir(w2n tx)Eq(Y4S _ _ _ _ _ Cover))as Limit.
pose proof(Yicq bs pl rows n bo arr tx log buf dir msg fence first a ep _ floor ws packet(w2n stop-w2n packet)
Ma Ca Bounds Data(proj2(proj1 Ga))Limit Epi)as Seed.
pose proof(YQ _ _ _ _ Epi Ma)as Mep.
pose proof(Yicp bs pl rows n bo arr tx log buf dir msg fence first ep en Mep Entry Seed)as SeedEn.
assert(Sizes:forall b len,owns b len ->88<=w2n b/\24<=len).
{ destruct(proj1(proj1 Ga))as(hp&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fit).
intros b0 len O;destruct(Fit b0 len O)as(Low&Size&_);auto. }
assert(Reads:Ye3 dir(w2n arr+128) (w2n tx)owns en).
{ apply(Ynv _ _ _ _ ep en Entry).
refine(YieB dir tx(w2n arr+128)owns a ep bs pl rows n bo arr log buf msg fence first _ floor Ma
Ca Bounds Data Epi Sizes(Ynv _ _ _ _ pre a Eq(YOc pre _ _ _ _ _ Incl Cover))). }
pose proof(Yoy pre a en(Ymx pre a Eq) (Yoy a ep en Protected(Ymx ep en Entry)))as Through.
assert(Order:Y04 en child).
{ pose proof(proj1 Layout)as(_&_&_&_&_&_&_&_&_&_&Act&_).
unfold YF in EvHead,Act.
rewrite(proj1(proj2 Through))in Act by(cbn;tauto).
rewrite EvHead in Act;injection Act as<-.
destruct(proj1 X)as(_&_&_&base&h&cap&fp&top&_&_&_&_&_&_&_&S0&F0&_&Ord&Above).
exists fp,top;split;[rewrite(proj1(proj2 Through))by(cbn;tauto);exact F0|].
split;[rewrite(proj1(proj2 Through))by(cbn;tauto);exact S0|exact(conj Ord Above)]. }
pose proof(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Path Here))as FinishAt.
assert(Mpre:mapped pre)by(change(mapped(Yl pre));rewrite<-Eq;exact Ma).
pose proof(Yisl bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
start pre a ep en z r lower Mpre(path_mapped _ _ _ _ M FinishAt)
(proj1(proj1 Active)) (proj1(proj2 Active))Storage Caller Bounds Eq Epi Kind Entry Through Frames
(conj(proj1 Gn)Cen)Owned Room Base Run Flow ltac:(lia) (Heap en FinishAt) (Publish en FinishAt))as Packed.
pose proof(epilogue_cache_clear start a ep bs pl rows n bo arr tx log buf dir msg fence first floor packet _
Ma Ca Bounds Data Limit(proj1(proj2 Ga))(proj2(proj2 Ga))Epi)as(Gap&Carry).
assert(Live:forall w q,YaC pre w q ->YaC en w q).
{ intros w q Initial;change(YaC(Yl en)w q);rewrite Entry.
apply Carry;change(YaC(Yl a)w q);rewrite Eq;exact Initial. }
pose proof(Yism start pre ep en bs pl rows n bo arr tx log buf msg fence first child slot parent prev
(proj1(proj1 Active))Kind Entry Through(proj1(proj2 Active))Storage(proj1 Layout)Live)as EntryGap.
refine(child_rows_at_entry start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
en child slot parent prev r z Run End Reads Bounds SeedEn Sizes(proj1 Layout)Frames Order Owned Room(proj1 Gn)
(Publish en(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Path Here)))Base InputGap Cen Child Packed EntryGap
(proj2(proj2 Gn)) (Heap en FinishAt) (LowKeep en FinishAt)_).
intros site x args ls Lex Call.
pose proof(proj1 Layout)as(_&_&_&_&_&_&_&_&_&_&Act&_&_&_&Fr&_).
assert(Ae:YF ep child)by(change(YF(Yl ep)child);rewrite<-Entry;exact Act).
exact(Yirx ep(set_locals ls(dec_clock x))bs pl rows n bo arr tx log buf dir msg fence first floor
Mep Bounds Links(proj1(proj2 Ge))Gap Seed
(YfgA ep x _ eq_refl(@Yid2 HostMemory.HostMemory ep child site x args Mep Ae Fr
(Yn _ _ _ _ _ _ Here(Yac _ _ _ _ Lex))Call))). }
intros q args x ls rt v z Hit Here Enter call Ev Time Same Gc Ne.
right;exact(YirQ pre call bs pl rows n bo arr tx log buf msg fence first _ dir
(eq_trans Same Eq)Caller(Y4S _ _ _ _ _ Cover) (Storage ev rec tail Chain)).
Qed.
End Driver.

End ClearArea.
End QcwU.

Module QcwV.
Import lemmas.
Import Qcvc QSt QHL QMP Qth QkU QaC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qqv QY QT Qah QbZ Qks QU QnP QyC QcR QbG Qce QZ Qap Qbh QiC QaF QfH QaU QQ QaL Qdk Qe3 Qv7 Q91 QzG Qab Qbn Qjs QBD Qeh Qao QJ QaV Qbw Qag QnK QeH Qh4 Qfc Qaa QaR QN QG QdQ Qad Qbi QEp.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import QcCB QcvX Qchz Qcvb Qn7 Q3X QcvW Qae.
Import HostMemory.
Import Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Depth.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).


Hypothesis Bound:w2n log+YJ<=w2n tx.
Definition depth_journal(s:S):=
depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s/\
Yeg tx log s/\Yo3 s tx fence.

Lemma depth_journal_frame(s t:S):
YH ev ->owns fence(w2n first-w2n fence) ->
mapped s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,a<>(msg+n2w 48)%w ->w2n a<w2n ev+192 ->memory t a=memory s a) ->
depth_journal s ->depth_journal t.

Proof.
intros Rec Region Ms Gl Dom Byte Keep(D0&Old).
split;[exact(depth_data_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s t Rec Region Ms Gl Dom Byte Keep D0)|].
pose proof(proj1(proj1(proj1 D0)))as Gr.
pose proof Gr as(hp&old&fresh&warm&Ptr&Al&Max&_&_&Fm&Msg&End&_).
assert(Top:Yo t hp)by(unfold Yo;now rewrite Gl).
assert(Low:w2n hp<=w2n ev)by(change(w2n hp<=scratchStart)in Max;destruct Rec;lia).
refine(fee_links_outside_message s t bs tx log msg fence first hp hp owns Gr Region Ptr Top
(N.le_refl _)ltac:(now rewrite Gl)ltac:(now rewrite Gl)Dom Byte _ Bound ltac:(now rewrite Gl) (proj1 Old)(proj2 Old)).
intros a Fit Away;apply Keep;[intros ->;rewrite Yq in*by(pose proof(w2n_lt hp);lia);lia|lia].
Qed.

Theorem depth_journal_calls(en z:S)r:
mapped en ->YF en ev ->YH ev ->YdS ev ->
depth_journal en ->owns fence(w2n first-w2n fence) ->
evaluate(YaY,en)=(r,z) ->Yaf r ->lower<=clock z ->
(forall site f args x body ls rt o y,YC6 f=true ->YN site f args ->
reached YaY en site x ->QJ.entry_call x f args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->Yaf o ->
lower<=clock y ->depth_journal call ->depth_journal y) ->
depth_journal z.
Proof.
intros M A R C Seed Own Exec Flow Time Calls.
assert(Plan:YdW YaY en depth_journal YaY).
{ refine(Yhil en ev msg depth_journal M A R C(proj1(proj2(proj2(proj2(proj1 Seed)))))
(fun s t=>depth_journal_frame s t R Own)_).
intros site f args K Here x body ls rt o y At Dx Enter E Out.
pose proof(YbK YaY en site x f args body ls rt At Here Enter)as Inside.
pose proof(YaO _ _ _ _ Inside)as Cut;rewrite Exec,E in Cut;cbn[snd]in Cut.
refine(Calls site f args x body ls rt o y K Here At Enter E Out ltac:(lia)_).
exact(depth_journal_frame x(set_locals ls(dec_clock x))R Own(path_mapped _ _ _ _ M At)
eq_refl eq_refl eq_refl(fun _ _ _=>eq_refl)Dx). }
apply(Plan en r z(reached_root _ _)Seed Exec);destruct r;exact Flow||contradiction.
Qed.
End Depth.

End ClearArea.
End QcwV.

Module QcwW.
Import QaC Qcvg QcwV QSt Qth QkU QLw QbJv Qb3D QbA4 QbG QiD Qbc.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QXx Qbh QZ QaF Qac Qaa Qae QPY QaU Q8M Qqv QgI Qbg Qag QcD Qdk QnP QdP Qbw QQv Qbq QbZ Qap Qd9 QaG QaK Qak QY QU Qce Qah QJ Qao Qaf Qab QQ Qbu QG QN QT QbX Qdd Qc0 Qam.

Open Scope N_scope.
Local Opaque evaluate.

Import Q91 QnK QeH QfH QaR Qh4 QfP Qaq Qf8 QAN QUx Qb3B QcR QdW Qb0F Qjd QbR Qg7 Qa3 Qad QbA Qbb QI3 QI9 QtT Qb3C Qbg QbQQ QT Qb8V QCk Qrq Qbu QaF Qbq QQ QNR Qab QJ Qag QdP QN QiZ Qam.

Import extra.
Local Opaque evaluate Yi.
Import Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Lemma fee_globals {F} f:@YoY f=true ->@global_call F f.
Proof.
intros Fee vs b ls rt Lookup x y r C E.
assert(Env:@QiZ.global_env F(arithmetic_reader 12)).
{ intros g H args q loc ret L u v o Code Run;exact(f_equal snd(YbQ 12 g H args q loc ret L u v o Code Run)). }
assert(Check:globals_check(arithmetic_reader 12)b=true).
{ unfold YoY in Fee;apply orb_true_iff in Fee as[A|A];apply bool_decide_spec in A;subst f.
- assert(Fn:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
rewrite<-C in Lookup.
pose proof(Yai x _ _ _ _ _ _ _ _ C Fn Lookup)as ->;vm_compute;reflexivity.
- assert(Fn:FLOOKUP Yi(strlit "charge_state_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_state_gas,One)))by(vm_compute;reflexivity).
rewrite<-C in Lookup.
pose proof(Yai x _ _ _ _ _ _ _ _ C Fn Lookup)as ->;vm_compute;reflexivity. }
exact(globals_check_sound _ Env b Check x y r C E).
Qed.


Import Qcvc Qchz QcvX QGY Qn7 Q3X QaV.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Dispatch.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).


Hypothesis LogBefore:w2n log+YJ<=w2n tx.
Local Abbreviation Live R:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R ev addresses).
Local Abbreviation P:=(Live owns).

Theorem phased_dispatch_journal(en z:S)r:
mapped en ->YF en ev ->YH ev ->YdS ev ->
P en ->owns fence(w2n first-w2n fence) ->
evaluate(YaI,en)=(r,z) ->Yaf r ->lower<=clock z ->
(forall gate,reached YaI en Yy3 gate ->P gate ->Yfpp gate ev msg) ->
(forall R site f args x body ls rt o y,dispatch_phase msg owns ev en R site f x ->YxH f=true ->f<>strlit "memcpy" ->YN site f args ->
reached YaI en site x ->QJ.entry_call x f args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->Yaf o ->
lower<=clock y ->YF call ev ->Live R call ->Live R y) ->P z.
Proof.
intros M Active Rec Cells Initial Region Exec Flow Time Header Calls.
pose proof(proj1(proj2(proj2(proj2(proj1 Initial)))))as Link.
assert(SameAll:forall R:word 64->N->Prop,R fence(w2n first-w2n fence) ->forall s t,mapped s ->Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->Live R s ->Live R t).
{ intros R Reg s t Ms E Dom Byte;refine(depth_journal_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R ev addresses LogBefore s t
Rec Reg Ms(f_equal snd E)Dom Byte _);intros;now rewrite(f_equal fst E:memory t=memory s). }
assert(MoveAll:forall R:word 64->N->Prop,R fence(w2n first-w2n fence) ->forall s t,mapped s ->Live R s ->forall hp top off,off<=168 ->off<>152 ->off<>160 ->off<>16 ->off<>32 ->
Yo s hp ->Yo t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yz ->
FLOOKUP(globals t)journal_key=FLOOKUP(globals s)journal_key ->
(forall k,List.In k(strlit "ws"::dispatch_names) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->a<>(msg+n2w off)%w ->memory t a=memory s a) ->
Yj t ev 112=Yj s ev 112 ->Live R t).
{ intros R Reg s t Ms(((Gr&Ix) & (Cold&Cache) &Fields) &Fee&St)hp top i Hi AA AK A B Ptr Top Al Span Count Keys Dom Byte Keep L.
split.
2:{ refine(fee_links_outside_message s t bs tx log msg fence first hp top R(proj1 Gr)Reg Ptr Top(proj1 Span)
_ _ Dom Byte _ LogBefore Count Fee St);try(apply Keys;cbn;tauto).
pose proof(proj1 Gr)as(h&_&_&_&Ptr0&_&_&_&_&Lo&Fit&End&_).
intros a Size Away;apply Keep;[exact Size|intros ->].
rewrite Yq in Away by(pose proof(w2n_lt h);lia);lia. }
split.
- exact(Yeoy s t bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first R hp top i
Hi AA AK Ms Gr Ix Reg Ptr Top Al Span(fun k I=>Keys k(or_intror I))Dom Byte Keep).
- split.
+refine(packet_cache_message_write start s t hp top bs pl rows n bo arr tx log buf msg fence first packet i
Ptr Top Al Span Hi AA AK(Keys _(or_introl eq_refl))_ Dom Byte Keep Cold Cache).
intros k[-> | ->];apply Keys;cbn;tauto.
+refine(Yu1 s t bs tx msg fence first addresses hp top i ev R(proj1 Gr)Reg
Ptr Top(proj1 Span)Hi A B Dom Byte _ Keep L Fields);apply Keys;cbn;tauto. }
pose proof(SameAll owns Region)as Same.
pose proof(MoveAll owns Region)as Move.
assert(Check:forall(R:word 64->N->Prop)initial root extra mark,
R fence(w2n first-w2n fence) ->
reached YaI en root initial ->
(forall site f x,reached root initial site x ->mark site f=true ->dispatch_phase msg owns ev en R site f x) ->
(forall q,extra q=true ->YdW root initial(Live R)q) ->
site_invariant_check(fun q=>extra q||Yepv q)(fun q f=>outside_copy f&&mark q f)root=true ->
YdW root initial(Live R)root).
{ clear Same Move. intros R initial root extra mark Reg Origin Phase Extra Checked.
pose proof(SameAll R Reg)as Same.
pose proof(MoveAll R Reg)as Move.
refine(Yepc root initial(Live R)_ _ root(path_mapped _ _ _ _ M Origin)Same _ _ Checked).
- intros q Test;apply orb_true_iff in Test as[Ex|Test];[exact(Extra q Ex)|].
intros s o t Visit0 Prior Run Good.
pose proof(Yn _ _ _ _ _ _ Origin Visit0)as At.
pose proof(path_mapped _ _ _ _ M At)as Ms;destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply orb_true_iff in Test as[Pure|Store].
+exact(Same s t Ms(Ydk no_reads Yg5 q Pure s t o(proj1 Ms)Run)Dom Byte Prior).
+pose proof(proj1(proj1(proj1(proj1 Prior))))as(hp&os&fs&warm&Ptr&Al&Max&_).
assert(SiteEv:YF s ev)by(unfold YF;rewrite(proj2(Yak _ _(proj1 active_writer_table)_ _ _ _(proj1 M)dispatch_keeps_ev At));exact Active).
apply orb_true_iff in Store as[Msg|Frame].
*destruct q;try discriminate Msg;pose proof(YJ5 _ _ _ _ _ Run Good)as ->.
destruct(YbRA _ _ Msg)as(i&Inside& ->).
assert(Slot:memaddrs en(ev+n2w 112)%w)by(rewrite(proj2 M);apply(proj2 Cells);[lia|reflexivity]).
pose proof(YbR9 en s ev msg _(proj1 M)Active Slot Link At Msg)as Named.
destruct(Qb3B.Y0g _ _ _ _ Run)as[v V].
destruct(YKg YVT Yn3 dispatch_writer_exclusion YaI FEMPTY dispatch_message_shapes
en s _ _(proj1 M)ltac:(intros k sh Bad;discriminate Bad)At Msg v V)as[w ->].
pose proof(proj2(Ybj _ _ _ _ Run))as Gl.
refine(Move s t Ms Prior hp hp i _ _ _ _ _ Ptr _ Al(conj(N.le_refl _)Max) (f_equal(fun g=>FLOOKUP g journal_key)Gl) (fun k _=>f_equal(fun g=>FLOOKUP g k)Gl)Dom Byte _ _).
all:try(destruct Inside as[<-|[<-|[<-|[<-|[]]]]];lia).
-- unfold Yo;now rewrite Gl.
-- intros a _;exact(proj2(proj2(YbH s t _ _ _ _(Ybd s _ msg(n2w i)Named)V Run))a).
-- unfold Yj;apply(proj2(proj2(YbH s t _ _ _ _(Ybd s _ msg(n2w i)Named)V Run))).
intros E;apply(f_equal w2n)in E;destruct Cells as(Hi&_).
pose proof(proj1 Rec);change(w2n hp<=scratchStart)in Max.
pose proof(proj1(proj1(proj1(proj1 Prior))))as(h&_&_&_&Ph&_&_&_&_&_&Room&Top&_).
pose proof(eq_trans(eq_sym Ph)Ptr)as Fh;injection Fh as<-.
assert(i<=168)by(destruct Inside as[<-|[<-|[<-|[<-|[]]]]];lia).
repeat rewrite Yq in E by lia;lia.
*destruct q;try discriminate Frame;pose proof(YJ5 _ _ _ _ _ Run Good)as ->.
destruct(YbRG _ _ Frame)as(i&Inside& ->).
pose proof(proj2(Ybj _ _ _ _ Run))as Gl.
refine(Move s t Ms Prior hp hp 48 ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Ptr _ Al(conj(N.le_refl _)Max)
(f_equal(fun g=>FLOOKUP g journal_key)Gl) (fun k _=>f_equal(fun g=>FLOOKUP g k)Gl)Dom Byte _ _).
-- unfold Yo;now rewrite Gl.
-- intros a Fit _;change(w2n hp<=scratchStart)in Max.
assert(B:i<=80)by(destruct Inside as[<-|[<-|[<-|[]]]];lia).
exact(YrW s t _ _(ev+n2w i)%w scratchStart Ms(Ydx s _ ev i SiteEv)
ltac:(rewrite Yq by(destruct Cells;lia);pose proof(proj1 Rec);lia)Run a ltac:(lia)).
-- destruct(Qb3B.Y0g _ _ _ _ Run)as[v V].
destruct(YKg Y2L Yn3 dispatch_frame_nested YaI FEMPTY dispatch_frame_shapes
en s _ _(proj1 M)ltac:(intros k sh Bad;discriminate Bad)At Frame v V)as(w& ->).
unfold Yj;apply(proj2(proj2(YbH s t _ _ _ _(Ydx s _ ev i SiteEv)V Run))).
intros E;apply(f_equal w2n)in E;destruct Cells as(Hi&_).
destruct Inside as[<-|[<-|[<-|[]]]];repeat rewrite Yq in E by lia;lia.
- intros site f args Test Here x body ls rt o y Visit0 Prior Enter Run Good.
apply andb_true_iff in Test as[Test Mark].
pose proof(Yn _ _ _ _ _ _ Origin Visit0)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1(proj1 Prior))))as(hp&os&fs&warm&Ptr&Al&Max&_).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Cur:YF x ev)by(unfold YF;rewrite(proj2(Yak _ _(proj1 active_writer_table)_ _ _ _(proj1 M)dispatch_keeps_ev At));exact Active).
apply andb_true_iff in Test as[Test Apart];apply negb_true_iff in Apart;assert(NoCopy:f<>strlit "memcpy")by(intros ->;discriminate Apart).
apply orb_true_iff in Test as[Class|Reader].
2:{ destruct Enter as(vs&Args&Lookup&Tick);rewrite(proj1 Mx)in Lookup.
exact(Same x y Mx(YbQ 8 f Reader vs body ls rt Lookup(set_locals ls(dec_clock x))y o(proj1 Mx)Run)Dom Byte Prior). }
apply orb_true_iff in Class as[Mut|Alloc].
2:{ apply bool_decide_spec in Alloc;subst f.
destruct(YcF x y _ args body ls rt o(proj1 Mx)(proj1 create_facts)Enter Run Good)as[ret ->].
destruct(Y8U x y args body ls rt ret(proj1 Mx)Enter Run)as(h&nb&Hp&_&_&Mem&D&B&_&G&Top&Fit&End).
pose proof(eq_trans(eq_sym Hp)Ptr)as E;injection E as<-.
refine(Move x y Mx Prior h(Yab h nb)48 ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Hp Top(Ylo h nb)
ltac:(pose proof(Fit Max);lia) (G journal_key ltac:(discriminate))_ D B(fun a _ _=>f_equal(fun m=>m a)Mem) (f_equal(fun m=>m(ev+n2w 112)%w)Mem)).
intros k[<-|[<-|[<-|[<-|[<-|[]]]]]];apply G;discriminate. }
destruct(YbRP f Mut)as[Fee|Data].
+pose proof Enter as(vs&_&Look&_);rewrite(proj1 Mx)in Look.
pose proof(fee_globals f Fee vs body ls rt Look(set_locals ls(dec_clock x))y o(proj1 Mx)Run)as Eq.
change(globals y=globals x)in Eq.
assert(Top:Yo y hp)by(unfold Yo;now rewrite Eq).
refine(Move x y Mx Prior hp hp 48 ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Ptr Top Al(conj(N.le_refl _)Max)
(f_equal(fun g=>FLOOKUP g journal_key)Eq) (fun k _=>f_equal(fun g=>FLOOKUP g k)Eq)Dom Byte _ _).
*intros a Fit _;change(w2n hp<=scratchStart)in Max.
exact(YgR body(set_locals ls(dec_clock x))a(proj1 Mx)
(YbRO x _ _ _ _ _ ev a(proj1 Mx)Cur Cells ltac:(pose proof(proj1 Rec);lia)Fee Enter)
(_,_) (reached_root _ _)(checked_callee _ _ _ _ _ _(proj1 Mx)Enter)o y Run).
*exact(YgR body(set_locals ls(dec_clock x))(ev+n2w 112)%w(proj1 Mx)
(YQ5 x _ _ _ _ _ ev _(proj1 Mx)Cur(YXE ev Rec)Fee Enter)
(_,_) (reached_root _ _)(checked_callee _ _ _ _ _ _(proj1 Mx)Enter)o y Run).
+pose proof(YbK YaI en site x f args body ls rt At Here Enter)as Visit.
pose proof(YaO _ _ _ _ Visit)as Cut;rewrite Exec,Run in Cut;cbn[snd]in Cut.
exact(Calls R site f args x body ls rt o y(Phase site f x Visit0 Mark)Data NoCopy Here At Enter Run Good ltac:(lia)Cur
(Same x(set_locals ls(dec_clock x))Mx eq_refl eq_refl eq_refl Prior)). }
assert(Pair:YdW YaI en P Yy3).
{ intros s o t At Prior Run Good;pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof(proj1(proj1(proj1(proj1 Prior))))as(h&old&fresh&warm&Ptr&Al&Max&_&_&_&_&FloorH&_).
destruct(Yepa s t h o Ms Ptr Max Run Good)
as(mid&last&Visit&Named&Tail&End&Top&Fit&G&Dom&Byte&Words).
assert(Before:P mid).
{ refine(Move s mid Ms Prior h(Yab h(n2w 24))48 ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Ptr Top(Ylo _ _)ltac:(lia) (G journal_key ltac:(discriminate))_ Dom Byte(fun a Bound _=>Words a(or_introl Bound))_).
2:{ unfold Yj;apply Words;right;rewrite Yq by(destruct Cells;lia).
change(w2n h<=scratchStart)in Max;pose proof(proj1 Rec);lia. }
intros k[<-|[<-|[<-|[<-|[<-|[]]]]]];apply G;discriminate. }
pose proof(Yn _ _ _ _ _ _ At Visit)as To.
pose proof(YQ _ _ _ _ Tail(path_mapped _ _ _ _ M To))as Ml.
apply(Same last t Ml(f_equal(@Yy _)End) (f_equal(@memaddrs _ _)End) (f_equal(@be _ _)End)).
set(top:=Yab h(n2w 24))in*.
set(R:=Yah owns h top).
assert(Expanded:Y7 mid bs tx msg fence first R).
{ refine(Y5Y s mid bs tx msg fence first h top owns _ _(proj1(proj1(proj1(proj1 Prior))))Ptr Top(Ylo _ _)ltac:(lia)
(G(strlit "bs")ltac:(discriminate)) (G(strlit "ts")ltac:(discriminate))Dom Byte(fun a Bound=>Words a(or_introl Bound))).
intros b len[Old|[-> ->]];[now left|right;lia]. }
assert(Stage:Live R mid).
{ destruct Before as((((_&Cat) &Sep) &Rest) &Extra);exact(conj(conj(conj(conj Expanded Cat)Sep)Rest)Extra). }
assert(Copied:Yfpn mid ev msg).
{ exact(Yfpq s mid ev msg bs tx fence first h owns(proj1(proj1(proj1(proj1 Prior))))
Ptr Rec Words ltac:(change(w2n h+24<=w2n top<=scratchStart)in Fit;lia) (Header s At Prior)). }
assert(Phase:forall site f x,reached Ykm mid site x ->YMg site f=true ->dispatch_phase msg owns ev en R site f x).
{ intros site f x V Mark;right;exists h,top,mid;exact(conj eq_refl(conj Mark(conj To(conj V(conj Named(conj Al(conj(proj1 Fit)Copied))))))). }
destruct(Check R mid Ykm(fun _=>false)YMg(or_introl Region)To Phase
ltac:(intros q Bad;discriminate) (proj2 dispatch_phase_plans)mid o last(reached_root _ _)Stage Tail Good)
as((((Rt&Cat) &Sep) &Rest) &Extra).
exact(conj(conj(conj(conj(Yd0 last bs tx msg fence first R owns(fun _ _ O=>or_introl O)Rt)Cat)Sep)Rest)Extra). }
assert(Plan:YdW YaI en P YaI).
{ refine(Check owns en YaI copy_leaf Y0Q Region(reached_root _ _)_ _(proj1 dispatch_phase_plans)).
{ intros site f x V Mark;left;auto. }
intros q Ex;apply andb_true_iff in Ex as[_ E];apply bool_decide_spec in E;now subst q. }
apply(Plan en r z(reached_root _ _)Initial Exec);destruct r;exact Flow||contradiction.
Qed.
End Dispatch.

End ClearArea.
End QcwW.

Module QcwX.
Import QcwV QSt Qth QkU QaC.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QGY QaU Qav Qa5u QaAc QaEx Qkw Qwe QqE Qaw QJ QQ QdP QaR Qh4 QfP Qaq QnK QeH QfH Qae Qad QbA Qbb QZ QU QbX Qab Qaj QN QT QQv.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import Qcvc Qchz QcvX QiW Qf8 Qaa Qao Qak Qap QY Qbp Qbh.
Import HostMemory.
Import Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Dispatch.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).


Hypothesis LogBefore:w2n log+YJ<=w2n tx.
Local Abbreviation P:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).

Lemma dispatch_bitmap_journal(en x z:S)site args body ls rt r:
mapped en ->Ygb en(ev+n2w 112)%w ->owns fence(w2n first-w2n fence) ->
reached YaI en site x ->YN site(strlit "compute_jumpdests")args ->
QJ.entry_call x(strlit "compute_jumpdests")args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yaf r ->
P call ->P z.
Proof.
intros M Order Region At Here Enter call Eval Flow(((Gr&Ix) & (Cold&Cache) &Fields) &Fee&St).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(Order _ _ At(YbqK _ _ _ Here(or_introl eq_refl)))
as((fp&sp&Fp&Sp&Range&Upper) & (h&fp0&sp0& (_&Fp0&Sp0) &_&_&Floor&_)).
rewrite Fp in Fp0;injection Fp0 as<-.
destruct(evaluate_invariants _ _ _ _ Eval)as(D&_&B&_).
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag.
destruct Enter as(vs&Args&Look&Tick);rewrite(proj1 Mx)in Look.
exfalso;exact(Ym7 6 _ bitmap_no_error _ _ _ _ Look call z ex(proj1 Mx)Eval). }
destruct(YbUv x z args body ls rt v Mx Enter Eval)as(len& -> &N&Fit).
destruct(Y2z call z len fp sp v(proj1 Mx)N Fit Fp Sp Range Eval)as(bm&_&Base&End&G&Keep).
pose proof(proj1 Gr)as(hp&os&fs&warm&Ptr&Al&Max&_).
assert(Top:Yo z hp)by(unfold Yo;rewrite G,FLOOKUP_UPDATE;exact Ptr).
assert(W:forall a,w2n a+8<=w2n hp ->a<>(msg+n2w 48)%w ->memory z a=memory call a)
by(intros;apply Keep;left;change(w2n hp<=scratchStart)in Max;lia).
split.
2:{ refine(fee_links_outside_message call z bs tx log msg fence first hp hp owns(proj1 Gr)Region Ptr Top
(N.le_refl _)_ _ D B _ LogBefore _ Fee St);try(rewrite G,FLOOKUP_UPDATE;reflexivity).
intros;apply Keep;left;change(w2n hp<=scratchStart)in Max;lia. }
split.
- refine(YGg call z bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns hp hp
Mx Gr Ix Region Ptr Top Al(conj(N.le_refl _)Max)_ D B W).
intros k[<-|[<-|[<-|[<-|[]]]]];rewrite G,FLOOKUP_UPDATE;reflexivity.
- split.
+refine(packet_cache_message_write start call z hp hp bs pl rows n bo arr tx log buf msg fence first packet 48
Ptr Top Al(conj(N.le_refl _)Max)ltac:(lia)ltac:(lia)ltac:(lia)_ _ D B W Cold Cache).
*rewrite G,FLOOKUP_UPDATE;reflexivity.
*intros k[-> | ->];rewrite G,FLOOKUP_UPDATE;reflexivity.
+refine(Yu1 call z bs tx msg fence first addresses hp hp 48 ev owns(proj1 Gr)Region
Ptr Top(N.le_refl _)ltac:(lia)ltac:(lia)ltac:(lia)D B _ W _ Fields).
*rewrite G,FLOOKUP_UPDATE;reflexivity.
*unfold Yj;apply Keep;right;lia.
Qed.
End Dispatch.

End ClearArea.
End QcwX.

Module QcwY.
Import alignment.
Import Qcvh QcjV QcwV QMP QHL QbJq Qth Qcl Qcr Qb2 QgG QbJv QAN Qce QaF Qbn Qrq QbJp QbJx QK0 QzG Qb3E QGY Qcvg Qb3G Qf8 QtT QEp QacF QbJu Qcvf Qao.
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
Import Qaz Qcc Qcr QeQ QY Qan.
Open Scope N_scope.

Import alignment.
Import Qez Qb1 Qar Qe9 Qh5 Qcj Qb9 Qas QbA Qbb Qmt Qic Qbs QaW Qem Qkp Qes Qcl Qnl QkX Qaq QeR Qad QaI Qyk QaA QaQ Qkk QB1 QlP QNM Qa5 QU Qaa QQ QN QT Qaf QJ QaH QY QaO QbQ QbR Qje QdV Qbj QaR QaC QgO Qdf Qbd Qbt QcF Qdc QmQ Qd7 QiC Qb2w QcJ Qb2y QCR QTd Qab Qac QZa Qb3l QVL QiI Qb3m QFr QEP QiX QsI QdA QbG QZ Qae.
Import panLang.
Import QYg Qbg Qeu QB9 QVj Qag Qbp QZ.

Import QJ5 QiD Qb6 QcM Ql7 Qol QhF Qir QcvW Qn7 Q3X QfJ Qcq Qah QdC QbKu QqP QcL.
Import HostMemory.
Import Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.

Import Qchs QcG9 Qh4 Q1e Qaj Qcd Qd0 Qai QG.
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
Import QGY QG QT QN QU QQ QJ Qaf Qaa Qaj Qau QnS Qca Qa9 Qby Qgx Qbk Qkd QaT QbV Qao Qbv QgG QaL Qfc Qh4 QcR Q30 Qb3J QiD QgZ Qa8 QdI Qam QdW QaR QeH QfH QaA Qaq Qad QfP QbG Qar QZ QY Qab Qb1 Qbs Qaz QgE QcJ QaU Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qbb Qaq Qas QaQ QU Qad QsI Qb9 Qbt Qcj QbA.

Import Qcvc Qcvb Qchz Q30 Qb3J Qa8 Q9B QTd Qa5 Qap Qae QDn Qcvd QS7 QxU Qao Qbq Qcw Qb3f Qci0 Qb3k QaW Qbd.
Import extra.
Import Qc6 QaQ Qas QbJn QbJq Qgj QxU Qb2 Qcl QaW Qbd QcF Qbt QaH QoK Qak Qby Qah QbJr QbJo Qcve.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).




Local Abbreviation J:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).

Lemma mark_journal(s t:S)side row dst key value ret:
(forall b len,base b len ->owns b len) ->
List.In row(YzU side) ->
(match side with Some false=>List.In(record_offset row)[8;24;40;56]|_=>True end) ->
Yj s(YJ3 side bs tx msg)(record_offset row)=Word dst ->
mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
Yisy s side row dst key owns ->J s ->P t ->J t.
Proof.
intros Sub Member Side Slot M T K V Run Q(Seed&Fee&St)Post.
split;[exact Post|].
refine(mark_fee_links s t bs tx msg fence first owns log side row dst key value ret
(proj1(proj1(proj1 Seed)))Member Side Slot M T K V Run _ _ Q _ _ Fee St);apply Sub;left.
- left;left;left;split;reflexivity.
- right;split;reflexivity.
- left;right;split;reflexivity.
- left;left;right;right;right;left;right;split;reflexivity.
Qed.

Theorem code_mark_journal x z body ls rt r:
(forall b len,base b len ->owns b len) ->YH ev ->
mapped start ->reached QG.entry_call start(Yku transaction_code)x ->installed_key_address x ->
QJ.entry_call x(strlit "htab_set")(Ym2 transaction_code)body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yaf r ->J call ->J z.
Proof.
intros Sub Rec M At KeyAt En call Eval Flow Seed.
pose proof(code_mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses
x z body ls rt r Sub Rec M At KeyAt En Eval Flow(proj1 Seed))as Post.
destruct Seed as(Seed&Saved);destruct KeyAt as(bs0&Bs0&Sk).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YcF x z(strlit "htab_set") (Ym2 transaction_code)body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)En Eval Flow)as[v ->].
pose proof(proj1(proj1(proj1 Seed)))as(h&os&fs&ws0&Ptr&Al&Max&Bl&Tr&FenceStart&Fit&End&Bs&Ts&Block&Tx&Warm&Group&Unique&Bounds).
set(key:=YE bs).
change(FLOOKUP(globals x)(strlit "bs")=Some(ValWord bs))in Bs;rewrite Bs in Bs0;injection Bs0 as<-.
assert(OwnKey:owns key 64)by(apply Sub;left;left;apply active_key_region).
assert(Size:w2n key+64<=dimword 64)by(pose proof(Bounds key 64 OwnKey);pose proof(w2n_lt h);lia).
pose proof(Yfpb start x key(proj1 M)At Sk ltac:(lia))as K.
destruct(Yz6 x transaction_code body ls rt(proj1 Mx)En)as(-> &holder&dst&actual& (Hg&Dom&Slot&Dst&Key&Val) &Actual).
change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as<-.
change(Ya x(strlit "k")actual)in Actual;unfold Ya in Actual,K;rewrite K in Actual;injection Actual as<-.
refine(mark_journal call z(Some false) (Build_record_table 40 52 56 8)dst key(n2w 1)v Sub
ltac:(unfold YzU,tx_rows;cbn[List.In];tauto)ltac:(cbn;tauto)Slot Mx Dst Key Val Eval _(conj Seed Saved)Post).
split;[discriminate|right;split;[change(w2n key+52<=dimword 64);lia|]].
intros a(j&J& ->);exists key,64;split;[exact OwnKey|].
change(j<52)in J;unfold YB;rewrite(Yns key 52 j ltac:(lia)J).
assert(A:aligned 3 key)by(apply aligned_align);apply aligned_w2n in A;change(w2n key mod 8=0)in A.
pose proof(N.div_mod(w2n key)8 ltac:(discriminate));lia.
Qed.


Theorem address_mark_journal x z field body ls rt r:
(forall b len,base b len ->owns b len) ->YH ev ->mapped x ->
(field=Qgj.Ysi \/field=block_reads) ->
(exists key,Ya x(strlit "addr")key/\Yb5 20 owns key) ->
QJ.entry_call x(strlit "htab_set")(Ym2 field)body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yaf r ->J call ->J z.
Proof.
intros Sub Rec M Cases Keys En call Eval Flow(Seed&Saved).
pose proof(address_mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses
x z field body ls rt r Sub Rec M Cases Keys En Eval Flow Seed)as Post.
destruct Keys as(key&Named&Query).
destruct(YcF x z(strlit "htab_set") (Ym2 field)body ls rt r(proj1 M)ltac:(vm_compute;reflexivity)En Eval Flow)as[v ->].
pose proof(proj1(proj1(proj1 Seed)))as(h&os&fs&ws0&Ptr&Al&Max&Bl&Tr&FenceStart&First&End&Bs&Ts&_).
destruct(Yz6 x field body ls rt(proj1 M)En)as(-> &holder&dst&actual&Fields&Actual).
destruct Cases as[->| ->];destruct Fields as(Hg&Dom&Slot&D&K&V);change(Ya x(strlit "addr")actual)in Actual;
unfold Ya in Actual,Named;rewrite Named in Actual;injection Actual as<-.
- change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as<-.
refine(mark_journal call z(Some false) (Build_record_table 8 20 24 32)dst key(n2w 1)v Sub
ltac:(now left)ltac:(now left)Slot M D K V Eval _(conj Seed Saved)Post).
split;[discriminate|now right].
- change(FLOOKUP(globals call)(strlit "bs")=Some(ValWord holder))in Hg;rewrite Bs in Hg;injection Hg as<-.
refine(mark_journal call z(Some true)YaF dst key(n2w 1)v Sub
ltac:(apply in_or_app;right;now left)I Slot M D K V Eval _(conj Seed Saved)Post).
split;[reflexivity|now right].
Qed.
End Storage.

End ClearArea.
End QcwY.

Module QcwZ.
Import QcwV QSt Qth QkU QcwY QbJv QAN Qce QaF Qbn Qrq QbJp QbJx QK0 QzG Qb3E QGY Qcvg Qb3G Qf8 QtT QEp QacF QbJu Qcvf Qao.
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
Import Qaz Qcc Qcr QeQ QY Qan.
Open Scope N_scope.

Import alignment.
Import Qez Qb1 Qar Qe9 Qh5 Qcj Qb9 Qas QbA Qbb Qmt Qic Qbs QaW Qem Qkp Qes Qcl Qnl QkX Qaq QeR Qad QaI Qyk QaA QaQ Qkk QB1 QlP QNM Qa5 QU Qaa QQ QN QT Qaf QJ QaH QY QaO QbQ QbR Qje QdV Qbj QaR QaC QgO Qdf Qbd Qbt QcF Qdc QmQ Qd7 QiC Qb2w QcJ Qb2y QCR QTd Qab Qac QZa Qb3l QVL QiI Qb3m QFr QEP QiX QsI QdA QbG QZ Qae.
Import panLang.
Import QYg Qbg Qeu QB9 QVj Qag Qbp QZ.

Import QJ5 QiD Qb6 QcM Ql7 Qol QhF Qir QcvW Qn7 Q3X QfJ Qcq Qah QdC QbKu QqP QcL.
Import HostMemory.
Import Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.

Import Qchs QcG9 Qh4 Q1e Qaj Qcd Qd0 Qai QG.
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
Import QGY QG QT QN QU QQ QJ Qaf Qaa Qaj Qau QnS Qca Qa9 Qby Qgx Qbk Qkd QaT QbV Qao Qbv QgG QaL Qfc Qh4 QcR Q30 Qb3J QiD QgZ Qa8 QdI Qam QdW QaR QeH QfH QaA Qaq Qad QfP QbG Qar QZ QY Qab Qb1 Qbs Qaz QgE QcJ QaU Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qbb Qaq Qas QaQ QU Qad QsI Qb9 Qbt Qcj QbA.

Import Qcvc Qcvb Qchz Q30 Qb3J Qa8 Q9B QTd Qa5 Qap Qae QDn Qcvd QS7 QxU Qao Qbq Qcw Qb3f Qci0 Qb3k QaW Qbd.
Import extra.
Import Qc6 QaQ Qas QbJn QbJq Qgj QxU Qb2 Qcl QaW Qbd QcF Qbt QaH QoK Qak Qby Qah QbJr QbJo Qcve.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Hypothesis LogBefore:w2n log+YJ<=w2n tx.
Local Abbreviation P:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).



Theorem warm_phase_journal(en u z:S)q args p ls rt o lower:
mapped en ->YH ev ->dispatch_phase msg addresses ev en owns q(strlit "warm_address")u ->
(forall b len,base b len ->owns b len) ->
YxH(strlit "warm_address")=true ->YN q(strlit "warm_address")args ->
reached YaI en q u ->QJ.entry_call u(strlit "warm_address")args p ls rt ->
let call:=set_locals ls(dec_clock u)in evaluate(p,call)=(o,z) ->Yaf o ->
lower<=clock z ->YF call ev ->P call ->
YF en ev ->P z.
Proof.
intros M Rec Phase Sub W Here V Enter call Run Flow Time Ac Seed Active.
destruct Phase as[(_&Outer)|(key&top&mid&Eq&Mark&Path&At&Name&Al&Size&Copied)].
{ exfalso;exact(Yfq9 q _ args W Outer Here eq_refl). }
unfold YMg in Mark;rewrite W in Mark;cbn in Mark.
apply orb_true_iff in Mark as[Bad|Warm].
{ destruct(Yfq7 q _ args Bad Here)as[BadF _];discriminate BadF. }
destruct(Yfq6 q _ args Warm Here)as[_ ->].
assert(Region:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
refine(proj1(Yfpl mid u z q key ev p ls rt o lower P(fun _=>False)
(proj1(path_mapped _ _ _ _ M Path))Name At Warm Enter Ac Run Flow Time Seed _(path_mapped _ _ _ _ M V)_)).
- intros s t Ms Same.
exact(depth_journal_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses LogBefore s t Rec Region Ms
(f_equal(@globals _ _)Same) (f_equal(@memaddrs _ _)Same) (f_equal(@be _ _)Same)
(fun a _ _=>f_equal(fun m=>m a)(f_equal(@memory _ _)Same:memory t=memory s))).
- intros s t dst ret Hit Same Slot T K Val Exec Cut Old;split;[|intros a Bad;contradiction].
assert(Target:Yyn s msg dst).
{ assert(EvMid:YF mid ev).
{ unfold YF;rewrite(proj2(Yak _ _(proj1 active_writer_table)_ _ _ _(proj1 M)dispatch_keeps_ev Path));exact Active. }
exact(Yfpo mid u s q ev msg dst(proj1(path_mapped _ _ _ _ M Path))
EvMid Rec At Warm Same Copied Slot). }
pose proof(path_mapped p call _ _(path_mapped _ _ _ _ M V)Hit)as Ms.
refine(mark_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses
s t None(Build_record_table 152 20 24 4)dst key(n2w 1)ret Sub ltac:(now left)I(proj1 Target)Ms T K Val Exec I Old _).
refine(warm_body_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses
s t dst key ret Sub Rec Ms T K Val Exec(proj1 Old)Target _).
rewrite Eq;split;[pose proof(w2n_lt top);lia|exact(YrN key top addresses Al Size)].
Qed.
End Storage.

End ClearArea.
End QcwZ.

Module Qcwa.
Import QcwV QSt Qth QkU QaC.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QGY QaU Qav Qa5u QaAc QaEx Qkw Qwe QqE Qaw QJ QQ QdP QaR Qh4 QfP Qaq QnK QeH QfH Qae Qad QbA Qbb QZ QU QbX Qab Qaj QN QT QQv.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qrq Q8Q Qbg Qag Qac QNR Qao QaV Qa3 Qah ProtectedGlobal Qb3e Qxo QaM QdW Qb0F Qam.
Import Qcw Qbq Qgj QxU.

Import QS7 Qb3f Qcvc QcCM Qchz QcvX QG Qap QY QZ Qbh QcR Qaa.
Import HostMemory.
Import Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example empty_ws:call_global_check(strlit "ws")(preserves_key(strlit "ws")5)(Yh guestFn_acct_empty)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example empty_count:call_global_check journal_key(preserves_key journal_key 5)(Yh guestFn_acct_empty)=true.
Proof. vm_compute;reflexivity. Qed.
Section Dispatch.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).


Hypothesis LogBefore:w2n log+YJ<=w2n tx.
Local Abbreviation P:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).

Definition account_journal_sites(body:prog 64)(call:S):=
(forall u o t,reached body call after_block_read u ->evaluate(after_block_read,u)=(o,t) ->
YaW o ->lower<=clock t ->P u ->P t) /\
(forall q g xs u p loc sh o t,Yeqs q g ->g<>strlit "acct_empty" ->
reached body call q u ->YN q g xs ->QJ.entry_call u g xs p loc sh ->
let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(o,t) ->Yaf o ->lower<=clock t ->P sub ->P t).

Theorem account_journal_calls input ctxt s0 k(x z:S)site f args body ls rt r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
mapped x ->YxH f=true ->f<>strlit "memcpy" ->f<>strlit "compute_jumpdests" ->
YN site f args ->QJ.entry_call x f args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yaf r ->lower<=clock z ->
reached QG.entry_call start body call ->YH ev ->owns fence(w2n first-w2n fence) ->
P call ->account_journal_sites body call ->P z.
Proof.
intros D Init M W NC NB Here Enter call Eval Flow Cut Root Rec Region Initial(Witness&Calls).
assert(Same:forall s t,mapped s ->Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Ms E Dom Byte;refine(depth_journal_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses LogBefore s t
Rec Region Ms(f_equal snd E)Dom Byte _);intros;now rewrite(f_equal fst E:memory t=memory s). }
assert(Non:account_leaf f=false).
{ unfold YxH in W;apply existsb_exists in W as(g&In&Eq);apply bool_decide_spec in Eq;subst g.
cbn[map List.In]in In;repeat destruct In as[<-|In];try contradiction;reflexivity. }
refine(Yeqr x z f args body ls rt r P lower Ys9 account_leaf 5 M _ _ _ Non
(Yeqt f W NC NB)Enter Eval Flow Cut Initial).
- exact Same.
- intros a u o t A At Run Out Time Prior;apply orb_true_iff in A as[A|A].
+apply Y0r in A;subst a;exact(Witness u o t At Run Out Time Prior).
+destruct(Y9h a A)as[tab ->].
destruct(YQe tab u t o(proj1(path_mapped _ _ _ _(M:mapped call)At))Run Out)as(b&ll&rs&v&fin&En&SetRun& ->).
pose proof(path_mapped _ _ _ _(M:mapped call)At)as Mu.
refine(Same fin(set_locals(locals u)fin) (YQ _ _ _ _ SetRun Mu)eq_refl eq_refl eq_refl _).
exact(Calls(Yku tab)(strlit "htab_set")(Ym2 tab)u b ll rs _ fin
(or_intror(conj eq_refl(ex_intro _ tab eq_refl)))ltac:(discriminate)At(conj eq_refl eq_refl)En SetRun I Time
(Same u(set_locals ll(dec_clock u))Mu eq_refl eq_refl eq_refl Prior)).
- intros q g xs u p loc sh o t Good At H En sub Run Out Time Prior.
destruct(decide(g=strlit "acct_empty"))as[->|Other];[|exact(Calls q g xs u p loc sh o t(or_introl Good)Other At H En Run Out Time Prior)].
pose proof(path_mapped _ _ _ _(M:mapped call)At)as Mu.
pose proof(Yn _ _ _ _ _ _ Root(YbK body call q u _ xs p loc sh At H En))as Reach.
destruct Prior as(((Gr&Ix) & (Cold&Cache) &Fields) &Fee&St).
destruct(YcF u t(strlit "acct_empty")xs p loc sh o(proj1 Mu)ltac:(vm_compute;reflexivity)En Run Out)as[v ->].
assert(Fn:FLOOKUP Yi(strlit "acct_empty")=Some([],(Yh guestFn_acct_empty,One)))by(vm_compute;reflexivity).
destruct En as(vs&Args&Look&Tick);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mu)Fn Look)as ->.
pose proof(proj1 Gr)as(h&old&fresh&warm&Ptr&Al&Max&_).
destruct(Y0S(w2n h)sub t _ Mu(ex_intro _ h(conj Ptr(conj(N.le_refl _)Max)))Run I)as(top&Top&Grow).
destruct(Y0R sub t _ Mu(ex_intro _ h(conj Ptr Al))Run I)as(h1&Hp&Align).
rewrite Top in Hp;injection Hp as<-.
pose proof(YVX sub t h v Mu Ptr Max Run)as Keep.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&B&_).
assert(Keys:forall name,List.In name dispatch_names ->FLOOKUP(globals t)name=FLOOKUP(globals sub)name).
{ intros name K;pose proof empty_account_keys as Check;rewrite List.forallb_forall in Check.
exact(YbG name _(Ybx name 5) (Yh guestFn_acct_empty) (Check name K)sub t _(proj1 Mu)Run). }
split.
2:{ refine(fee_links_outside_message sub t bs tx log msg fence first h top owns(proj1 Gr)Region Ptr Top
(proj1 Grow)_ _ Dom B(fun a Bound _=>Keep a ltac:(lia))LogBefore _ Fee St).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- exact(YbG _ _(Ybx _ 5)_ empty_count sub t _(proj1 Mu)Run). }
split.
+exact(YGg sub t bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns h top
Mu Gr Ix Region Ptr Top Align Grow Keys Dom B(fun a Bound _=>Keep a ltac:(lia))).
+split.
*refine(packet_cache_message_write start sub t h top bs pl rows n bo arr tx log buf msg fence first packet 48
Ptr Top Align Grow ltac:(lia)ltac:(lia)ltac:(lia)_ _ Dom B(fun a Bound _=>Keep a ltac:(lia))Cold Cache).
-- exact(YbG _ _(Ybx _ 5)_ empty_ws sub t _(proj1 Mu)Run).
-- intros name[-> | ->];apply Keys;cbn;tauto.
*refine(Yu1 sub t bs tx msg fence first addresses h top 48 ev owns(proj1 Gr)Region
Ptr Top(proj1 Grow)ltac:(lia)ltac:(lia)ltac:(lia)Dom B _(fun a Bound _=>Keep a ltac:(lia))_ Fields).
-- apply Keys;cbn;tauto.
-- rewrite Init in Reach.
refine(YRD input ctxt s0 k sub t(ev+n2w 112)%w v D Reach _ Run).
destruct Rec as(Lo&Hi&_);change(w2n ev+280<=2965299200)in Hi.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Dispatch.

End ClearArea.
End Qcwa.

Module Qcwb.
Import QcwV QZN Qth QkU Qcwa Qcvj QqP Qf7 QgG Qao.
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
Import Qaz Qcc Qcr QeQ QY Qan.
Open Scope N_scope.

Import alignment.
Import Qez Qb1 Qar Qe9 Qh5 Qcj Qb9 Qas QbA Qbb Qmt Qic Qbs QaW Qem Qkp Qes Qcl Qnl QkX Qaq QeR Qad QaI Qyk QaA QaQ Qkk QB1 QlP QNM Qa5 QU Qaa QQ QN QT Qaf QJ QaH QY QaO QbQ QbR Qje QdV Qbj QaR QaC QgO Qdf Qbd Qbt QcF Qdc QmQ Qd7 QiC Qb2w QcJ Qb2y QCR QTd Qab Qac QZa Qb3l QVL QiI Qb3m QFr QEP QiX QsI QdA QbG QZ Qae.
Import panLang.
Import QYg Qbg Qeu QB9 QVj Qag Qbp QZ.

Import QJ5 QiD Qb6 QcM Ql7 Qol QhF Qir QcvW Qn7 Q3X QfJ Qcq Qah QdC QbKu QqP QcL.
Import HostMemory.
Import Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.

Import Qchs QcG9 Qh4 Q1e Qaj Qcd Qd0 Qai QG.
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
Import QGY QG QT QN QU QQ QJ Qaf Qaa Qaj Qau QnS Qca Qa9 Qby Qgx Qbk Qkd QaT QbV Qao Qbv QgG QaL Qfc Qh4 QcR Q30 Qb3J QiD QgZ Qa8 QdI Qam QdW QaR QeH QfH QaA Qaq Qad QfP QbG Qar QZ QY Qab Qb1 Qbs Qaz QgE QcJ QaU Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QaW Qbb Qaq Qas QaQ QU Qad QsI Qb9 Qbt Qcj QbA.

Import Qcvc Qcvb Qchz Q30 Qb3J Qa8 Q9B QTd Qa5 Qap Qae QDn Qcvd QS7 QxU Qao Qbq Qcw Qb3f.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Hypothesis BSKey:w2n bs+80<=w2n(YE bs).
Hypothesis KeyLog:w2n(YE bs)+64<=w2n log.
Hypothesis LogBefore:w2n log+YJ<=w2n tx.
Local Abbreviation P:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).

Definition journal_read_sites lower(body:prog 64)(call:S):=
(forall u o t,reached body call after_block_read u ->evaluate(after_block_read,u)=(o,t) ->
YaW o ->lower<=clock t ->P u ->P t) /\
(forall tab xs u p loc sh o t,reached body call(Yku tab)u ->
YN(Yku tab) (strlit "htab_set")xs ->
QJ.entry_call u(strlit "htab_set")xs p loc sh ->
let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(o,t) ->Yaf o ->lower<=clock t ->P sub ->P t).

Theorem storage_journal_sites input ctxt s0 k lower root after body call:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
wrapper_packet_origin start lower root after msg packet ->reached root after body call ->mapped call ->
YH ev ->(forall b len,base b len ->owns b len) ->
w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
journal_read_sites lower body call ->
account_journal_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses body call.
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
destruct(wrapper_path_key input ctxt s0 k lower root after msg packet q x D Origin
(Yn _ _ _ _ _ _ At Visit))as(bs0&Name&Key).
destruct Seed as(Seed&Fee&St).
pose proof(proj1(proj1(proj1 Seed)))as(h&old&fresh&warm&Ptr&A&Max&BsEnd&TxEnd&Fence&After&Fit&Bs&_).
change(FLOOKUP(globals x)(strlit "bs")=Some(ValWord bs))in Bs;rewrite Bs in Name;injection Name as<-.
destruct(YcF x z(strlit "sk_make")args p ls rt r(proj1 M)ltac:(vm_compute;reflexivity)Enter Eval Flow)as[v ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
destruct Enter as(vs&Args&Look&Tick);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
destruct(Yjp en z(YE bs)v(proj1 M)Key ltac:(pose proof(w2n_lt tx);lia)Eval)as(G&W).
destruct(evaluate_invariants _ _ _ _ Eval)as(Dom&_&B&_).
split;[exact(storage_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses en z M Rec Sub Early Tx G Dom B W Seed)|].
assert(Top:Yo z h)by(unfold Yo;now rewrite G).
refine(fee_links_scratch en z bs tx log msg fence first h h owns(YE bs)0(N.le_0_l _)BSKey KeyLog
_ _(proj1(proj1(proj1 Seed)))Ptr Top(N.le_refl _)ltac:(now rewrite G)ltac:(now rewrite G)
Dom B _ LogBefore ltac:(now rewrite G)Fee St).
- apply Sub;left;left;apply active_key_region.
- apply Sub;left;apply Yka.
- intros;apply W;lia.
Qed.
End Storage.

End ClearArea.
End Qcwb.

Module Qcwc.
Import QcwV QZN Qth QkU Qcwa Qcvj QqP Qf7 QgG Qfc Qag Qnc Qda Qao.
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
Import Qaz Qcc Qcr QeQ QY Qan.
Open Scope N_scope.

Import alignment.
Import Qez Qb1 Qar Qe9 Qh5 Qcj Qb9 Qas QbA Qbb Qmt Qic Qbs QaW Qem Qkp Qes Qcl Qnl QkX Qaq QeR Qad QaI Qyk QaA QaQ Qkk QB1 QlP QNM Qa5 QU Qaa QQ QN QT Qaf QJ QaH QY QaO QbQ QbR Qje QdV Qbj QaR QaC QgO Qdf Qbd Qbt QcF Qdc QmQ Qd7 QiC Qb2w QcJ Qb2y QCR QTd Qab Qac QZa Qb3l QVL QiI Qb3m QFr QEP QiX QsI QdA QbG QZ Qae.
Import panLang.
Import QYg Qbg Qeu QB9 QVj Qag Qbp QZ.

Import QJ5 QiD Qb6 QcM Ql7 Qol QhF Qir QcvW Qn7 Q3X QfJ Qcq Qah QdC QbKu QqP QcL.
Import HostMemory.
Import Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.

Import Qchs QcG9 Qh4 Q1e Qaj Qcd Qd0 Qai QG.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import QN.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QcG7 QaV QA4 QbI Qau Qb3j Q1e QR7 Qh4 QcJ QT QG QQ QJ Qaf Qab Qad QgE Qaq Qar QaA QbG.
Open Scope N_scope.

Import SourceSemantics.
Import Qb3O Qb3N Qcw Qai Qd0 Qan QaR Qgo QcB Qf7 Qgg Qaa Qao Qbq QU Qae Qb1.
Import panProps.

Import Qb3M Qaj QiD.
Import finite_map.
Import string.
Import mlstring.
Import Qbs QCR Qb3l QdA QsI QcI Qbp.
Import panLang.
Import QgI QS7 Q8Q QNR QdP Qbw Qb3k QYg QTd Qas Qa5.
Local Opaque evaluate Yi guestAst.

Import QcG9 QYg QbKu QcGA.

Import Qcvc Qcvb QcvV Qb9I QeH Qb3L Qa8 Qf8 QbHx QaF3 Qe3 Qdk Qap Qae Q9B Qb3k QZ Qd0.
Section Witness.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Hypothesis BSKey:w2n bs+80<=w2n(YE bs).
Hypothesis KeyLog:w2n(YE bs)+64<=w2n log.
Hypothesis LogBefore:w2n log+YJ<=w2n tx.
Local Abbreviation P:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).

Theorem witness_journal input ctxt s0 k lower after depth en(s t:S)r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
wrapper_packet_origin start lower Yax after msg packet ->
reached QG.entry_call start Yax after ->opened_child_layout after ev ->
reached Yax after YaY depth ->Yy depth=Yy after ->
reached YaY depth YaI en ->reached YaI en after_block_read s ->
(forall b len,base b len ->owns b len) ->
w2n bs+80<=w2n arr+128 ->w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->
evaluate(after_block_read,s)=(r,t) ->YaW r ->lower<=clock t ->P s ->P t.
Proof.
intros D Init U Pa Origin Root(Rec&_&rec0&Cur&Ahead)At Same Entry Visit Sub BA AF AB BT Run Flow Cut
(((Gr&Ix) & (Cold&Cache) & (Q&Link&Src&Dst)) &Fee&St).
subst start.
pose proof(evaluate_decls_functions _ guestAst s0 D:code(set_clock k s0)=Yi)as C.
pose proof(Yn _ _ _ _ _ _ Root At)as To.
pose proof(Yn _ _ _ _ _ _ To Entry)as Dispatch.
pose proof(Yn _ _ _ _ _ _ Dispatch Visit)as Hit.
pose proof(YP _ _ C _ _ Hit)as Code.
destruct(Y2b s t r Code Run Flow)as[v ->].
pose proof(proj1 Gr)as(h&os&fs&wm&Ptr&A&Max&Bt&Tf&Fm&Mf&First&Bs&Ts&_).
pose proof Cache as(w&item&owner&bytes&_&_&_&_&Work&Place&Live0&_).
destruct Work as(Front&_&_&nib0&Nib&Early).
assert(Order:Ybc(set_clock k s0)w)by(intros z Name;rewrite Nib in Name;injection Name as<-;exact Early).
pose proof(Yn _ _ _ _ _ _ Entry Visit)as Rel.
destruct(wrapper_path_nibble input ctxt s0 k lower Yax after msg packet after_block_read s w D Origin
(Yn _ _ _ _ _ _ At Rel)Order)as(nib&Bound&Gap).
pose proof Live0 as(h0&H&_&_&_&Name& (_&Slot) &_&Room&_).
assert(Le:w2n w<=w2n bs).
{ destruct Place as(_&_&_&tab&_&_&_&_&Value&Span&_).
unfold Yj in Slot;rewrite Value in Slot;injection Slot as ->;lia. }
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;apply Yka).
pose proof(Y4q input ctxt s0 k s t lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop nib v owns
Prefix D Hit Bound ltac:(lia)ltac:(lia)ltac:(lia)U Pa Gr Run Cut)as Grt.
pose proof(proj1 Grt)as(top&_&_&_&Top&Al&Lim&_&_&_&_&_&BsT&TsT&_).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Keep:forall a,w2n w<=w2n a ->w2n a+8<=w2n h ->memory t a=memory s a).
{ intros a Low Size;apply(YjQ s t a v Code);[|exact Run].
apply(initialized_witness_word input ctxt s0 k s t h nib a lower v D Hit Ptr Max Size Bound);try assumption;lia. }
split.
2:{ destruct(Yho after_block_read s t(w2n h)v Code eq_refl eq_refl eq_refl
(ex_intro _ h(conj Ptr(conj(N.le_refl _)Max)))Run)as(next&Hn&Grow).
unfold Yo in Top;rewrite Top in Hn;injection Hn as<-.
assert(Check:List.forallb(Qah.entry_ok journal_key Yqs)(functions guestAst)=true/\
keeps_key journal_key Yqs after_block_read=true)by(vm_compute;split;reflexivity).
refine(fee_links_scratch s t bs tx log msg fence first h top owns(YE bs) (w2n w)
Le BSKey KeyLog _ Prefix(proj1 Gr)Ptr Top(proj1 Grow)
(eq_trans BsT(eq_sym Bs))(eq_trans TsT(eq_sym Ts))Dom Byte(fun a Lw Hi _=>Keep a Lw Hi)LogBefore
(Yap _ _(proj1 Check)(after_block_read,s)Code(proj2 Check)_ _ Run)Fee St).
apply Sub;left;left;apply active_key_region. }
split.
- split;[exact Grt|].
refine(Yeq6 input ctxt s0 k s t lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop nib v
D Hit Bound ltac:(lia)ltac:(lia)ltac:(lia)U Pa _ ltac:(lia)BT Ix Run Cut).
exact(conj(Yd0 s bs tx msg fence first owns _ Sub(proj1 Gr))(proj2 Gr)).
- split.
+destruct(Yho after_block_read s t(w2n h)v Code eq_refl eq_refl eq_refl
(ex_intro _ h(conj Ptr(conj(N.le_refl _)Max)))Run)as(next&Hn&Grow).
unfold Yo in Top;rewrite Top in Hn;injection Hn as<-.
exact(proj2(packet_interval(set_clock k s0)s t h top bs pl rows n bo arr tx log buf msg fence first packet owns w
Ptr Top Al Grow Dom Byte(eq_trans BsT(eq_sym Bs))(eq_trans TsT(eq_sym Ts))
(Yap _ _(proj1 ws_pointer_after_init) (after_block_read,s)Code eq_refl _ _ Run)
Name Keep(proj1 Gr)Cold Cache)).
+split.
*destruct(YTC s t bs tx msg fence first owns h(proj1 Gr)Prefix Ptr Q Dom Byte(eq_trans TsT(eq_sym Ts))
(fun a Low High=>Keep a ltac:(lia)High))as(Storage&Rows).
exact(conj Storage(ex_intro _ top(conj Top(YN2 t bs tx msg fence first owns h top(proj1 Grt)Top Rows)))).
*destruct(YES _ depth C To)as(_&rec&Record&Order0).
rewrite(f_equal snd Same:globals depth=globals after),Cur in Record;injection Record as<-.
destruct(Y2H depth s _(YP _ _ C _ _ To)Order0 Rel)as(fp&sp&Fp&Sp&Range).
destruct Rec as(Lo&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(w2n h<=scratchStart)in Max.
assert(Bound0:w2n ev+280<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(Slot0:w2n(ev+n2w 112)%w=w2n ev+112)by(rewrite Yq by lia;reflexivity).
split.
-- exact(eq_trans(Yf5y input ctxt s0 k en s t v nib(ev+n2w 112)%w h sp lower D Dispatch Visit
ltac:(lia)Ptr Max Sp ltac:(lia)U Pa Cut Bound ltac:(lia)Run)Link).
-- assert(Eq:forall i,i<=168 ->Yj t msg i=Yj s msg i).
{ intros;unfold Yj;apply Keep;rewrite Yq by lia;lia. }
rewrite(Eq 16 ltac:(lia)),(Eq 32 ltac:(lia));auto.
Qed.
End Witness.

End ClearArea.
End Qcwc.

Module Qcwd.
Import Qcvm QcwV QcwW QcwX QcwZ Qcwa QcwY Qcwb Qcwc QaC QLw QtT QzG QK0 Qcvf QEp QDn Qcvh Qgj QdA Qcvi QxU Qcvj QaA Qar Qaz Qcvd Qcvk Qyh Qe3 QiW Qau Qcf QZ QcR Qcvg Qrq Qqv QyC Qce Qam Qah Qao Qcvc QnK QeH QfH QnP QJ Qbw QbZ Qjs QvT Qf8 QP8 QqP Qcvb QcvW Qcva QdC.

Import Qb7 QdD QSO QbR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qgd QY QT QbZ Qa3 Qks QU Qts Qau QbG Qbh QiC QaF Qaj QfH QQ QaL Qdk Qe3 Qv7 Qab Qai Qbn Qjs QBD Qg7 QFF QQJ Qeh QJ QaV Qac Qag QSa QzT QvV QI7 QcJ QiI QIp QnK QeH Qh4 Qcf Qfc Qaa QaR QMV QN QG QdQ Qad Qbp Qbi Qct.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import QcvY QcvT Q3X Qn7.
Import HostMemory.
Import Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QUd QVO QaU QdG Qcvl Qaq Qap.
Section Tail.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Done s:= (process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation live_child_cache:= (QcvW.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).

Local Abbreviation Scan s:=(registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet
(w2n stop-w2n packet)msg fence first owns/\Yby s msg).
Local Abbreviation Data frame:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).
Local Abbreviation Covered:=(forall b len,Yah
(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len).

Local Abbreviation J frame:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).
Definition delegation_journal(after:S)frame:=
forall depth,reached Yax after YaY depth ->
Yy depth=Yy after ->
~(exists te,Yj after msg 8=Word te/\Yj after te 152=Word(n2w 0)) ->
forall site args x body ls rt o y,YN site(strlit "set_delegation")args ->
reached YaY depth site x ->QJ.entry_call x(strlit "set_delegation")args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->Yaf o ->
lower<=clock y ->YF call frame ->J frame call ->J frame y.

Theorem journal_helpers input ctxt s0 k(after depth:S)frame:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
reached QG.entry_call start Yax after ->
wrapper_packet_origin start lower Yax after msg packet ->Covered ->
w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
w2n bs+80<=w2n arr+128 ->w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->
opened_child_layout after frame ->YF after frame ->mapped depth ->
reached Yax after YaY depth ->Yy depth=Yy after ->

w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->
owns fence(w2n first-w2n fence) ->
(forall en,reached YaY depth YaI en ->Ygb en(frame+n2w 112)%w) ->
depth_cache_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame ->
delegation_journal after frame ->
~(exists te,Yj after msg 8=Word te/\Yj after te 152=Word(n2w 0)) ->
forall site f args x body ls rt o y,YC6 f=true ->YN site f args ->
reached YaY depth site x ->QJ.entry_call x f args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->Yaf o ->
lower<=clock y ->J frame call ->J frame y.
Proof.
intros Decls Begin Root Origin Cover Early TxEnd U Pa BA AF AB BT Layout Active M At Eq BSKey KeyLog LogBefore Region Order(_&Plain)Auth NZ.
pose proof(proj1 Layout)as Rec.
assert(Ev:YF depth frame)by(unfold YF;rewrite(f_equal snd Eq:globals depth=globals after);exact Active).
assert(Dom:memaddrs depth(frame+n2w 112)%w)by(apply(Ycf depth frame _ M Rec);[lia|reflexivity]).
assert(Cells:YdS frame)by(apply YkJ;rewrite<-(proj2 M);
apply(Ycf depth frame _ M Rec);[lia|reflexivity|lia|reflexivity]).
intros site f args x body ls rt o y K Here Visit Enter call Eval Good Cut Data0.
assert(Cur:YF call frame).
{ unfold YF;change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord frame)).
rewrite(proj2(Yak _ _(proj1 active_writer_table)YaY depth site x(proj1 M)depth_keeps_active Visit));exact Ev. }
unfold YC6 in K;apply orb_true_iff in K as[K|K];apply bool_decide_spec in K;subst f.
- exact(Auth depth At Eq NZ site args x body ls rt o y Here Visit Enter Eval Good Cut Cur Data0).
- pose proof(path_mapped _ _ _ _ M Visit)as Mx.
assert(Fn:FLOOKUP Yi(strlit "prepare_dispatch")=Some([],(YaI,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&Args&Look&Tick).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
pose proof(YbK YaY depth site x _ args YaI ls rt Visit Here Enter)as Entry.
destruct(Plain depth call At Eq Entry Cur(proj1 Data0))as(Recipient&Warm).
refine(phased_dispatch_journal start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns
LogBefore call y o(path_mapped _ _ _ _ M Entry)Cur Rec Cells Data0 Region Eval Good Cut
(fun gate Re I=>Warm gate Re(proj1 I))_).
intros R leaf name xs u p loc sh r z Phase Writer NotCopy H V E sub Run Valid Bound Ac Init.
assert(Inc:forall b len,owns b len ->R b len).
{ intros b len O;destruct Phase as[(-> &_)|(k0&t0&m0& -> &_)];[exact O|now left]. }
pose proof(Inc _ _ Region)as RegionR.
assert(CoverR:forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->R b len)
by(intros b len O;exact(Inc b len(Cover b len O))).
pose proof(path_mapped _ _ _ _ M Entry)as Mc.
destruct(decide(name=strlit "warm_address"))as[->|NotWarm].
{ exact(warm_phase_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns LogBefore
call u z leaf xs p loc sh r lower Mc Rec Phase CoverR Writer H V E Run Valid Bound Ac Init Cur). }
destruct(decide(name=strlit "compute_jumpdests"))as[->|Other].
+exact(dispatch_bitmap_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns LogBefore
call u z leaf xs p loc sh r(path_mapped _ _ _ _ M Entry) (Order call Entry)RegionR V H E Run Valid Init).
+pose proof(Yn _ _ _ _ _ _ Entry V)as Leaf.
pose proof(YbK YaY depth leaf u name xs p loc sh Leaf H E)as Sub.
refine(account_journal_calls start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns LogBefore
input ctxt s0 k u z leaf name xs p loc sh r Decls Begin
(path_mapped _ _ _ _ M Leaf)Writer NotCopy Other H E Run Valid Bound
(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ At Sub))Rec RegionR Init
(storage_journal_sites start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns BSKey KeyLog LogBefore
input ctxt s0 k lower Yax after p sub Decls Begin Origin(Yn _ _ _ _ _ _ At Sub)
(path_mapped _ _ _ _ M Sub)Rec CoverR Early TxEnd
(conj _ _))).
*intros d res last Inside Exec Flow0 Budget Start.
pose proof(YbK YaI call leaf u name xs p loc sh V H E)as FromCall.
exact(witness_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns BSKey KeyLog LogBefore
input ctxt s0 k lower after depth call d last res Decls Begin U Pa Origin Root Layout At Eq Entry
(Yn _ _ _ _ _ _ FromCall Inside)CoverR BA AF AB BT Exec Flow0 Budget Start).
*intros tab argv a fn setloc out result last Inside Here0 Enter0 entry0 Eval0 Flow0 Budget Seed0.
destruct Here0 as[_<-].
pose proof(Yn _ _ _ _ _ _ Sub Inside)as Hit.
pose proof(path_mapped _ _ _ _ M Hit)as MapA.
destruct tab.
-- exact(address_mark_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns
a last block_reads fn setloc out result CoverR Rec MapA(or_intror eq_refl)
(read_phase_query bo arr pl rows n bs msg tx log buf floor fence first packet stop R frame owns call u a leaf name xs p loc sh block_reads
Mc Cur Rec(proj1(proj2(proj2(proj2(proj1 Data0)))))Recipient Phase CoverR Writer Other H V E Inside(or_intror eq_refl))Enter0 Eval0 Flow0 Seed0).
-- exact(address_mark_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns
a last Qgj.Ysi fn setloc out result CoverR Rec MapA(or_introl eq_refl)
(read_phase_query bo arr pl rows n bs msg tx log buf floor fence first packet stop R frame owns call u a leaf name xs p loc sh Qgj.Ysi
Mc Cur Rec(proj1(proj2(proj2(proj2(proj1 Data0)))))Recipient Phase CoverR Writer Other H V E Inside(or_introl eq_refl))Enter0 Eval0 Flow0 Seed0).
-- assert(Map0:mapped start)by(rewrite Begin;exact(conj(evaluate_decls_functions _ guestAst s0 Decls)(YR guestAst _ s0 Decls))).
pose proof(Yn _ _ _ _ _ _ At Hit)as Visit0.
rewrite Begin in Origin.
exact(code_mark_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns
a last fn setloc out result CoverR Rec Map0(Yn _ _ _ _ _ _ Root Visit0)
(wrapper_path_key input ctxt s0 k lower Yax after msg packet _ a Decls Origin Visit0)
Enter0 Eval0 Flow0 Seed0).
-- exfalso;apply NotWarm;exact(Yfq5 u a name xs p loc sh(proj1(path_mapped _ _ _ _ M Leaf))Writer E Inside).
Qed.

End Tail.

End ClearArea.
End Qcwd.

Module Qcwe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qqv QY QT Qah QbZ Qks QU QnP QyC QcR QbG Qce QZ Qap Qbh QiC QaF QfH QaU QQ QaL Qdk Qe3 Qv7 Q91 QzG Qab Qbn Qjs QBD Qeh Qao QJ QaV Qbw Qag QnK QeH Qh4 Qfc Qaa QaR QN QG QdQ Qad Qbi QEp.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import QcCB QcvX Qchz Qcvb Qn7 Q3X QcvW Qae.
Import HostMemory.
Import Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qcvc Q6c Q6y QOj Qtm Qm1 Qax.
Local Example delegation_ws:keeps_key(strlit "ws")Ynj Ycs=true.
Proof. vm_compute;reflexivity. Qed.

Section Depth.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).


Local Abbreviation Data:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Theorem authorization_cache_at_loop(call head:S)written:
mapped call ->YH ev ->owns fence(w2n first-w2n fence) ->
reached Ycs call Ygg head ->
Yo call written ->YRe call head written ->Data call ->
(registered_scan_tables head bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\
Yby head msg) ->Data head.
Proof.
intros M Rec Region Path H(Names&Dom&Byte& (hp&h&P&Q&Le) &Keep)
((Gr&Ix) & (Cold&Cache) &Fields)Scan.
pose proof(proj1(proj1 Scan))as(top&os&fs&wm&Ptr&A&Max&_).
unfold Yo in H,P,Q;rewrite H in P;injection P as<-.
unfold Yo in Ptr;rewrite Ptr in Q;injection Q as<-.
pose proof(proj2(Yak _ _(proj1 decoder_keeps_ws)_ _ _ _(proj1 M)delegation_ws Path))as World.
split;[exact Scan|];split.
- refine(packet_cache_message_write start call head written top bs pl rows n bo arr tx log buf msg fence first packet 48
H Ptr A(conj Le Max)ltac:(lia)ltac:(lia)ltac:(lia)World _ Dom Byte _ Cold Cache).
+intros k[-> | ->];apply Names;cbn;tauto.
+intros a Low _;apply Keep;now left.
- refine(Yu1 call head bs tx msg fence first addresses written top 48 ev owns(proj1 Gr)Region
H Ptr Le ltac:(lia)ltac:(lia)ltac:(lia)Dom Byte _ _ _ Fields).
+apply Names;cbn;tauto.
+intros a Low _;apply Keep;now left.
+unfold Yj;apply Keep;right.
destruct Rec as(Low&High&_);change(w2n ev+280<=2965299200)in High.
assert(Range:w2n ev+280<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
rewrite Yq by lia;change(scratchStart<=w2n ev+112);lia.
Qed.
End Depth.

End ClearArea.
End Qcwe.

Module Qcwf.
Import Qd0 Qan Qcjd QgE QaR QaM Qai Qh4 QQE QLw QtT QXC Qks QbJt Qcvm Qbh QzG QK0 Qcvf QEp QDn Qcvh Qgj QdA Qcvi QxU Qcvj QaA Qar Qaz Qcvd Qcvk Qyh Qe3 QiW Qau Qcf QZ QcR Qcvg Qrq Qqv QyC Qce Qam Qah Qao Qcvc QnK QeH QfH QnP QJ Qbw QbZ Qjs QvT Qf8 QP8 QqP Qcvb QcvW Qcva QdC.

Import Qb7 QdD QSO QbR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qgd QY QT QbZ Qa3 Qks QU Qts Qau QbG Qbh QiC QaF Qaj QfH QQ QaL Qdk Qe3 Qv7 Qab Qai Qbn Qjs QBD Qg7 QFF QQJ Qeh QJ QaV Qac Qag QSa QzT QvV QI7 QcJ QiI QIp QnK QeH Qh4 Qcf Qfc Qaa QaR QMV QN QG QdQ Qad Qbp Qbi Qct.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import QcvY QcvT Q3X Qn7.
Import HostMemory.
Import Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QUd QVO QaU QdG Qcvl Qaq Qap.
Section Tail.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Data frame:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).

Definition initial_dispatch_sites(after:S) (frame:word 64):=
(forall depth,reached Yax after YaY depth ->
Yy depth=Yy after ->
~(exists te,Yj depth msg 8=Word te/\Yj depth te 152=Word(n2w 0)) ->
forall site args x body ls rt o y,YN site(strlit "set_delegation")args ->
reached YaY depth site x ->QJ.entry_call x(strlit "set_delegation")args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->Yaf o ->
lower<=clock y ->YF call frame ->Data frame call ->
Data frame y/\forall w,Yj after frame 168=Word w ->Yyn after msg w ->
w2n msg+176<=w2n w ->w2n w+88<=scratchStart ->
forall a,Yh6 frame msg w a ->memory y a=memory x a).

Theorem initialized_dispatch_sites input ctxt s0 k(after last:S)frame:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ybc start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->
w2n(YE bs)+52<=w2n bo ->
w2n bo<=w2n arr ->w2n(YE bs)+64<=w2n arr+128 ->
w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n arr+128<=floor ->
wrapper_packet_origin start lower Yax after msg packet ->
reached QG.entry_call start Yax after ->opened_child_layout after frame ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
owns(YE bs)(Yc6(YE bs)arr) ->
owns packet(w2n stop-w2n packet) ->
mapped after ->YH frame ->Yj after frame 112=Word msg ->
Ydc after frame msg ->YrF after msg bs ->
YM8 after msg stop ->w2n stop<=scratchStart ->
evaluate(Yax,after)=(Some(panSem.Return(ValWord frame)),last) ->lower<=clock last ->
owns fence(w2n first-w2n fence) ->Data frame after ->
initial_dispatch_sites after frame ->
depth_cache_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame.
Proof.
intros D E U P NibOrder Sponge PlBs KeyBo BoArr KeyArr BufStart BufEnd FloorBound Origin Root Layout Sub Big Pack.
intros M Rec Link(w&Ev&Slot&Handle)Recipient(w' &Target&Floor&Msg&Bound)
Limit Run Time Region Seed Auth.
pose proof(proj1 Target)as Field;rewrite Handle in Field;injection Field as<-.
split.
- intros depth To Same Non site args x body ls rt o y Here Visit Enter call Eval Flow Cut Ac Init.
exact(proj1(Auth depth To Same Non site args x body ls rt o y Here Visit Enter Eval Flow Cut Ac Init)).
- intros depth en To Same Entry Active Init.
pose proof(path_mapped _ _ _ _ M To)as Md.
pose proof(f_equal fst Same:memory depth=memory after)as Mem.
assert(Cur:YF depth frame)by(unfold YF;rewrite(f_equal snd Same:globals depth=globals after);exact Ev).
assert(Cells:YdS frame)by(apply YkJ;rewrite<-(proj2 Md);
apply(Ycf depth frame _ Md Rec);[lia|reflexivity|lia|reflexivity]).
assert(DepthLink:Yj depth frame 112=Word msg)by(unfold Yj;rewrite Mem;exact Link).
assert(Facts:YrF en msg bs/\Yj en frame 168=Word w/\Yyn en msg w).
{ refine(Yfpz depth en frame msg bs w Md Cur Cells Rec DepthLink _
ltac:(unfold Yj;rewrite Mem;exact Slot)_ Floor ltac:(lia)_ Entry).
- destruct Recipient as(ptr&Low&High&Src&Dest);exists ptr;unfold Yj in*;rewrite Mem;auto.
- unfold Yyn,Yj in*;rewrite Mem;exact Target.
- intros q x args b ls rt o y Visit Here Enter Eval Flow.
pose proof(eq_trans(Yfpi depth x q args(proj1 Md)Visit Here)Same)as Copy.
pose proof(YbK YaY depth q x _ args b ls rt Visit Here Enter)as Inside.
pose proof(Yn _ _ _ _ _ _ To Inside)as Hit.
pose proof(YaO _ _ _ _ Hit)as Clock;rewrite Run,Eval in Clock;cbn[snd]in Clock.
assert(Non:~exists te,Yj depth msg 8=Word te/\Yj depth te 152=Word(n2w 0)).
{ intros(te&Env&Zero).
pose proof(Yd3c depth x frame msg te q(proj1 Md)Cur
(Ycf depth frame 112 Md Rec ltac:(lia)eq_refl)DepthLink Env Zero Visit)as Bad.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Bad. }
set(c:=set_locals ls(dec_clock x))in*.
assert(Ac:YF c frame)by(unfold YF;change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord frame));
rewrite(f_equal snd Copy:globals x=globals after);exact Ev).
assert(Prior:Data frame c).
{ refine(depth_data_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns
after c Rec Region M(f_equal snd Copy) (YbD _ _ _ _ Hit) (reached_byte_order _ _ _ _ Hit)_ Seed).
intros a _ _;exact(f_equal(fun m=>m a)(f_equal fst Copy:memory x=memory after)). }
exact(proj2(Auth depth To Same Non q args x b ls rt o y Here Visit Enter Eval Flow ltac:(lia)Ac Prior)
w Slot Target Floor ltac:(lia)). }
destruct Facts as(Recipient0&Slot0&Target0).
split;[exact Recipient0|].
intros gate AtGate _.
pose proof(YaO _ _ _ _(Yn _ _ _ _ _ _ To Entry))as Clock.
rewrite Run in Clock;cbn[snd]in Clock.
pose proof(proj1 Init)as((Tables&Cat) &Sep).
pose proof Tables as(hp&os&fs&wm&Ptr&A&Max&Bt&Tf&Fm&_).
pose proof(gate_ownership en bs tx msg fence first owns _ bo arr packet stop Tables Sub Big Pack ltac:(lia)BoArr)as Small.
pose proof(receipt_primary_gate input ctxt s0 k lower bo arr pl rows n bs ws after depth en frame msg tx log buf dir floor fence first packet stop w D)as Gate.
rewrite<-E in Gate.
exact(proj2(Gate U P NibOrder Sponge BoArr PlBs KeyBo KeyArr BufStart BufEnd FloorBound ltac:(lia)ltac:(lia)Origin Root Layout To Same Entry Active
(proj1(proj2(proj2(proj2 Init))))Recipient0 Slot0 Target0 Floor ltac:(lia) (N.le_trans _ _ _ Time Clock)
(conj(conj Small Cat)Sep))gate AtGate).
Qed.
End Tail.

End ClearArea.
End Qcwf.

Module Qcwg.
Import QcjP QSt QcwV Qcwd QkU QaC Qcwe Qcwf QNU QOj QF1 Q6c QUE Qtm QbQ Qjd Qbq Qc0 Qac Qd0 Qan Qcjd QgE QaR QaM Qai Qh4 QQE QLw QtT QXC Qks QbJt Qcvm Qbh QzG QK0 Qcvf QEp QDn Qcvh Qgj QdA Qcvi QxU Qcvj QaA Qar Qaz Qcvd Qcvk Qyh Qe3 QiW Qau Qcf QZ QcR Qcvg Qrq Qqv QyC Qce Qam Qah Qao Qcvc QnK QeH QfH QnP QJ Qbw QbZ Qjs QvT Qf8 QP8 QqP Qcvb QcvW Qcva QdC.

Import Qb7 QdD QSO QbR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qgd QY QT QbZ Qa3 Qks QU Qts Qau QbG Qbh QiC QaF Qaj QfH QQ QaL Qdk Qe3 Qv7 Qab Qai Qbn Qjs QBD Qg7 QFF QQJ Qeh QJ QaV Qac Qag QSa QzT QvV QI7 QcJ QiI QIp QnK QeH Qh4 Qcf Qfc Qaa QaR QMV QN QG QdQ Qad Qbp Qbi Qct.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import QcvY QcvT Q3X Qn7.
Import HostMemory.
Import Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QUd QVO QaU QdG Qcvl Qaq Qap.
Section Tail.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Data frame:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).


Definition journal_authorization_loop(after:S) (frame:word 64):=
forall call tab written second upper head last te ben auths count r,
reached QG.entry_call start Ycs call ->Yy call=Yy after ->
(exists depth,reached Yax after YaY depth/\Yy depth=Yy after/\reached YaY depth Ycs call) ->
YF call frame ->Yyn after msg tab ->Yj after frame 168=Word tab ->
~(exists env,Yj after msg 8=Word env/\Yj after env 152=Word(n2w 0)) ->
Yo call written ->sourceBase<=w2n written ->w2n written+88<=w2n second ->
YAr head Ymd written 20 24 second ->YxE head second upper 20 24 ->Data frame head ->YRe call head written ->
reached Ycs call Ygg head ->evaluate(Ygg,head)=(r,last) ->YaW r ->lower<=clock last ->
Yj call msg 8=Word te ->Yj call msg 0=Word ben ->Yj head te 144=Word auths ->Yj head te 152=Word count ->
Ya head(strlit "written")written ->Ya head(strlit "set_for")second ->Ya head(strlit "msg")msg ->
Ya head(strlit "te")te ->Ya head(strlit "benv")ben ->Ya head(strlit "auths")auths ->
Ya head(strlit "n")count ->Ya head(strlit "i")(n2w 0) ->
Data frame last.

Theorem delegation_from_journal_loop(after:S)frame:
mapped start ->reached QG.entry_call start Yax after ->
YH frame ->YrF after msg bs ->
YM8 after msg stop ->Ydc after frame msg ->
owns fence(w2n first-w2n fence) ->owns packet(w2n stop-w2n packet) ->
w2n log+YJ<=w2n tx ->
journal_authorization_loop after frame ->
delegation_journal start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame.
Proof.
intros M Root Rec Recipient(tab&Target&Floor&MsgB&TabB) (w&Ev&Slot&Handle)
Region Pack LogBefore Loop depth To Eq Non site args x body ls rt o y Here Visit Enter call Eval Flow Time Active(Live&Fee&Untouched).
pose proof(proj1 Target)as T0;rewrite Handle in T0;injection T0 as ->.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M Root)To)as Md.
pose proof(eq_trans(Yfpi depth x site args(proj1 Md)Visit Here)Eq)as Copy.
assert(Same:Yy call=Yy after)by exact Copy.
assert(Fn:FLOOKUP Yi(strlit "set_delegation")=Some([],(Ycs,One)))by(vm_compute;reflexivity).
pose proof(YbK YaY depth site x _ args body ls rt Visit Here Enter)as Inside.
pose proof(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ To Inside))as Global.
pose proof(path_mapped _ _ _ _ M Global)as Mc.
destruct Enter as(vs&Args&Look&Tick).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1(path_mapped _ _ _ _ Md Visit))Fn Look)as Shape;subst body.
assert(Rd:eval call Y6C=Some(ValWord msg)).
{ apply(YeI call frame 112 msg Active(Ycf call frame 112 Mc Rec ltac:(lia)eq_refl)).
exact(proj1(proj2(proj2(proj2 Live)))). }
assert(Rc:YrF call msg bs).
{ destruct Recipient as(ptr&L&H&A&B);exists ptr;unfold Yj in*;rewrite(f_equal fst Same:memory call=memory after);auto. }
assert(Kind:exists raised ret,o=Ydt raised ret).
{ destruct o as[[| | | |v|tag v|event]|];try contradiction;[exists false,v;reflexivity|cbn[Yaf]in Flow;subst tag;exists true,v;reflexivity]. }
destruct Kind as(raised&ret& ->).
destruct(Yisp call y raised ret bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns
Mc(proj1 Live)Region Rd Rc Eval)as(written&second&upper&head&last&te&ben&auths&count&r&H&Base&Order&St&New&Sg&Fg&CountKeep&Site&Run&Good&Clock&End&Tv&Bv&A&Nn&Wr&Sf&Msg&Tenv&Benv&Auths&Count&I).
pose proof(authorization_cache_at_loop start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns call head written Mc Rec Region Site H Fg Live Sg)as DataHead.
assert(Full:Data frame head).
{ split;[exact DataHead|].
destruct Fg as(Names&Dom&Byte& (hp&h&P&Q&Le) &Keep).
pose proof(eq_trans(eq_sym H)P)as E;injection E as<-.
refine(fee_links_outside_message call head bs tx log msg fence first written h owns(proj1(proj1(proj1 Live)))
Region H Q Le _ _ Dom Byte _ LogBefore CountKeep Fee Untouched).
- apply Names;cbn;tauto.
- apply Names;cbn;tauto.
- intros;apply Keep;now left. }
pose proof(Loop call tab written second upper head last te ben auths count r Global Same(ex_intro _ depth(conj To(conj Eq Inside)))Active Target Slot Non H Base Order St New Full Fg Site Run Good ltac:(lia)Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I)as Final.
refine(depth_journal_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns LogBefore last y Rec Region
(YQ _ head _ _ Run(path_mapped _ _ _ _ Mc Site)) (f_equal(@globals _ _)End)
(f_equal(@memaddrs _ _)End)(f_equal(@be _ _)End)_ Final).
intros a _ _;exact(f_equal(fun m=>m a)(f_equal(@memory _ _)End:memory y=memory last)).
Qed.
End Tail.

End ClearArea.
End Qcwg.

Module Qcwh.
Import QcwV Qac.
Import lemmas.
Import Qcvc QSt QHL QMP Qth QkU QaC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qqv QY QT Qah QbZ Qks QU QnP QyC QcR QbG Qce QZ Qap Qbh QiC QaF QfH QaU QQ QaL Qdk Qe3 Qv7 Q91 QzG Qab Qbn Qjs QBD Qeh Qao QJ QaV Qbw Qag QnK QeH Qh4 Qfc Qaa QaR QN QG QdQ Qad Qbi QEp.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import QcCB QcvX Qchz Qcvb Qn7 Q3X QcvW Qae.
Import HostMemory.
Import Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Depth.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).


Hypothesis Bound:w2n log+YJ<=w2n tx.

Local Abbreviation J:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation D:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).

Lemma same_journal(s t:S):
Y7 s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->
Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->
Yeg tx log s ->Yo3 s tx fence ->
Yeg tx log t/\Yo3 t tx fence.
Proof.
intros Gr Region Eq Dom Byte Fee St.
pose proof Gr as(hp&old&fresh&warm&Ptr&_).
pose proof(f_equal snd Eq:globals t=globals s)as Gl.
assert(Top:Yo t hp)by(unfold Yo;now rewrite Gl).
refine(fee_links_outside_message s t bs tx log msg fence first hp hp owns Gr Region Ptr Top
(N.le_refl _)ltac:(now rewrite Gl)ltac:(now rewrite Gl)Dom Byte _ Bound ltac:(now rewrite Gl)Fee St).
intros;now rewrite(f_equal fst Eq:memory t=memory s).
Qed.

Theorem depth_replay(after depth finish handler:S)v:
Y7 after bs tx msg fence first owns ->
Yeg tx log after ->Yo3 after tx fence ->
reached Yax after YaY depth ->
Yy depth=Yy after ->
mapped depth ->YF depth ev ->YH ev ->YdS ev ->
D depth ->owns fence(w2n first-w2n fence) ->
evaluate(YaY,depth)=(Ydt true v,finish) ->
lower<=clock finish ->Yl handler=Yl finish ->
(forall site f args x body ls rt o y,YC6 f=true ->YN site f args ->
reached YaY depth site x ->QJ.entry_call x f args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->Yaf o ->
lower<=clock y ->J call ->J y) ->

Yeg tx log handler/\Yo3 handler tx fence.
Proof.
intros Gr Fee St Hit Eq M Active Rec Cells Data Own Run Cut Same Calls.
pose proof(same_journal after depth Gr Own Eq(YbD _ _ _ _ Hit)
(Qbh.reached_byte_order _ _ _ _ Hit)Fee St)as Seed.
destruct(depth_journal_calls start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses
Bound depth finish _ M Active Rec Cells(conj Data Seed)Own Run ltac:(simpl;auto)Cut Calls)as(F&Links&Stored).
refine(same_journal finish handler(proj1(proj1(proj1 F)))Own _ _ _ Links Stored).
- exact(f_equal Yy Same).
- exact(f_equal memaddrs Same).
- exact(f_equal be Same).
Qed.
End Depth.

End ClearArea.
End Qcwh.

Module Qcwi.
Import Qgd QYQ.
Import panLang.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QhF Qpf Qw7 QoG QZ Qvw Qcd Qac Qb9 Qn6 QN Qaq Qas Qkj QsX Qad Qcj QcL.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst Yi.


Import QcM Ql7 Qjg QeW QaI QaR.

Import Qol Qah Qa3 QU QmW ProtectedGlobal Qaur QQ QY Qd5 Qan.
Import pan_commonProps.


Import Qchj QFF Qauu.
Import list.


Import Qchk Qchl Qbj QJ Qac Qab Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QavP QadL QadM QadK QadN QBD Qdk QaF Qai Qap Qa3 ProtectedGlobal Qah QfF QU QaB QG QQ Qab QN QT Qaf QJ Qag Qac Qaa.
Open Scope N_scope.
Local Opaque evaluate.


Import Q3X QavR QcGf Qar QT QdC QSD QGX Qxs QaU QQ Qab QdW Qao QJ QcZB QcZ8 Qb8g QcJ QN Qaq Qad Qam QadN Qct.
Open Scope N_scope.

Import alignment.

Import Qb8f Qb4H Qb6 Qb4C QaS Qqp QQL Qchj.


Import Qcvp Qay QkU Qcvl Qg7 Qb8g.
Local Example restore_keeps_ev:
call_global_check(strlit "ev")(preserves_key(strlit "ev")9)(Yh guestFn_state_restore)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem replay_handler_cache(start h t:S)child msg bank rv bs pl rows n bo arr tx log buf address fence first floor packet:
mapped h ->YH child ->YF h child ->Ya h(strlit "msg")msg ->
Ya h(strlit "prep_reservoir")bank ->
Yaw h ->YbM bs tx log bo arr floor ->
YjT h bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n tx) ->
cache_journal_clear h bs arr tx log ->
evaluate(Yj0,h)=(Some(panSem.Return rv),t) ->
process_cache_exit start h bs arr tx msg fence first packet ->
process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros Mh Fr Ev Msg Bank Links Bounds(prior&Live&Floor)Clear Eval Init.
destruct(YdDz h t _ Eval)as(err&Err).
destruct(YdDy h t _ Eval)as(_&EndRun);rewrite(proj2 cleanup_order)in EndRun.
destruct(YaD journal_call YxC h t _ eq_refl EndRun)as(u&Call&Rest).
pose proof(YQ _ _ _ _ Call Mh)as Mu.
assert(Both:process_cache_exit start u bs arr tx msg fence first packet/\YF u child/\locals u=locals h).
{ destruct(YbC _ _ _ _ _ Call Logic.I)as(vs&b&ls&rt&value&z&Args&Look&Body&_& ->).
assert(Fn:FLOOKUP Yi(strlit "state_restore")=Some([(strlit "snap",One)],(Yh guestFn_state_restore,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mh)Fn Look)as ->.
set(en:=set_locals ls(dec_clock h))in*.
split.
- apply(process_exit_frame start z(set_locals(locals h)z)bs arr tx msg fence first packet eq_refl).
refine(restore_process_cache start en z bs pl rows n bo arr tx log buf address msg fence first floor packet value prior
Mh(Yce h en eq_refl Links)Bounds(YIL h en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Live)Floor _ Body _).
{ intros world item Cache Place b len Seg Up Late count i hp r N Lt Slot H Ready No.
exact(Clear world item(YqH en h world item Cache eq_refl eq_refl eq_refl)Place b len Seg Up Late
count i hp r N Lt Slot H(YCO en h hp r eq_refl Ready)No). }
exact(process_exit_frame start h en _ _ _ _ _ _ _ eq_refl Init).
- split;[|reflexivity].
change(YF z child);unfold YF.
rewrite(YbG(strlit "ev")_(Ybx(strlit "ev")9)_ restore_keeps_ev en z _(proj1 Mh)Body).
exact Ev. }
destruct Both as((world&item&owns&bytes&Region&MsgGap&Owned&End&Work&Place&
(hp&Ptr&A&Cap&Low&Ready) &Gap&Apart&Tables) &Evu&Names).
assert(Keys:forall k,List.In k(map strlit["ws";"heap_ptr";"bs";"ts"]) ->FLOOKUP(globals t)k=FLOOKUP(globals u)k).
{ intros k I;pose proof handler_cache_keys_ok as Check;rewrite forallb_forall in Check.
exact(YbG k _(Ybx k 4)YxC(Check k I)u t _(proj1 Mu)Rest). }
assert(Words:forall a,w2n a<scratchStart ->a<>(msg+n2w 48)%w ->memory t a=memory u a).
{ intros a Lo Ne;refine(YeGr u t child msg bank err rv a Mu Fr Evu _ _ _ Lo Ne Rest);
unfold Ya;rewrite Names;assumption. }
pose proof Tables as(top&_&_&_&H&_&_&BT&TF&FM&MF&FH&_).
unfold Yo in H;rewrite Ptr in H;injection H as<-.
assert(Top:Yo t hp)by(unfold Yo;rewrite Keys by(cbn;tauto);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom&_&Byte&_).
assert(Keep:forall a,w2n a+8<=w2n hp ->a<>(msg+n2w 48)%w ->memory t a=memory u a).
{ intros a Bound;apply Words;change(w2n hp<=scratchStart)in Cap;lia. }
assert(Early:forall a,w2n a+8<=w2n bs ->memory t a=memory u a).
{ intros a Limit;apply Keep;[lia|intros ->;rewrite Yq in Limit by(pose proof(w2n_lt hp);lia);lia]. }
exists world,item,owns,bytes.
do 5(split;[assumption|]).
pose proof Ready as(_& (_&Slot) &_&Room&_).
destruct Place as(lo&hi&Min&Forest).
pose proof Forest as(tab&_&_&_&_&Eq&Limit&_).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
split.
- exists lo,hi;split;[exact Min|].
apply(Yrg u t world bs lo hi(Yx item)Forest Eq Room).
intros a L R;apply Early;lia.
- split.
+exists hp;refine(conj Top(conj A(conj Cap(conj Low _)))).
refine(Yis u t hp hp world item Ready(N.le_refl _) (Keys _(or_introl eq_refl))Dom Byte _).
intros b len a Reg Cell;pose proof(YkU u hp world item Low Ready b len Reg)as Fit.
unfold YB in Cell;destruct Reg as[(-> & ->)|Seg];[apply Early;lia|].
apply Keep;[lia|intros ->;rewrite Yq in Cell by(pose proof(w2n_lt hp);lia)].
specialize(MsgGap b len Seg);unfold YU in MsgGap;lia.
+split;[exact Gap|split;[exact Apart|]].
refine(Yhqt u t bs tx msg fence first owns hp hp 48 ltac:(lia)ltac:(lia)ltac:(lia)
Tables Region Ptr Top A(conj(N.le_refl _)Cap)_ Dom Byte Keep).
intros k[-> | ->];apply Keys;cbn;tauto.
Qed.

End ClearArea.
End Qcwi.

Module Qcwj.
Import QfJ QbR QdV Qar.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qcr QZ QaC QgO Qd5 QQ Qab Qbs Qgr Qac QJ QiX QaI QN Qaq Qad Qae.

Open Scope N_scope.

Import Qbj Qbb Qbd Qbt QcF Qdc QaW Qa5 QaR Qb9 QaQ Qfi.

Import QcZV QlD QcTh QayZ QcJ Qct Qes QbNi QcZo QcZm Qme QceY Qar QaA QrX.
Import HostMemory.
Import Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qas QOK QcM Ql7 Qn7 Q3X Qol QhF QNQ QZT QcL.
Import Parameters.


Import QciW QcCd Qb6 QiD.
Definition cache_below(s:S)cut:=
forall world item,YaC s world item ->YbU s cut world item.

Lemma cache_below_seed(s:S)cut:Yo s cut ->cache_below s cut.
Proof.
intros H w i(h&Ptr&_&_&_&Ready).
pose proof(Yc0 s cut h H Ptr)as ->;exact Ready.
Qed.

Lemma packet_lookup(start s t:S)hp top cut bs pl rows n bo arr tx log buf msg fence first packet
(other:word 64->N->Prop):
Yo s hp ->Yo t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yz ->
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
w2n bs<=w2n cut ->w2n cut<=w2n hp ->
(forall a,w2n a+8<=w2n cut ->memory t a=memory s a) ->
Yis8 s t bs tx msg other ->cache_below s cut ->
Y7 s bs tx msg fence first other ->
Ym6 s bs pl rows n bo arr tx log buf msg fence first ->
process_cache_exit start s bs arr tx msg fence first packet ->
cache_below t cut/\Ym6 t bs pl rows n bo arr tx log buf msg fence first/\
process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros H Top Al Grow Dom Byte BG TG W Bound Span Mem Read Below More
(world&item&Gaps&Place&Live&Journal&Group)
(u&q&owns&bytes&Region&MsgGap&Owned&End&Work&Placed&L&Gap&Apart&Tables).
destruct(live_cache_unique s world item u q Live L)as(-> & ->).
pose proof(Below world item Live)as Old.
pose proof(YBS s t cut cut world item Old(N.le_refl _)Dom Byte W(fun a _=>Mem a))as NewCut.
assert(New:YaC t world item).
{ pose proof Live as(_&_&_&_&Low&_).
exists top;exact(conj Top(conj Al(conj(proj2 Grow)(conj Low
(YBS s t cut top world item Old ltac:(lia)Dom Byte W(fun a _=>Mem a)))))). }
assert(P:Ycd t world bs).
{ destruct Place as(lo&hi&Min&Forest).
pose proof Forest as(tab&_&_&_&_&Eq&Limit&_).
destruct Old as(_& (_&Slot) &Size&Room&_).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
exists lo,hi;split;[exact Min|].
apply(Yrg s t world bs lo hi(Yx item)Forest Eq Room).
intros;apply Mem;lia. }
assert(Frame:forall X,Y7 s bs tx msg fence first X ->
Y7 t bs tx msg fence first X).
{ intros X RT.
pose proof(Yid s bs tx msg fence first other X More RT)as Both.
pose proof(YhjS s t bs tx msg fence first other _ hp top Both(fun _ _ O=>or_introl O)
H Read Top Al Grow BG TG Dom Byte)as Next.
exact(Yd0 t bs tx msg fence first _ X(fun _ _ O=>or_intror O)Next). }
split.
- intros w i Actual;destruct(live_cache_unique t world item w i New Actual)as(-> & ->);exact NewCut.
- split.
+exists world,item;exact(conj Gaps(conj P(conj New(conj Journal(Frame _ Group))))).
+exists world,item,owns,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Owned(conj End(conj Work(conj P(conj New(conj Gap(conj Apart(Frame _ Tables)))))))).
Qed.

End ClearArea.
End Qcwj.

Module Qcwk.
Import Qcj QfJ QbR QdV Qar.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qcr QZ QaC QgO Qd5 QQ Qab Qbs Qgr Qac QJ QiX QaI QN Qaq Qad Qae.

Open Scope N_scope.

Import Qbj Qbb Qbd Qbt QcF Qdc QaW Qa5 QaR Qb9 QaQ Qfi.

Import QcZV QlD QcTh QayZ QcJ Qct Qes QbNi QcZo QcZm Qme QceY Qar QaA QrX.
Import HostMemory.
Import Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qas QOK QcM Ql7 Qn7 Q3X Qol QhF QNQ QZT QcL.
Import Parameters.


Import QciW QcCd Qb6 QiD.

Import Qcwj Qchz.

Import Qcjl QXC Qh4 Qan QhQ Qd0 Qcd Q6c QOj Qtm Qm1 Qax Qah QQ Qbw Qag Qbh.

Definition auth_band(start:S) (bs a:word 64):=
w2n a+8<=w2n bs/\w2n YG<=w2n a/\YhA start a/\Ybc start a.

Lemma auth_band_cases(start:S)bs pl bo frame msg tab a:
(Yir pl bo a \/auth_band start bs a) \/Yh6 frame msg tab a ->
(Yir pl bo a \/Yh6 frame msg tab a) \/auth_band start bs a.
Proof. tauto. Qed.

Local Example auth_ws:keeps_key(strlit "ws")Ynj Ycs=true.
Proof. vm_compute;reflexivity. Qed.

Lemma authorization_cache_bound(start after call head u:S)q ls bs arr tx msg fence first packet written:
mapped call ->Yy call=Yy after ->
Yo call written ->YRe call head written ->w2n bs<=w2n written ->
reached Ycs call q u ->
process_cache_exit start after bs arr tx msg fence first packet ->
(forall a,auth_band start bs a ->memory(set_locals ls(dec_clock u))a=memory head a) ->
cache_below(set_locals ls(dec_clock u))written.
Proof.
intros M Eq H(_&_&_&_&Words)Bound Path
(world&item&owner&bytes&_&_&_&_&Work&Place&Live&_)Keep.
assert(G:globals call=globals after)by exact(f_equal snd Eq).
assert(Ptr:Yo after written)by(unfold Yo in*;now rewrite<-G).
refine(Yit3 after _ written world item bs(cache_below_seed _ _ Ptr)Live Place _ _).
- change(FLOOKUP(globals u)(strlit "ws")=FLOOKUP(globals after)(strlit "ws")).
rewrite(proj2(Yak _ _(proj1 decoder_keeps_ws)_ _ _ _(proj1 M)auth_ws Path)),G;reflexivity.
- intros a Lo Hi;rewrite Keep.
+rewrite Words by(left;lia);now rewrite(f_equal fst Eq:memory call=memory after).
+destruct Work as(Front&_& (digits&Hp&Early) &nib&Nib&NibEarly).
split;[exact Hi|split;[lia|split]].
*intros d Hd;unfold Yo in Hp,Hd;rewrite Hp in Hd;injection Hd as<-;lia.
*intros k K;rewrite Nib in K;injection K as<-;lia.
Qed.

End ClearArea.
End Qcwk.

Module Qcwl.
Import QY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QXx Qbw QdP Qag Qab QQ QG Qaf QJ Qao Qaa.
Open Scope N_scope.

Import QNR QgI Qbg QcD QN QT QaV Qbq QaU QcR Qbh Qam.
Local Opaque evaluate Yi guestAst.


Import Qtm QOj.

Import SourceSemantics Parameters.
Import QBw Q8S QbIV QbIU QeH QnK QfH Qjd QF1 QbQ QZ Qad Qae Qbh.

Import QpP Qa2 QMo Q6y.

Import QbKC Qcvc Qchz QcvX Qap QbZ.
Import HostMemory.
Import Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QOK QGO QaR QaI Qbb QaA Qaq Qbj QcCO.
Section LoopRegions.
Context(start head:S) (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet packet_end:word 64)(msg fence first:word 64)(owns:word 64->N->Prop)
(written second:word 64)(watch:word 64->Prop)(ev:word 64)(addresses Ex:word 64->N->Prop).
Local Abbreviation Data:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet packet_end owns ev addresses).
Local Abbreviation bytes:=(w2n packet_end-w2n packet).
Local Definition layout(s:S):=YkT written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns s Ex.

Local Definition Inv(s:S):=layout s/\
(registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns/\Yby s msg) /\
Yig s written second/\forall a,watch a ->memory s a=memory head a.
 
Definition reserved_loop_live u:=Inv u/\Data u.

Theorem reserve_loop(s:S)fresh:
reserved_loop_live s ->Y7 s bs tx msg fence first fresh ->
(YkT written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first fresh s Ex/\
(registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first fresh/\Yby s msg) /\
Yig s written second/\forall a,watch a ->memory s a=memory head a) /\
depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet packet_end fresh ev addresses s.
Proof.
intros(((hp&a0&b0&X&H&A&Cap&Pair&Bound&Pre&Cov&RC&Idx) &
((RT&Cat) &Sep) &Tb&Wt) &_&Rest)New.
split;[split;[|exact(conj(conj(conj New Cat)Sep)(conj Tb Wt))]|exact(conj(conj(conj New Cat)Sep)Rest)].
exists hp,a0,b0,X.
split;[exact H|split;[exact A|split;[exact Cap|split;[exact Pair|split;[exact Bound|split;[exact Pre|split]]]]]].
2:{ exact(conj(Yhj1 s bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns fresh X New RC)Idx). }
intros h' os' fs' ws' H' O' R' W' Group'.
destruct RT as(h&os&fs&ws0&Ptr&_&_&_&_&_&_&_&_&_&O&R&W&Group&_).
unfold Yo in Ptr,H';rewrite Ptr in H';injection H' as<-.
assert(Os:os=os').
{ apply(Yvr s h h bs _ os os' O O');intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))).
- exact(proj1(proj1 Group' q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))). }
assert(Fs:fs=fs').
{ apply(Yvr s h h tx _ fs fs' R R');intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I)))))).
- exact(proj1(proj1 Group' q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I)))))). }
assert(Ws:ws0=ws').
{ apply(Yvr s h h msg _ ws0 ws' W W');intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_intror I)))).
- exact(proj1(proj1 Group' q(in_or_app _ _ _(or_intror I)))). }
subst os' fs' ws'.
exact(Cov h os fs ws0 Ptr O R W Group).
Qed.
Hypothesis owned:owns fence(w2n first-w2n fence).
Hypothesis ordered:w2n written+88<=w2n second.
Hypothesis rec:YH ev.
Hypothesis outside:forall a,watch a ->w2n a+8<=w2n written \/w2n Yz<=w2n a.
Lemma reserved_loop_same s t:mapped s ->Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->
reserved_loop_live s ->reserved_loop_live t.
Proof.
intros M E D B(A&C);split.
- destruct A as(L&Gr&Pair&Words).
pose proof Pair as(h&a&b&Ptr&Al&Max&_).
pose proof(f_equal fst E:memory t=memory s)as Mem;pose proof(f_equal snd E:globals t=globals s)as Gl.
assert(Top:Yo t h)by(unfold Yo;rewrite Gl;exact Ptr).
split;[|split;[exact(Yx6 s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns M Mem Gl D B owned Gr)|split]].
+refine(YOZ written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns s t h h Ex L(proj2 Gr)M Ptr Top Al(conj(N.le_refl _)Max)_ D B _);[intros k _;rewrite Gl;reflexivity|intros c _;rewrite Mem;reflexivity].
+exact(YuD s t written second h h Pair Ptr Top Al ltac:(lia)D B(fun c _ _=>f_equal(fun m=>m c)Mem)ltac:(lia)).
+intros;rewrite Mem;auto.
- refine(depth_data_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet packet_end owns ev addresses s t rec owned M(f_equal snd E)D B _ C).
intros a _ _;exact(f_equal(fun m=>m a)(f_equal fst E:memory t=memory s)).
Qed.
Lemma reserve_forget s:reserved_loop_live s ->
authorization_invariant head bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns written second watch s/\Data s.
Proof.
intros((L&Rest) &Dat);exact(conj(conj(YfqW _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s Ex L)Rest)Dat).
Qed.
End LoopRegions.

End ClearArea.
End Qcwl.

Module Qcwm.
Import Qcjo QY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QXx Qbw QdP Qag Qab QQ QG Qaf QJ Qao Qaa.
Open Scope N_scope.

Import QNR QgI Qbg QcD QN QT QaV Qbq QaU QcR Qbh Qam.
Local Opaque evaluate Yi guestAst.


Import Qtm QOj.

Import SourceSemantics Parameters.
Import QBw Q8S QbIV QbIU QeH QnK QfH Qjd QF1 QbQ QZ Qad Qae Qbh.

Import QpP Qa2 QMo Q6y.

Import QbKC Qcvc Qchz QcvX Qap QbZ.
Import HostMemory.
Import Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section loop.
Context(start head:S) (lower:N)(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet packet_end:word 64)(msg fence first:word 64)(owns:word 64->N->Prop)
(written second:word 64)(watch:word 64->Prop)(ev:word 64).
Local Abbreviation Data:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet packet_end owns ev owns).
Local Abbreviation bytes:=(w2n packet_end-w2n packet).
Local Definition layout(s:S):=YkT written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns s(fun _ _=>False).

Local Abbreviation Inv:=(authorization_invariant head bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns written second watch).
Definition cache_loop_live u:=Inv u/\Data u.
Hypothesis owned:owns fence(w2n first-w2n fence).
Hypothesis ordered:w2n written+88<=w2n second.
Hypothesis rec:YH ev.
Hypothesis outside:forall a,watch a ->w2n a+8<=w2n written \/w2n Yz<=w2n a.
Lemma loop_live_same s t:mapped s ->Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->
cache_loop_live s ->cache_loop_live t.
Proof.
intros M E D B(A&C);split.
- exact(authorization_same_data head bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns written second watch owned ordered s t M E D B A).
- refine(depth_data_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet packet_end owns ev owns s t rec owned M(f_equal snd E)D B _ C).
intros a _ _;exact(f_equal(fun m=>m a)(f_equal fst E:memory t=memory s)).
Qed.
Import QcCE QcCH Q0L QaT QGR.





End loop.

End ClearArea.
End Qcwm.

Module Qcwn.
Import Qcjq Q1L QcCt QcCx QcDZ QcDE QcDF QcDG Qcwk QqP Qcwl Qcjv Qao.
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
Import Qaz Qcc Qcr QeQ QY Qan.
Open Scope N_scope.

Import alignment.
Import Qez Qb1 Qar Qe9 Qh5 Qcj Qb9 Qas QbA Qbb Qmt Qic Qbs QaW Qem Qkp Qes Qcl Qnl QkX Qaq QeR Qad QaI Qyk QaA QaQ Qkk QB1 QlP QNM Qa5 QU Qaa QQ QN QT Qaf QJ QaH QY QaO QbQ QbR Qje QdV Qbj QaR QaC QgO Qdf Qbd Qbt QcF Qdc QmQ Qd7 QiC Qb2w QcJ Qb2y QCR QTd Qab Qac QZa Qb3l QVL QiI Qb3m QFr QEP QiX QsI QdA QbG QZ Qae.
Import panLang.
Import QYg Qbg Qeu QB9 QVj Qag Qbp QZ.

Import QJ5 QiD Qb6 QcM Ql7 Qol QhF Qir QcvW Qn7 Q3X QfJ Qcq Qah QdC QbKu QqP QcL.
Import HostMemory.
Import Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.

Import Qchs QcG9 Qh4 Q1e Qaj Qcd Qd0 Qai QG.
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
Import QGY QG QT QN QU QQ QJ Qaf Qaa Qaj Qau QnS Qca Qa9 Qby Qgx Qbk Qkd QaT QbV Qao Qbv QgG QaL Qfc Qh4 QcR Q30 Qb3J QiD QgZ Qa8 QdI Qam QdW QaR QeH QfH QaA Qaq Qad QfP QbG Qar QZ QY Qab Qb1 Qbs Qaz QgE QcJ QaU Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qbb Qaq Qas QaQ QU Qad QsI Qb9 Qbt Qcj QbA.

Import Qcvc Qcvb Qchz Q30 Qb3J Qa8 Q9B QTd Qa5 Qae QDn Qcvd QS7 QxU Qao Qbq Qcw Qb3f Qci0 Qb3k QaW Qbd QcCP QcCR Qcwm QbKC QMo Qh4 QXC Qap QZ QmS Qb2 QdA Qcve QfP Qb6 QeH QfH.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation base:=(Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).


Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet
(w2n stop-w2n packet)msg fence first R/\Yby s msg).

Variables(head:S) (written second tab:word 64)(Ex:word 64->N->Prop).
Local Abbreviation live:=(reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second
(fun a=>(Yir pl bo a \/auth_band start bs a) \/Yh6 ev msg tab a)ev addresses Ex).
Local Abbreviation Lay:=(fun u=>YkT written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u Ex).
Theorem loop_warm_mark(s t:S)key value ret Kx:
mapped s ->YH ev ->(forall b len,base b len ->owns b len) ->
w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->Yj head msg 152=Word tab ->
Yj head tab 72=Word(n2w 0) ->
Y7 s bs tx msg fence first Kx ->Yb5 20 Kx key ->
Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
live s/\YcU s tx ->live t/\YcU t tx.
Proof.
intros M Fr Sub Pl Bo Link Head Keys(Fit&Cover)T K V Run(((L& (Sc&Ix) &Tb&Wt) &Data) &Rows0).

assert(Slot:Yj s msg 152=Word tab).
{ unfold Yj;rewrite Wt by(right;left;right;left;reflexivity);exact Link. }
assert(Free:Yj s tab 72=Word(n2w 0)).
{ unfold Yj;rewrite Wt by(right;left;right;right;reflexivity);exact Head. }
assert(Step:forall R:word 64->N->Prop,Y7 s bs tx msg fence first R ->
Lay t/\Scan t owns/\Y7 t bs tx msg fence first R/\
(forall b len a,owns b len ->YB b len a ->memory t a=memory s a) /\
(forall a,w2n Yz<=w2n a ->memory t a=memory s a) /\
Yj t tab 72=Word(n2w 0)).
{ intros R RT.
pose proof(Yid s bs tx msg fence first owns _(proj1 Sc)
(Yid s bs tx msg fence first Kx R Keys RT))as Full.
assert(Q:forall x,Ycy key 20 x ->exists b len,(Kx b len \/R b len) /\YB b len x).
{ intros x Hx;destruct(Cover x Hx)as(b&len&O&C);exists b,len;auto. }
destruct(YitB s t written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns _ tab key value ret M L Ix Full Sub Slot Free Fit Q T K V Run)as(Lt&St&New&Keep&High&Warm).
split;[exact Lt|split;[exact St|split;[exact(Yd0 t bs tx msg fence first _ R(fun b len O=>or_intror(or_intror O))New)|]]].
split;[intros b len a O;exact(Keep b len a(or_introl O))|exact(conj High Warm)]. }
split.
2:{ destruct(Step owns(proj1 Sc))as(_&_&_&Keep&_).
refine(Yit6 s t bs tx msg fence first owns None(Build_record_table 152 20 24 4)tab key value ret(proj1 Sc)ltac:(now left)I Slot M T K V Run Rows0 _).
intros j J;unfold Yj;apply(Keep tx 72);[apply Sub;left;left;right;auto|].
pose proof(proj1 Sc)as(h&_&_&_&_&_&_&_&Tx&Fm&Mf&End&_).
unfold YB;rewrite Yq by(pose proof(w2n_lt h);lia);lia. }
split.
- destruct(Step owns(proj1 Sc))as(Lt&St&_&Keep&High&Warm).
split;[exact Lt|split;[exact St|split;[exact(YhkE t written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns Lt)|]]].
pose proof(proj1 Sc)as(h&os&fs&wm&Ptr&A&Max&Bt&Tf&Fm&Mf&First&_&_&_&_&Bind&Gr&_).
pose proof(w2n_lt h)as HL.
assert(Mw:forall j,j<=168 ->memory t(msg+n2w j)%w=memory s(msg+n2w j)%w).
{ intros j Hj;apply(Keep fence(w2n first-w2n fence));[apply Sub;left;right;auto|].
unfold YB;rewrite Yq by lia;lia. }
intros a W;rewrite<-(Wt a W).
destruct(auth_band_cases start bs pl bo ev msg tab a W)as[Wold|(EndA&SpA&DigA&NibA)];clear W;[rename Wold into W|].
2:{ apply(Keep(n2w 88)(w2n bs+80-88));[apply Sub;left;apply Yka|].
unfold YB;change(w2n(n2w 88:word 64))with 88;change(2701132496<=w2n a)in SpA;lia. }
destruct W as[[Early|C]|[[->|[->| ->]]|[->| ->]]].
+destruct(YA2 bs pl rows n log bo arr(BuilderKeyBuffer buf)tx a ltac:(lia)ltac:(lia)Early)as(b&len&O&C).
apply(Keep b len a);[apply Sub;left;left;left;exact O|exact C].
+apply(Keep bo 72 a);[apply Sub;left;left;left;right;right;right;left;left;right;left;auto|exact C].
+apply High;destruct Fr as(Lo&Hi&_);change(2952790016<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi.
change(w2n Yz)with 2952790016;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+apply Mw;lia.
+exact(eq_trans Warm(eq_sym Free)).
+apply Mw;lia.
+apply Mw;lia.
- refine(mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s t None(Build_record_table 152 20 24 4)tab key value ret M Fr Sub ltac:(now left)I Slot T K V Run _ Data).
intros R _((RT&_) &_);destruct(Step R RT)as(_& ((_&Cat) &Sep) &New&_);exact(conj(conj New Cat)Sep).
Qed.
End Storage.

End ClearArea.
End Qcwn.

Module Qcwo.
Import Qcjq Q1L QcCt QcCx QcDZ QcDE QcDF QcDG Qcwk QqP Qcwl Qao.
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
Import Qaz Qcc Qcr QeQ QY Qan.
Open Scope N_scope.

Import alignment.
Import Qez Qb1 Qar Qe9 Qh5 Qcj Qb9 Qas QbA Qbb Qmt Qic Qbs QaW Qem Qkp Qes Qcl Qnl QkX Qaq QeR Qad QaI Qyk QaA QaQ Qkk QB1 QlP QNM Qa5 QU Qaa QQ QN QT Qaf QJ QaH QY QaO QbQ QbR Qje QdV Qbj QaR QaC QgO Qdf Qbd Qbt QcF Qdc QmQ Qd7 QiC Qb2w QcJ Qb2y QCR QTd Qab Qac QZa Qb3l QVL QiI Qb3m QFr QEP QiX QsI QdA QbG QZ Qae.
Import panLang.
Import QYg Qbg Qeu QB9 QVj Qag Qbp QZ.

Import QJ5 QiD Qb6 QcM Ql7 Qol QhF Qir QcvW Qn7 Q3X QfJ Qcq Qah QdC QbKu QqP QcL.
Import HostMemory.
Import Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.

Import Qchs QcG9 Qh4 Q1e Qaj Qcd Qd0 Qai QG.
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
Import QGY QG QT QN QU QQ QJ Qaf Qaa Qaj Qau QnS Qca Qa9 Qby Qgx Qbk Qkd QaT QbV Qao Qbv QgG QaL Qfc Qh4 QcR Q30 Qb3J QiD QgZ Qa8 QdI Qam QdW QaR QeH QfH QaA Qaq Qad QfP QbG Qar QZ QY Qab Qb1 Qbs Qaz QgE QcJ QaU Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qbb Qaq Qas QaQ QU Qad QsI Qb9 Qbt Qcj QbA.

Import Qcvc Qcvb Qchz Q30 Qb3J Qa8 Q9B QTd Qa5 Qae QDn Qcvd QS7 QxU Qao Qbq Qcw Qb3f Qci0 Qb3k QaW Qbd QcCP QcCR Qcwm QbKC QMo Qh4 QXC Qap QZ QmS Qb2 QdA Qcve QfP Qb6 QeH QfH.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).


Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet
(w2n stop-w2n packet)msg fence first R/\Yby s msg).

Variables(head:S) (written second tab:word 64)(Ex:word 64->N->Prop).
Local Abbreviation live:=(reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second
(fun a=>(Yir pl bo a \/auth_band start bs a) \/Yh6 ev msg tab a)ev addresses Ex).
Local Abbreviation Lay:=(fun u=>YkT written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u Ex).
Theorem loop_read_mark(s t:S) (block:bool)row dst key value ret Kx:
mapped s ->YH ev ->(forall b len,base b len ->owns b len) ->
w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->Yj head msg 152=Word tab ->
List.In row(YzU(Some block)) ->
(if block then True else List.In(record_offset row)[8;24;40;56]) ->
Yj s(YJ3(Some block)bs tx msg)(record_offset row)=Word dst ->
Y7 s bs tx msg fence first Kx ->Yb5(record_key_size row)Kx key ->
Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
live s/\YcU s tx ->live t/\YcU t tx.
Proof.
intros M Fr Sub Pl Bo Link Member Off Slot Keys(Fit&Cover)T K V Run(((L& (Sc&Ix) &Tb&Wt) &Data) &Rows0).
assert(Step:forall R:word 64->N->Prop,Y7 s bs tx msg fence first R ->
Lay t/\Scan t owns/\Y7 t bs tx msg fence first R/\
(forall b len a,owns b len ->YB b len a ->memory t a=memory s a) /\
(forall a,w2n Yz<=w2n a ->memory t a=memory s a) /\
(forall h r,Yo s h ->Ybe s h r ->Yj s msg 152=Word(Yx r) ->
forall b len a,YZ r b len ->YB b len a ->memory t a=memory s a)).
{ intros R RT.
pose proof(Yid s bs tx msg fence first owns _(proj1 Sc)
(Yid s bs tx msg fence first Kx R Keys RT))as Full.
assert(Q:forall x,Ycy key(record_key_size row)x ->exists b len,(Kx b len \/R b len) /\YB b len x).
{ intros x Hx;destruct(Cover x Hx)as(b&len&O&C);exists b,len;auto. }
destruct block.
- destruct(YhkD s t written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns _ row dst key value ret M L Ix Full Sub Member Slot Fit Q T K V Run)as(Lt&St&New&Keep&High&Warm&_).
split;[exact Lt|split;[exact St|split;[exact(Yd0 t bs tx msg fence first _ R(fun b len O=>or_intror(or_intror O))New)|]]].
split;[intros b len a O;exact(Keep b len a(or_introl O))|split;[exact High|intros h r H Rr;exact(Warm h r 152 H Rr(or_introl eq_refl))]].
- destruct(YhkB s t written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns _ row dst key value ret M L Ix Full Sub Member Off Slot Fit Q T K V Run)as(Lt&St&New&Keep&High&Warm&_).
split;[exact Lt|split;[exact St|split;[exact(Yd0 t bs tx msg fence first _ R(fun b len O=>or_intror(or_intror O))New)|]]].
split;[intros b len a O;exact(Keep b len a(or_introl O))|split;[exact High|intros h r H Rr;exact(Warm h r 152 H Rr(or_introl eq_refl))]]. }
split.
2:{ destruct(Step owns(proj1 Sc))as(_&_&_&Keep&_).
refine(Yit6 s t bs tx msg fence first owns(Some block)row dst key value ret(proj1 Sc)Member Off Slot M T K V Run Rows0 _).
intros j J;unfold Yj;apply(Keep tx 72);[apply Sub;left;left;right;auto|].
pose proof(proj1 Sc)as(h&_&_&_&_&_&_&_&Tx&Fm&Mf&End&_).
unfold YB;rewrite Yq by(pose proof(w2n_lt h);lia);lia. }
split.
- destruct(Step owns(proj1 Sc))as(Lt&St&_&Keep&High&Warm).
split;[exact Lt|split;[exact St|split;[exact(YhkE t written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns Lt)|]]].
pose proof(proj1 Sc)as(h&os&fs&wm&Ptr&A&Max&Bt&Tf&Fm&Mf&First&_&_&_&_&Bind&Gr&_).
pose proof(w2n_lt h)as HL.
assert(Mw:forall j,j<=168 ->memory t(msg+n2w j)%w=memory s(msg+n2w j)%w).
{ intros j Hj;apply(Keep fence(w2n first-w2n fence));[apply Sub;left;right;auto|].
unfold YB;rewrite Yq by lia;lia. }
intros a W;rewrite<-(Wt a W).
destruct(auth_band_cases start bs pl bo ev msg tab a W)as[Wold|(EndA&SpA&DigA&NibA)];clear W;[rename Wold into W|].
2:{ apply(Keep(n2w 88)(w2n bs+80-88));[apply Sub;left;apply Yka|].
unfold YB;change(w2n(n2w 88:word 64))with 88;change(2701132496<=w2n a)in SpA;lia. }
destruct W as[[Early|C]|[[->|[->| ->]]|[->| ->]]].
+destruct(YA2 bs pl rows n log bo arr(BuilderKeyBuffer buf)tx a ltac:(lia)ltac:(lia)Early)as(b&len&O&C).
apply(Keep b len a);[apply Sub;left;left;left;exact O|exact C].
+apply(Keep bo 72 a);[apply Sub;left;left;left;right;right;right;left;left;right;left;auto|exact C].
+apply High;destruct Fr as(Lo&Hi&_);change(2952790016<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi.
change(w2n Yz)with 2952790016;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+apply Mw;lia.
+inversion Bind as[|a r rest tail Row _];subst wm.
destruct Row as((_&Sl) &_);change(Yj s msg 152=Word(Yx r))in Sl.
assert(E:tab=Yx r).
{ unfold Yj in Sl,Link;rewrite Wt in Sl by(right;left;right;left;reflexivity);rewrite Link in Sl;injection Sl;auto. }
subst tab.
assert(I:List.In r((os++fs)++r::tail))by(apply in_or_app;right;left;auto).
pose proof(proj1(proj1 Gr r I))as Ready.
assert(Seg:YZ r(Yx r)88)by(left;auto).
pose proof(YPB s h r _ _ Ready Seg).
apply(Warm h r Ptr Ready Sl _ _ _ Seg);unfold YB;rewrite Yq by lia;lia.
+apply Mw;lia.
+apply Mw;lia.
- eapply(mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s t(Some block)row dst key value ret M Fr Sub Member);[|exact Slot|exact T|exact K|exact V|exact Run| |exact Data].
+destruct block;[exact I|];split;[|intros ->;change(List.In 16[8;24;40;56])in Off];simpl in Off;lia.
+intros R _((RT&_) &_);destruct(Step R RT)as(_& ((_&Cat) &Sep) &New&_);exact(conj(conj New Cat)Sep).
Qed.
End Storage.

End ClearArea.
End Qcwo.

Module Qcwp.
Import Qcjq Q1L QcCt QcCx QcDZ QcDE QcDF QcDG Qcwk QqP Qcwl Qcwn Qao.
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
Import Qaz Qcc Qcr QeQ QY Qan.
Open Scope N_scope.

Import alignment.
Import Qez Qb1 Qar Qe9 Qh5 Qcj Qb9 Qas QbA Qbb Qmt Qic Qbs QaW Qem Qkp Qes Qcl Qnl QkX Qaq QeR Qad QaI Qyk QaA QaQ Qkk QB1 QlP QNM Qa5 QU Qaa QQ QN QT Qaf QJ QaH QY QaO QbQ QbR Qje QdV Qbj QaR QaC QgO Qdf Qbd Qbt QcF Qdc QmQ Qd7 QiC Qb2w QcJ Qb2y QCR QTd Qab Qac QZa Qb3l QVL QiI Qb3m QFr QEP QiX QsI QdA QbG QZ Qae.
Import panLang.
Import QYg Qbg Qeu QB9 QVj Qag Qbp QZ.

Import QJ5 QiD Qb6 QcM Ql7 Qol QhF Qir QcvW Qn7 Q3X QfJ Qcq Qah QdC QbKu QqP QcL.
Import HostMemory.
Import Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.

Import Qchs QcG9 Qh4 Q1e Qaj Qcd Qd0 Qai QG.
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
Import QGY QG QT QN QU QQ QJ Qaf Qaa Qaj Qau QnS Qca Qa9 Qby Qgx Qbk Qkd QaT QbV Qao Qbv QgG QaL Qfc Qh4 QcR Q30 Qb3J QiD QgZ Qa8 QdI Qam QdW QaR QeH QfH QaA Qaq Qad QfP QbG Qar QZ QY Qab Qb1 Qbs Qaz QgE QcJ QaU Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qbb Qaq Qas QaQ QU Qad QsI Qb9 Qbt Qcj QbA.

Import Qcvc Qcvb Qchz Q30 Qb3J Qa8 Q9B QTd Qa5 Qae QDn Qcvd QS7 QxU Qao Qbq Qcw Qb3f Qci0 Qb3k QaW Qbd QcCP QcCR Qcwm QbKC QMo Qh4 QXC Qap QZ QmS Qb2 QdA Qcve QfP Qb6 QeH QfH.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QGY QG QT QN QU QQ QJ Qaf Qaa Qaj Qau QnS Qca Qa9 Qby Qgx Qbk Qkd QaT QbV Qao Qbv QgG QaL Qfc Qh4 QcR Q30 Qb3J QiD QgZ Qa8 QdI Qam QdW QaR QeH QfH QaA Qaq Qad QfP QbG Qar QZ QY Qab Qb1 Qbs Qaz QgE QcJ QaU Qae.

Import QbJq Qc6 Qgj QxU Qah Qcwo.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).


Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet
(w2n stop-w2n packet)msg fence first R/\Yby s msg).

Variables(head:S) (written second tab:word 64)(Ex:word 64->N->Prop).
Local Abbreviation live:=(reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second
(fun a=>(Yir pl bo a \/auth_band start bs a) \/Yh6 ev msg tab a)ev addresses Ex).

Theorem loop_mark_site(x z:S)field body ls rt r:
(forall b len,base b len ->owns b len) ->YH ev ->
w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->Yj head msg 152=Word tab ->
Yj head tab 72=Word(n2w 0) ->Yj head ev 168=Word tab ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->
mapped start ->reached QG.entry_call start(Yku field)x ->
FLOOKUP(globals x)sk_key=Some(ValWord(YE bs)) ->
QJ.entry_call x(strlit "htab_set")(Ym2 field)body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yaf r ->live call/\YcU call tx ->
(match field with
|transaction_code=>True
|_=>exists key Kx,Ya x(strlit "addr")key/\Y7 call bs tx msg fence first Kx/\Yb5 20 Kx key
end) ->live z/\YcU z tx.
Proof.
intros Sub Rec Pl Bo Link FreeChild TabChild Ev M At Sk En call Eval Flow Seed Hint.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YcF x z(strlit "htab_set") (Ym2 field)body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)En Eval Flow)as[v ->].
pose proof(proj1(proj1(proj1(proj2(proj1 Seed)))))as RT.
pose proof RT as(h&os&fs&ws0&Ptr&Al&Max&Bl&Tr&FenceStart&Fit&End&Bs&Ts&Block&Tx&Warm&Group&Unique&Bounds).
destruct(Yz6 x field body ls rt(proj1 Mx)En)as(-> &holder&dst&actual&Fields&Actual).
destruct field;destruct Fields as(Hg&Dom&Slot&Dst&Key&Val).
- change(FLOOKUP(globals call)(strlit "bs")=Some(ValWord holder))in Hg;rewrite Bs in Hg;injection Hg as<-.
destruct Hint as(key&Kx&Name&R&Q).
change(Ya x(strlit "addr")actual)in Actual;unfold Ya in Actual,Name;rewrite Name in Actual;injection Actual as<-.
exact(loop_read_mark start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses head written second tab Ex
call z true YaF dst key(n2w 1)v Kx Mx Rec Sub Pl Bo Link ltac:(apply in_or_app;right;now left)I Slot R Q Dst Key Val Eval Seed).
- change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as<-.
destruct Hint as(key&Kx&Name&R&Q).
change(Ya x(strlit "addr")actual)in Actual;unfold Ya in Actual,Name;rewrite Name in Actual;injection Actual as<-.
exact(loop_read_mark start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses head written second tab Ex
call z false(Build_record_table 8 20 24 32)dst key(n2w 1)v Kx Mx Rec Sub Pl Bo Link ltac:(now left)ltac:(now left)Slot R Q Dst Key Val Eval Seed).
- set(key:=YE bs).
assert(OwnKey:owns key 64)by(apply Sub;left;left;apply active_key_region).
assert(Size:w2n key+64<=dimword 64)by(pose proof(Bounds key 64 OwnKey);pose proof(w2n_lt h);lia).
pose proof(Yfpb start x key(proj1 M)At Sk ltac:(lia))as K.
change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as<-.
change(Ya x(strlit "k")actual)in Actual;unfold Ya in Actual,K;rewrite K in Actual;injection Actual as<-.
refine(loop_read_mark start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses head written second tab Ex
call z false(Build_record_table 40 52 56 8)dst key(n2w 1)v owns Mx Rec Sub Pl Bo Link
ltac:(unfold YzU,tx_rows;cbn[List.In];tauto)ltac:(right;right;left;reflexivity)Slot RT _ Dst Key Val Eval Seed).
split;[change(w2n key+52<=dimword 64);lia|].
intros a(j&J& ->);exists key,64;split;[exact OwnKey|].
change(j<52)in J;unfold YB;rewrite(Yns key 52 j ltac:(lia)J).
assert(A:aligned 3 key)by(apply aligned_align);apply aligned_w2n in A;change(w2n key mod 8=0)in A.
pose proof(N.div_mod(w2n key)8 ltac:(discriminate));lia.
- change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord holder))in Hg;rewrite Ev in Hg;injection Hg as<-.
destruct Hint as(key&Kx&Name&R&Q).
change(Ya x(strlit "addr")actual)in Actual;unfold Ya in Actual,Name;rewrite Name in Actual;injection Actual as<-.
assert(SlotHead:Yj call ev 168=Word tab).
{ unfold Yj;rewrite(proj2(proj2(proj2(proj1(proj1 Seed)))))by(right;left;left;reflexivity);exact TabChild. }
change(Yj call ev 168=Word dst)in Slot;rewrite SlotHead in Slot;injection Slot as<-.
exact(loop_warm_mark start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses head written second tab Ex
call z key(n2w 1)v Kx Mx Rec Sub Pl Bo Link FreeChild R Q Dst Key Val Eval Seed).
Qed.
End Storage.

End ClearArea.
End Qcwp.

Module Qcwq.
Import Qcwp QcjV QHL QMP Qb6 QcwV Qci0 Qcjq Q1L QcCt QcCx QcDZ QcDE QcDF QcDG Qcwk QqP Qcwl Qcwn Qao.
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
Import Qaz Qcc Qcr QeQ QY Qan.
Open Scope N_scope.

Import alignment.
Import Qez Qb1 Qar Qe9 Qh5 Qcj Qb9 Qas QbA Qbb Qmt Qic Qbs QaW Qem Qkp Qes Qcl Qnl QkX Qaq QeR Qad QaI Qyk QaA QaQ Qkk QB1 QlP QNM Qa5 QU Qaa QQ QN QT Qaf QJ QaH QY QaO QbQ QbR Qje QdV Qbj QaR QaC QgO Qdf Qbd Qbt QcF Qdc QmQ Qd7 QiC Qb2w QcJ Qb2y QCR QTd Qab Qac QZa Qb3l QVL QiI Qb3m QFr QEP QiX QsI QdA QbG QZ Qae.
Import panLang.
Import QYg Qbg Qeu QB9 QVj Qag Qbp QZ.

Import QJ5 QiD Qb6 QcM Ql7 Qol QhF Qir QcvW Qn7 Q3X QfJ Qcq Qah QdC QbKu QqP QcL.
Import HostMemory.
Import Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.

Import Qchs QcG9 Qh4 Q1e Qaj Qcd Qd0 Qai QG.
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
Import QGY QG QT QN QU QQ QJ Qaf Qaa Qaj Qau QnS Qca Qa9 Qby Qgx Qbk Qkd QaT QbV Qao Qbv QgG QaL Qfc Qh4 QcR Q30 Qb3J QiD QgZ Qa8 QdI Qam QdW QaR QeH QfH QaA Qaq Qad QfP QbG Qar QZ QY Qab Qb1 Qbs Qaz QgE QcJ QaU Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qbb Qaq Qas QaQ QU Qad QsI Qb9 Qbt Qcj QbA.

Import Qcvc Qcvb Qchz Q30 Qb3J Qa8 Q9B QTd Qa5 Qae QDn Qcvd QS7 QxU Qao Qbq Qcw Qb3f Qci0 Qb3k QaW Qbd QcCP QcCR Qcwm QbKC QMo Qh4 QXC Qap QZ QmS Qb2 QdA Qcve QfP Qb6 QeH QfH.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QGY QG QT QN QU QQ QJ Qaf Qaa Qaj Qau QnS Qca Qa9 Qby Qgx Qbk Qkd QaT QbV Qao Qbv QgG QaL Qfc Qh4 QcR Q30 Qb3J QiD QgZ Qa8 QdI Qam QdW QaR QeH QfH QaA Qaq Qad QfP QbG Qar QZ QY Qab Qb1 Qbs Qaz QgE QcJ QaU Qae.

Import QbJq Qc6 Qgj QxU Qah Qcwo.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).


Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet
(w2n stop-w2n packet)msg fence first R/\Yby s msg).

Variables(head:S) (written second tab:word 64)(Ex:word 64->N->Prop).
Local Abbreviation live:=(reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second
(fun a=>(Yir pl bo a \/auth_band start bs a) \/Yh6 ev msg tab a)ev addresses Ex).

Theorem journal_loop_mark_site(x z:S)field body ls rt r:
(forall b len,base b len ->owns b len) ->YH ev ->
w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->Yj head msg 152=Word tab ->
Yj head tab 72=Word(n2w 0) ->Yj head ev 168=Word tab ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->
mapped start ->reached QG.entry_call start(Yku field)x ->
FLOOKUP(globals x)sk_key=Some(ValWord(YE bs)) ->
QJ.entry_call x(strlit "htab_set")(Ym2 field)body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yaf r ->(live call/\YcU call tx) ->Yeg tx log call ->Yo3 call tx fence ->
(match field with
|transaction_code=>True
|_=>exists key Kx,Ya x(strlit "addr")key/\Y7 call bs tx msg fence first Kx/\Yb5 20 Kx key
end) ->(live z/\YcU z tx) /\Yeg tx log z/\Yo3 z tx fence.
Proof.
intros Sub Rec Pl Bo Link FreeChild TabChild Ev M At Sk En call Eval Flow Seed Fee St Hint.
split;[exact(loop_mark_site start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses head written second tab Ex
x z field body ls rt r Sub Rec Pl Bo Link FreeChild TabChild Ev M At Sk En Eval Flow Seed Hint)|].
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YcF x z(strlit "htab_set") (Ym2 field)body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)En Eval Flow)as[v ->].
pose proof(proj1(proj1(proj1(proj2(proj1 Seed)))))as RT.
pose proof RT as(h&os&fs&ws0&Ptr&Al&Max&Bl&Tr&FenceStart&Fit&End&Bs&Ts&Block&Tx&Warm&Group&Unique&Bounds).
destruct(Yz6 x field body ls rt(proj1 Mx)En)as(-> &holder&dst&actual&Fields&Actual).
assert(Apply:forall side row Kx,
List.In row(YzU side) ->
(match side with Some false=>List.In(record_offset row)[8;24;40;56]|_=>True end) ->
Yj call(YJ3 side bs tx msg)(record_offset row)=Word dst ->
Y7 call bs tx msg fence first Kx ->
(match side with Some block=> (block=true ->row=YaF) /\Yb5(record_key_size row)Kx actual|None=>True end) ->
Ya call(strlit "t")dst ->Ya call(strlit "key")actual ->Ya call(strlit "value")(n2w 1) ->
Yeg tx log z/\Yo3 z tx fence).
{ intros side row Kx Member Diff Slot Extra Query D K V.
refine(mark_fee_links call z bs tx msg fence first _ log side row dst actual(n2w 1)v
(Yid call bs tx msg fence first owns Kx RT Extra)Member Diff Slot Mx D K V Eval
_ _ _ _ _ Fee St).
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
exact(Apply(Some true)YaF Kx ltac:(apply in_or_app;right;now left)I Slot R
(conj(fun _=>eq_refl)Q)Dst Key Val).
- change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as<-.
destruct Hint as(key&Kx&Name&R&Q).
change(Ya x(strlit "addr")actual)in Actual;unfold Ya in Actual,Name;rewrite Name in Actual;injection Actual as<-.
exact(Apply(Some false) (Build_record_table 8 20 24 32)Kx ltac:(now left)ltac:(now left)Slot R
ltac:(split;[discriminate|exact Q])Dst Key Val).
- set(key:=YE bs).
assert(OwnKey:owns key 64)by(apply Sub;left;left;apply active_key_region).
assert(Size:w2n key+64<=dimword 64)by(pose proof(Bounds key 64 OwnKey);pose proof(w2n_lt h);lia).
pose proof(Yfpb start x key(proj1 M)At Sk ltac:(lia))as K.
change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as<-.
change(Ya x(strlit "k")actual)in Actual;unfold Ya in Actual,K;rewrite K in Actual;injection Actual as<-.
refine(Apply(Some false) (Build_record_table 40 52 56 8)owns
ltac:(unfold YzU,tx_rows;cbn[List.In];tauto)ltac:(right;right;left;reflexivity)Slot RT _ Dst Key Val).
split;[discriminate|].
split;[change(w2n key+52<=dimword 64);lia|].
intros a(j&J& ->);exists key,64;split;[exact OwnKey|].
change(j<52)in J;unfold YB;rewrite(Yns key 52 j ltac:(lia)J).
assert(A:aligned 3 key)by(apply aligned_align);apply aligned_w2n in A;change(w2n key mod 8=0)in A.
pose proof(N.div_mod(w2n key)8 ltac:(discriminate));lia.
- change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord holder))in Hg;rewrite Ev in Hg;injection Hg as<-.
destruct Hint as(key&Kx&Name&R&Q).
change(Ya x(strlit "addr")actual)in Actual;unfold Ya in Actual,Name;rewrite Name in Actual;injection Actual as<-.
assert(SlotHead:Yj call ev 168=Word tab).
{ unfold Yj;rewrite(proj2(proj2(proj2(proj1(proj1 Seed)))))by(right;left;left;reflexivity);exact TabChild. }
change(Yj call ev 168=Word dst)in Slot;rewrite SlotHead in Slot;injection Slot as<-.
refine(Apply None(Build_record_table 152 20 24 4)Kx ltac:(now left)I _ R I Dst Key Val).
change(Yj call msg 152=Word tab);unfold Yj.
rewrite(proj2(proj2(proj2(proj1(proj1 Seed)))))by(right;left;right;left;reflexivity);exact Link.
Qed.
End Storage.

End ClearArea.
End Qcwq.

Module Qcwr.
Import QHL QMP QSt Qcwh QaC QkU Qaz Qcjq Q1L QcCt QcCx QcDZ Qci QXx Qbw QgI QcD Qcwl.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QGY QaU Qav Qa5u QaAc QaEx Qkw Qwe QqE Qaw QJ QQ QdP QaR Qh4 QfP Qaq QnK QeH QfH Qae Qad QbA Qbb QZ QU QbX Qab Qaj QN QT QQv.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qrq Q8Q Qbg Qag Qac QNR Qao QaV Qa3 Qah ProtectedGlobal Qb3e Qxo QaM QdW Qb0F Qam.
Import Qcw Qbq Qgj QxU.

Import QS7 Qb3f Qcvc QcCM Qchz QcvX QG Qap QY QZ Qbh QcR Qaa.
Import HostMemory.
Import Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example empty_ws:call_global_check(strlit "ws")(preserves_key(strlit "ws")5)(Yh guestFn_acct_empty)=true.
Proof. vm_compute;reflexivity. Qed.
Import Qcwm QBw QbKC Q6y QUE QMo.
Definition loop_readers:=map strlit["warm_address";"validate_authorization_checks";"account_exists";"get_pre_state_account";"get_code"].
Local Example Ya53:forallb(phrase_tree_check Ys9 account_leaf 9)loop_readers=true.
Proof. vm_compute;reflexivity. Qed.

Definition loop_rollback(bs tx log fence:word 64)(u:S):=
w2n bs+80<=w2n(YE bs) /\w2n(YE bs)+64<=w2n log/\w2n log+YJ<=w2n tx/\
Yeg tx log u/\Yo3 u tx fence.
Local Example empty_count:call_global_check journal_key(preserves_key journal_key 5)(Yh guestFn_acct_empty)=true.
Proof. vm_compute;reflexivity. Qed.

Section Dispatch.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (head:S) (written second:word 64) (watch:word 64->Prop) (addresses Ex:word 64->N->Prop).


Local Abbreviation P:=(fun u=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second watch ev addresses Ex u/\YcU u tx).

Local Abbreviation Track:=(loop_rollback bs tx log fence).
Definition loop_read_sites(body:prog 64)(call:S):=
(forall u o t,reached body call after_block_read u ->evaluate(after_block_read,u)=(o,t) ->
YaW o ->lower<=clock t ->P u ->P t/\(Track u ->Track t)) /\
(forall q g xs u p loc sh o t,Yeqs q g ->g<>strlit "acct_empty" ->
reached body call q u ->YN q g xs ->QJ.entry_call u g xs p loc sh ->
let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(o,t) ->Yaf o ->lower<=clock t ->P sub ->P t/\(Track sub ->Track t)).

Local Definition reader_plan(b:prog 64):=YeR(fun q=>Ys9 q||Ylh q) (phrase_tree_check Ys9 account_leaf 8)b.
Lemma getter_plan:reader_plan(Yh guestFn_get_account)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem loop_read_body input ctxt s0 k(call z:S)body r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
mapped call ->reader_plan body=true ->w2n written+88<=w2n second ->
(forall a,watch a ->w2n a+8<=w2n written \/w2n Yz<=w2n a) ->
evaluate(body,call)=(r,z) ->Yaf r ->lower<=clock z ->
reached QG.entry_call start body call ->YH ev ->owns fence(w2n first-w2n fence) ->
P call ->loop_read_sites body call ->P z/\(Track call ->Track z).
Proof.
intros D Init M Pass Order Outside Eval Flow Cut Root Rec Region Initial(Witness&Calls).
set(Live:=fun s=>P s/\(Track call ->Track s)).
assert(Same:forall s t,mapped s ->Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->Live s ->Live t).
{ intros s t Ms E Dm Bm((Init0&Rows0) &Trk);split.
2:{ intros First;destruct(Trk First)as(A&B&L&Fee&St).
refine(conj A(conj B(conj L _))).
exact(same_journal bs msg tx log fence first owns L s t(proj1(proj1(proj1(proj2 Init0))))Region E Dm Bm Fee St). }
split;[|exact(YA7 s t tx Rows0(f_equal fst E)(f_equal snd E)Dm Bm)].
exact(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second watch ev addresses Ex Region Order Rec s t Ms E Dm Bm Init0). }

assert(Atom:forall q u o v,Ys9 q=true ->reached body call q u ->evaluate(q,u)=(o,v) ->YaW o ->lower<=clock v ->Live u ->Live v).
{ intros a u o t A At Run Out Time Prior;apply orb_true_iff in A as[A|A].
+apply Y0r in A;subst a;destruct(Witness u o t At Run Out Time(proj1 Prior))as(Post&TrackW);exact(conj Post(fun I=>TrackW(proj2 Prior I))).
+destruct(Y9h a A)as[tab ->].
destruct(YQe tab u t o(proj1(path_mapped _ _ _ _(M:mapped call)At))Run Out)as(b&ll&rs&v&fin&En&SetRun& ->).
pose proof(path_mapped _ _ _ _(M:mapped call)At)as Mu.
refine(Same fin(set_locals(locals u)fin) (YQ _ _ _ _ SetRun Mu)eq_refl eq_refl eq_refl _).
destruct(Calls(Yku tab)(strlit "htab_set")(Ym2 tab)u b ll rs _ fin
(or_intror(conj eq_refl(ex_intro _ tab eq_refl)))ltac:(discriminate)At(conj eq_refl eq_refl)En SetRun I Time
(proj1(Same u(set_locals ll(dec_clock u))Mu eq_refl eq_refl eq_refl Prior)))as(Post&Transfer).
exact(conj Post(fun I=>Transfer(proj2(Same u(set_locals ll(dec_clock u))Mu eq_refl eq_refl eq_refl Prior)I))).
}
assert(Terminal:forall q g xs u child ll sh o t,account_leaf g=true ->reached body call q u ->YN q g xs ->
QJ.entry_call u g xs child ll sh ->let sub:=set_locals ll(dec_clock u)in
evaluate(child,sub)=(o,t) ->Yaf o ->lower<=clock t ->Live sub ->Live t).
{ intros q g xs u p loc sh o t Good At H En sub Run Out Time Prior.
destruct(decide(g=strlit "acct_empty"))as[->|Other];[|destruct(Calls q g xs u p loc sh o t(or_introl Good)Other At H En Run Out Time(proj1 Prior))as(Post&Continue);exact(conj Post(fun I=>Continue(proj2 Prior I)))].
pose proof(path_mapped _ _ _ _(M:mapped call)At)as Mu.
pose proof(Yn _ _ _ _ _ _ Root(YbK body call q u _ xs p loc sh At H En))as Reach.
destruct Prior as(Prior&Track0).
destruct Prior as(((Lay&_&Pair&Words) & (Gr&Ix) & (Cold&Cache) &Fields) &Rows0).
destruct(YcF u t(strlit "acct_empty")xs p loc sh o(proj1 Mu)ltac:(vm_compute;reflexivity)En Run Out)as[v ->].
assert(Fn:FLOOKUP Yi(strlit "acct_empty")=Some([],(Yh guestFn_acct_empty,One)))by(vm_compute;reflexivity).
destruct En as(vs&Args&Look&Tick);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mu)Fn Look)as ->.
pose proof(proj1 Gr)as(h&old&fresh&warm&Ptr&Al&Max&_).
destruct(Y0S(w2n h)sub t _ Mu(ex_intro _ h(conj Ptr(conj(N.le_refl _)Max)))Run I)as(top&Top&Grow).
destruct(Y0R sub t _ Mu(ex_intro _ h(conj Ptr Al))Run I)as(h1&Hp&Align).
rewrite Top in Hp;injection Hp as<-.
pose proof(YVX sub t h v Mu Ptr Max Run)as Keep.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&B&_).
assert(Keys:forall name,List.In name dispatch_names ->FLOOKUP(globals t)name=FLOOKUP(globals sub)name).
{ intros name K;pose proof empty_account_keys as Check;rewrite List.forallb_forall in Check.
exact(YbG name _(Ybx name 5) (Yh guestFn_acct_empty) (Check name K)sub t _(proj1 Mu)Run). }
split.
2:{ intros First;destruct(Track0 First)as(BsKey&KeyLog&Before&Fee&St).
refine(conj BsKey(conj KeyLog(conj Before _))).
refine(fee_links_outside_message sub t bs tx log msg fence first h top owns(proj1 Gr)Region Ptr Top
(proj1 Grow)_ _ Dom B(fun a Bound _=>Keep a ltac:(lia))Before _ Fee St).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- exact(YbG _ _(Ybx _ 5)_ empty_count sub t _(proj1 Mu)Run). }
assert(Next:registered_scan_tables t bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\Yby t msg).
{ exact(YGg sub t bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns h top
Mu Gr Ix Region Ptr Top Align Grow Keys Dom B(fun a Bound _=>Keep a ltac:(lia))). }
split.
2:{ pose proof(proj1 Gr)as(h0&_&_&_&H0&_&_&_&Tx&Fm&Mf&End&_).
unfold Yo in H0;rewrite Ptr in H0;injection H0 as<-.
exact(YE8 sub t tx h top Rows0 Ptr Top(proj1 Grow)Dom B ltac:(lia) (fun a Fit=>Keep a ltac:(lia))). }
split;[|split;[exact Next|]].
+split;[|split;[exact Next|split]].
*exact(YOZ written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns sub t h top _ Lay Ix Mu Ptr Top Align Grow Keys Dom B(fun c Fit=>Keep c ltac:(lia))).
*exact(YuD sub t written second h top Pair Ptr Top Align Grow Dom B(fun c _ Fit=>Keep c ltac:(lia))ltac:(lia)).
*pose proof(Yun sub written second h Pair Ptr)as Floor.
intros a Hit;rewrite<- (Words a Hit).
destruct(Outside _ Hit)as[Low|High];[apply Keep;lia|].
rewrite Init in Reach;exact(YRD input ctxt s0 k sub t a v D Reach High Run).
+split.
*refine(packet_cache_message_write start sub t h top bs pl rows n bo arr tx log buf msg fence first packet 48
Ptr Top Align Grow ltac:(lia)ltac:(lia)ltac:(lia)_ _ Dom B(fun a Bound _=>Keep a ltac:(lia))Cold Cache).
-- exact(YbG _ _(Ybx _ 5)_ empty_ws sub t _(proj1 Mu)Run).
-- intros name[-> | ->];apply Keys;cbn;tauto.
*refine(Yu1 sub t bs tx msg fence first addresses h top 48 ev owns(proj1 Gr)Region
Ptr Top(proj1 Grow)ltac:(lia)ltac:(lia)ltac:(lia)Dom B _(fun a Bound _=>Keep a ltac:(lia))_ Fields).
-- apply Keys;cbn;tauto.
-- rewrite Init in Reach.
refine(YRD input ctxt s0 k sub t(ev+n2w 112)%w v D Reach _ Run).
destruct Rec as(Lo&Hi&_);change(w2n ev+280<=2965299200)in Hi.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
}
assert(Plan:YdW body call Live body).
{ refine(YZr body call Live(fun q=>Ys9 q||Ylh q) (phrase_tree_check Ys9 account_leaf 8)body M Same _ _ Pass).
- intros a Good s o t V Old Run Out;apply orb_true_iff in Good as[Test|Good].
{ pose proof(YaO _ _ _ _ V)as Time;rewrite Eval,Run in Time;cbn[snd]in Time.
exact(Atom a s o t Test V Run Out ltac:(lia)Old). }
pose proof(path_mapped body call _ _ M V)as Ms.
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&B&_).
exact(Same s t Ms(Ydk no_reads Yg5 a Good s t o(proj1 Ms)Run)Domain B Old).
- intros a name argv Good H s nested loc sh0 o t V Old En Run Out.
set(entry:=set_locals loc(dec_clock s))in*;pose proof(YbK body call a s name argv nested loc sh0 V H En)as Vis;fold entry in Vis.
pose proof(YaO _ _ _ _ Vis)as Time;rewrite Eval,Run in Time;cbn[snd]in Time.
exact(YeqR body call Live lower Ys9 account_leaf M Same Atom Terminal 8 _ _ _ _ _ _ _ _ _ Good V H En Run Out ltac:(lia)
(Same s entry(path_mapped body call _ _ M V)eq_refl eq_refl eq_refl Old)). }
apply(Plan call r z(reached_root _ _)(conj Initial(fun I=>I))Eval);destruct r;exact Flow||contradiction.
Qed.

Theorem loop_read_calls input ctxt s0 k(x z:S)site f args body ls rt r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
mapped x ->List.In f loop_readers ->w2n written+88<=w2n second ->
(forall a,watch a ->w2n a+8<=w2n written \/w2n Yz<=w2n a) ->
YN site f args ->QJ.entry_call x f args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yaf r ->lower<=clock z ->
reached QG.entry_call start body call ->YH ev ->owns fence(w2n first-w2n fence) ->
P call ->loop_read_sites body call ->P z/\(Track call ->Track z).
Proof.
intros D Init M W Order Outside Here Enter call Eval Flow Cut Root Rec Region Initial(Witness&Calls).

refine(loop_read_body input ctxt s0 k call z body r D Init M _ Order Outside Eval Flow Cut Root Rec Region Initial(conj Witness Calls)).
rewrite(Qci.entry_body _ _ _ _ _ _(proj1 M)Enter).
unfold loop_readers in W;cbn[map List.In]in W;repeat destruct W as[<-|W];try contradiction;vm_compute;reflexivity.
Qed.
End Dispatch.

End ClearArea.
End Qcwr.

Module Qcws.
Import QbR Qcwl QcCv Q1L QcCx Qcwk QqP Qas Qaj QQ Qbw Qbh Qae QcR Qap QN Qag QT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qau Qah QQ QG Qaf QJ Qao Qaa Qab Qad QaU QbMF QaS Qan Qbu QbJN Q1B Qtm Qbq Qdk Qci.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QdJ Qjp Qxa Qm1 Qax QhQ Qcwm Qcvc QcvV Q3X Qcvb Q9B Qcd QcM QhF QNU.
Import HostMemory.
Import Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qcjs QbMH QbMI Q9y Q88 QRx QaR QeH QLv QBw QMo QGY QZ Qh4 QfP QXC Qaq QY QQL Qjz QbA Qa5 Qn7 QNQ Qbs.

Theorem reserved_sponge_frame(start head entry t:S) (child:word 64)
(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns addresses Ex:word 64->N->Prop)tab hp top:
mapped entry ->Yo entry hp ->Yo t top ->aligned 3 top ->
w2n hp<=w2n top ->w2n top<=w2n Yz ->
(forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals entry)k) ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals entry)(strlit "ws") ->
memaddrs t=memaddrs entry ->be t=be entry ->
(forall a,w2n YG<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a) ->
(forall a,w2n Yz<=w2n a ->memory t a=memory entry a) ->
YH child ->owns(n2w 88)(w2n bs+80-88) ->
w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->
w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->
w2n bs<=w2n bo ->w2n bo+72<=w2n tx ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->
let live:=reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second
(fun a=>(Yir pl bo a \/auth_band start bs a) \/Yh6 child msg tab a)child addresses Ex in
live entry ->live t/\(YcU entry tx ->YcU t tx).
Proof.

intros Me H Ht At Sp1 Sp2 Names World Dm Bm Low High Fr Pre BsA ArrF BsW Ord Sp Pl Bo Bt Mt Tw live Old.
pose proof Old as((Lay& (Sc&Ix) &Tb&Wt) &_& (Cold&Cache) &Q&Link&Src&Dst).
pose proof Tb as(hq&a0&b0&Hq&Al&Cap&Grp).
pose proof(YlE entry hq hp Hq H)as ->.
pose proof(Yun entry written second hp Tb H)as Bw.
pose proof(proj1 Sc)as RT.
pose proof RT as(h1&_&_&_&H1&_&_&L1&L2&L3&L4&L5&Gbs&Gts&_).
pose proof(YlE entry h1 hp H1 H)as E1;subst h1.
assert(Band:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a).
{ intros a Lo Hi;apply Low;[lia|exact Hi]. }
destruct(Yhjl entry t written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns hp top(w2n bs)
Lay Ix Me H Ht At(conj Sp1 Sp2)
(fun old fresh warm _ _ _ Gr a C=>YWh entry bs tx msg fence first hp owns old fresh warm RT Pre H Gr a C)
ltac:(lia)BsA BsW Ord Names Dm Bm(fun a Lo Hi=>Band a ltac:(lia)Hi))as(Lt&Ixt).
pose proof Lt as(ht&at0&bt0&Xt&_&_&_&_&_&_&_&RCt&_).
pose proof(Yei t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns _ RCt)as Next.
split.
2:{ intros R;exact(Yhjn entry t bs tx msg fence first owns hp top RT Pre R H Ht Sp1 ltac:(lia)Dm Bm(fun a Bound Hi=>Band a ltac:(lia)Hi)). }
split;[split;[exact Lt|split;[exact(conj Next Ixt)|split]]|].
- exact(YuD entry t written second hp top Tb H Ht At(conj Sp1 Sp2)Dm Bm(fun a Wa Ha=>Band a ltac:(lia)Ha)Ord).
- intros a W;rewrite<-(Wt a W).
destruct(auth_band_cases start bs pl bo child msg tab a W)as[Wold|(EndA&SpA&DigA&NibA)];clear W;[rename Wold into W|].
2:{ apply Low;[exact SpA|lia]. }
destruct(Y2p child msg tab hp pl bo a Fr ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)W)as[Fit|Up];[|exact(High _ Up)].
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
pose proof Cache as(w&item&owner&bytes&_&_&_&_&Work&Place&Live0&_).
destruct Work as(Front&_& (digits&Hp&Early) &_).
pose proof Live0 as(h0&Ptr&_&_&_&Name& (_&Slot) &_&Room&_).
assert(Below:forall a,w2n w<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a).
{ intros a Lo Hi;apply Low;[lia|exact Hi]. }
pose proof(Names(strlit "ts") (or_intror(or_introl eq_refl)))as Ts.
split.
+exact(proj2(packet_interval start entry t hp top bs pl rows n bo arr tx log buf msg fence first packet owns w H Ht At
(conj Sp1 Sp2)Dm Bm(Names _(or_introl eq_refl))Ts World Name Below RT Cold Cache)).
+destruct(YTC entry t bs tx msg fence first owns hp RT Pre H Q Dm Bm Ts(fun a Lo Hi=>Band a ltac:(lia)Hi))as(Storage&Rows).
split;[exact(conj Storage(ex_intro _ top(conj Ht(Yhqg t tx hp top Rows Sp1))))|].
split.
*unfold Yj in*;rewrite High;[exact Link|].
destruct Fr as(Lo&Hi&_);change(w2n child+280<=2965299200)in Hi;change(w2n Yz)with scratchStart.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
*assert(Same:forall j,j<=168 ->Yj t msg j=Yj entry msg j).
{ intros j Hj;unfold Yj;apply Band;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
rewrite(Same 16 ltac:(lia)),(Same 32 ltac:(lia));auto.
Qed.

End ClearArea.
End Qcws.

Module Qcwt.
Import Qcwr QZN QSt Qck0 Qaz QgG Qcwh QkU Qck4 QaW QU QbR Qcwl QcCv Q1L QcCx Qcwk QqP Qas Qaj QQ Qbw Qbh Qae QcR Qap QN Qag QT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qau Qah QQ QG Qaf QJ Qao Qaa Qab Qad QaU QbMF QaS Qan Qbu QbJN Q1B Qtm Qbq Qdk Qci.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QdJ Qjp Qxa Qm1 Qax QhQ Qcwm Qcvc QcvV Q3X Qcvb Q9B Qcd QcM QhF QNU.
Import HostMemory.
Import Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qcjs QbMH QbMI Q9y Q88 QRx QaR QeH QLv QBw QMo QGY QZ Qh4 QfP QXC Qaq QY QQL Qjz QbA Qa5 Qn7 QNQ Qbs.


Import Qcws Q6z QHJ QbiO QdA Qb2 Qm1 Qah Qax Qjd Q2g QG Qac.
Import lemmas.
Local Abbreviation root:=(Yh guestFn_set_code).
Local Example hash_ws:keeps_key(strlit "ws")Ynj root=true.
Proof. vm_compute;reflexivity. Qed.

Theorem reserved_code_hash(start head s t:S) (child:word 64)
(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns addresses Ex:word 64->N->Prop)tab hp clen ret:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start root s ->
Yo s hp ->Ya s(strlit "code_len")clen ->evaluate(root,s)=(Some(panSem.Return ret),t) ->
YH child ->owns(n2w 88)(w2n bs+80-88) ->owns(YE bs)64 ->
w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->
w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->
w2n bs<=w2n bo ->w2n bo+72<=w2n tx ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->

let live:=fun R=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first R written second
(fun a=>(Yir pl bo a \/auth_band start bs a) \/Yh6 child msg tab a)child addresses Ex in
let larger:=fun b len=>owns b len \/(b=hp/\len=32)in
live owns s ->exists en fin,reached root s YiD en/\
Ya en(strlit "h")hp/\Ya en(strlit "code_len")clen/\
(forall k,k<>strlit "h" ->k<>strlit "eq" ->FLOOKUP(locals en)k=FLOOKUP(locals s)k) /\
evaluate(YiD,en)=(Some(panSem.Return ret),fin) /\Yl t=Yl fin/\
live larger en/\Yb5 32 larger hp/\(YcU s tx ->YcU en tx) /\(loop_rollback bs tx log fence s ->loop_rollback bs tx log fence en).
Proof.
intros M Base Root H Clen Run Fr Pre KeyOwn BsA ArrF BsW Ord Sp Pl Bo Bt Mt Tw live larger Old.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
pose proof Old as((_& (Sc&_) & (hq&a0&b0&Hq&Al&Cap&_) &_) &_).
pose proof(YlE _ hq hp Hq H)as ->.
destruct(YitC s t hp clen _ _ _ ret Ms H Cap Clen(Yfst start s M Base Root)Run)
as(en&fin&Visit&Hh&Hc&Loc&Top&Span&AllNames&Dm&Bm&Keep&Eu&Back).
assert(Names:forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->
FLOOKUP(globals en)k=FLOOKUP(globals s)k)by(intros k I;apply AllNames;cbn[List.In]in I|-*;tauto).
pose proof(Ylo hp(n2w 32))as Ate.
assert(World:FLOOKUP(globals en)(strlit "ws")=FLOOKUP(globals s)(strlit "ws")).
{ exact(proj2(Yak _ _(proj1 decoder_keeps_ws)_ _ _ _(proj1 Ms)hash_ws Visit)). }
destruct(reserved_sponge_frame start head s en child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns addresses Ex tab hp _ Ms H Top Ate ltac:(lia)(proj2 Span)
Names World Dm Bm(fun a Lo Hi=>Keep a Lo(or_introl Hi))
ltac:(intros a Up;apply Keep;[change(w2n YG)with 2701132496;change(w2n Yz)with 2952790016 in Up;lia|right;lia])
Fr Pre BsA ArrF BsW Ord Sp Pl Bo Bt Mt Tw Old)as(Mid&Rows).
assert(Group:Y7 en bs tx msg fence first larger).
{ refine(YgrF s en bs tx msg fence first hp _ owns 32 ltac:(lia)(proj1 Sc)Pre H Top Ate(proj1 Span)(proj2 Span)
(Names _(or_introl eq_refl))(Names _(or_intror(or_introl eq_refl)))Dm Bm _).
intros a A B;apply Keep;[lia|now left]. }
exists en,fin;split;[exact Visit|split;[exact Hh|split;[exact Hc|split;[exact Loc|split;[exact Eu|split;[exact Back|split]]]]]].
- exact(reserve_loop start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second _ child addresses Ex en larger Mid Group).
- split.
2:{ split;[exact Rows|].
intros(A&B&L&Fee&St).
refine(conj A(conj B(conj L _))).
refine(fee_links_scratch s en bs tx log msg fence first hp _ owns(YE bs) (w2n pl)
ltac:(lia)A B KeyOwn Pre(proj1 Sc)H Top ltac:(lia) (Names _(or_introl eq_refl))
(Names _(or_intror(or_introl eq_refl)))Dm Bm _ L _ Fee St).
- intros a Lo Hi _;apply Keep;[lia|now left].
- apply AllNames;do 4 right;now left. }
assert(Fit:w2n hp+32<=dimword 64)by(pose proof(w2n_lt Yz);change(dimword 64)with 18446744073709551616 in*;lia).
split;[exact Fit|].
intros x(j&Jj& ->);exists hp,32;split;[right;auto|unfold YB].
rewrite(Yns hp 32 j Fit Jj).
apply aligned_w2n in Al;change(w2n hp mod 8=0)in Al.
pose proof(N.div_mod(w2n hp)8 ltac:(discriminate));lia.
Qed.

End ClearArea.
End Qcwt.

Module Qcwu.
Import Qcwr QZN QSt Qck0 Qaz QgG Qcwh QkU Qck4 QaW QU QbR Qcwl QcCv Q1L QcCx Qcwk QqP Qas Qaj QQ Qbw Qbh Qae QcR Qap QN Qag QT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qau Qah QQ QG Qaf QJ Qao Qaa Qab Qad QaU QbMF QaS Qan Qbu QbJN Q1B Qtm Qbq Qdk Qci.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QdJ Qjp Qxa Qm1 Qax QhQ Qcwm Qcvc QcvV Q3X Qcvb Q9B Qcd QcM QhF QNU.
Import HostMemory.
Import Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qcjs QbMH QbMI Q9y Q88 QRx QaR QeH QLv QBw QMo QGY QZ Qh4 QfP QXC Qaq QY QQL Qjz QbA Qa5 Qn7 QNQ Qbs.


Import Qcws Q6z QHJ QbiO QdA Qb2 Qm1 Qah Qax Qjd Q2g QG Qac.
Import lemmas.
Local Abbreviation root:=(Yh guestFn_set_code).
Import Qcwt Qck7 QiD Qbp.
Theorem reserved_set_code(start head s t:S) (child:word 64)
(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns addresses Ex:word 64->N->Prop)tab hp clen ptr ret:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start root s ->
Yo s hp ->Ya s(strlit "code_len")clen ->evaluate(root,s)=(Some(panSem.Return ret),t) ->
YH child ->owns(n2w 88)(w2n bs+80-88) ->owns(YE bs)64 ->
w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written+88<=w2n second ->
w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->
w2n bs<=w2n bo ->w2n bo+72<=w2n tx ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->

let live:=fun R=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first R written second
(fun a=>(Yir pl bo a \/auth_band start bs a) \/Yh6 child msg tab a)child addresses Ex in
let larger:=fun b len=>owns b len \/(b=hp/\len=32)in

Ya s(strlit "code")ptr ->owns fence(w2n first-w2n fence) ->
let Q:=fun x=>live larger x/\YcU x tx in
(forall en x y v dst desc,reached root s YiD en ->reached YiD en(Yh guestFn_jset)x ->
Yb5 32 larger hp ->Ya x(strlit "t")dst ->Ya x(strlit "key")hp ->Ya x(strlit "value")desc ->
Yj x tx 48=Word dst ->Q x ->evaluate(Yh guestFn_jset,x)=(Some(panSem.Return v),y) ->Q y/\(loop_rollback bs tx log fence x ->loop_rollback bs tx log fence y)) ->
(forall b x y v,(b=Yh guestFn_get_account \/b=Yh guestFn_modify_state_commit) ->
reached root s b x ->(forall key,Ya s(strlit "addr")key ->Ya x(strlit "addr")key) ->
Q x ->evaluate(b,x)=(Some(panSem.Return v),y) ->Q y/\(loop_rollback bs tx log fence x ->loop_rollback bs tx log fence y)) ->
live owns s ->YcU s tx ->(live owns t/\YcU t tx) /\(loop_rollback bs tx log fence s ->loop_rollback bs tx log fence t).
Proof.
intros M Base Root H Clen Run Fr Pre KeyOwn BsA ArrF BsW Ord Sp Pl Bo Bt Mt Tw live larger Code Own Q0 Publish Account Old Rd.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(reserved_code_hash start head s t child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns addresses Ex tab hp clen ret M Base Root H Clen Run Fr Pre KeyOwn BsA ArrF BsW ltac:(lia)Sp Pl Bo Bt Mt Tw Old)
as(en&fin&Visit&Hh&Hc&Loc&Eu&Back&Jen&Words&Rows&TrackEn).
pose proof(path_mapped _ _ _ _ Ms Visit)as Men.
set(Track:=loop_rollback bs tx log fence).
set(Q:=fun y=>Q0 y/\(Track s ->Track y)).
assert(Same:forall x y,mapped y ->Yl y=Yl x ->Q x ->Q y).
{ intros x y My E((Jx&Rx) &TrackX).
assert(Mx:mapped x)by(change(mapped(Yl x));rewrite<-E;exact My).
split.
2:{ intros First;destruct(TrackX First)as(A&B&L&Fee&St).
refine(conj A(conj B(conj L _))).
exact(same_journal bs msg tx log fence first larger L x y(proj1(proj1(proj1(proj2 Jx)))) (or_introl Own)
(f_equal(fun z=>(memory z,globals z))E)(f_equal memaddrs E)(f_equal be E)Fee St). }
split;[|change(YcU(Yl y)tx);rewrite E;exact Rx].
exact(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first larger written second _ child addresses Ex
(or_introl Own)Ord Fr x y Mx(f_equal(fun z=>(memory z,globals z))E)(f_equal memaddrs E)(f_equal be E)Jx). }
assert(Ts:FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx)).
{ pose proof(proj1(proj1(proj1(proj2 Jen))))as(h1&_&_&_&_&_&_&_&_&_&_&_&_&Gts&_);exact Gts. }
assert(CodeEn:Ya en(strlit "code")ptr).
{ unfold Ya in*;rewrite Loc;[exact Code|discriminate|discriminate]. }
assert(End:Q fin).
{ assert(AddrEn:forall key,Ya s(strlit "addr")key ->Ya en(strlit "addr")key).
{ intros key K;unfold Ya in*;rewrite Loc;[exact K|discriminate|discriminate]. }
assert(Next:forall x y,Q x ->(Q0 y/\(Track x ->Track y)) ->Q y)
by(intros x y(_&Tx) (Ly&Ty);exact(conj Ly(fun Old0=>Ty(Tx Old0)))).
refine(YitG en Q tx ptr clen hp Men Same _ _
(fun x y v dst desc R T K V Sx Qx E=>Next x y Qx(Publish en x y v dst desc Visit R Words T K V Sx(proj1 Qx)E))
(fun b x y v Kind R Inh Qx E=>Next x y Qx(Account b x y v Kind(Yn _ _ _ _ _ _ Visit R)(fun key K=>Inh key(AddrEn key K))(proj1 Qx)E))fin ret Ts Hh CodeEn Hc Eu(conj(conj Jen(Rows Rd))TrackEn)).
- intros x((((_&_& (h0&a0&b0&H0&Al0&Cap0&_) &_) &_) &_) &_);exists h0;exact(conj H0(conj Al0 Cap0)).
- intros x y h0 top Mx Fm World Nm High((Jx&Rx) &J0).
assert(Names:forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals y)key=FLOOKUP(globals x)key).
{ intros key[<-|[<-|[<-|[<-|[]]]]];[exact(table_block_pointer _ _ _ _ Fm)|exact(table_transaction_pointer _ _ _ _ Fm)|apply Nm;left;reflexivity|apply Nm;right;left;reflexivity]. }
destruct(reserved_sponge_frame start head x y child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first larger addresses Ex tab h0 top Mx
(table_heap_before _ _ _ _ Fm)(table_heap_after _ _ _ _ Fm)(table_heap_aligned _ _ _ _ Fm)
(proj1(table_heap_span _ _ _ _ Fm))(proj2(table_heap_span _ _ _ _ Fm))Names World(table_memory_domain _ _ _ _ Fm)(table_byte_order _ _ _ _ Fm)
(fun a _=>table_older_words _ _ _ _ Fm a)High Fr(or_introl Pre)BsA ArrF BsW ltac:(lia)Sp Pl Bo Bt Mt Tw Jx)as(Jy&Ry).
split;[exact(conj Jy(Ry Rx))|].
intros First;destruct(J0 First)as(A&B&L&Fee&St).
refine(conj A(conj B(conj L _))).
exact(fee_links_outside_message x y bs tx log msg fence first h0 top larger
(proj1(proj1(proj1(proj2 Jx)))) (or_introl Own)
(table_heap_before _ _ _ _ Fm)(table_heap_after _ _ _ _ Fm)(proj1(table_heap_span _ _ _ _ Fm))
(table_block_pointer _ _ _ _ Fm)(table_transaction_pointer _ _ _ _ Fm)
(table_memory_domain _ _ _ _ Fm)(table_byte_order _ _ _ _ Fm)
(fun a Bound _=>table_older_words _ _ _ _ Fm a Bound)L
(Nm _(or_intror(or_intror(or_introl eq_refl))))Fee St). }
destruct(Same fin t(YQ _ _ _ _ Run Ms)Back End)as((Lt&Rt) &Jt).
split;[|exact Jt].
split;[|exact Rt].
refine(reserve_loop start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first larger written second _ child addresses Ex t owns Lt _).
exact(Yd0 t bs tx msg fence first larger owns(fun _ _ O=>or_introl O)(proj1(proj1(proj1(proj2 Lt))))).
Qed.

End ClearArea.
End Qcwu.

Module Qcwv.
Import Q1L QcDZ Qb3m Qcjs Q9B Qb3k Qao.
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
Import Qaz Qcc Qcr QeQ QY Qan.
Open Scope N_scope.

Import alignment.
Import Qez Qb1 Qar Qe9 Qh5 Qcj Qb9 Qas QbA Qbb Qmt Qic Qbs QaW Qem Qkp Qes Qcl Qnl QkX Qaq QeR Qad QaI Qyk QaA QaQ Qkk QB1 QlP QNM Qa5 QU Qaa QQ QN QT Qaf QJ QaH QY QaO QbQ QbR Qje QdV Qbj QaR QaC QgO Qdf Qbd Qbt QcF Qdc QmQ Qd7 QiC Qb2w QcJ Qb2y QCR QTd Qab Qac QZa Qb3l QVL QiI Qb3m QFr QEP QiX QsI QdA QbG QZ Qae.
Import panLang.
Import QYg Qbg Qeu QB9 QVj Qag Qbp QZ.

Import QJ5 QiD Qb6 QcM Ql7 Qol QhF Qir QcvW Qn7 Q3X QfJ Qcq Qah QdC QbKu QqP QcL.
Import HostMemory.
Import Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.

Import Qchs QcG9 Qh4 Q1e Qaj Qcd Qd0 Qai QG.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).

Import Qcvc QcvZ Qcvb QeH QfH Qap.
Section Transfer.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Live:=(live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).


Variables(ev:word 64)(addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation Scan:=(fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet
(w2n stop-w2n packet)msg fence first owns/\Yby u msg).


Theorem loop_journal_data(s t:S)hp top cnt:
mapped s ->Yo s hp ->aligned 3 top ->w2n hp<=w2n top<=w2n Yz ->
globals t=(globals s|+(strlit "heap_ptr",ValWord top))|+(strlit "journal_n",ValWord cnt) ->
memaddrs t=memaddrs s ->be t=be s ->YQA s t hp top log ->
YH ev ->owns log YJ ->YbM bs tx log bo arr floor ->
P s ->Scan t ->P t/\(YcU s tx ->YcU t tx).
Proof.
intros M Ptr Al Span Gl Dom Byte Write Fr Owned(BL&LB&BA&AT&AF)
((Sc&_) &Cache& (Storage&cap&Hcap&Account) &Link& (src&From&Src) &dst&To&Dst)St.
pose proof(proj1 Sc)as Tables.
pose proof Tables as(h0&_&_&_&H0&_&_&_&Tx&Fm&Mf&Fp&_).
pose proof(eq_trans(eq_sym H0)Ptr)as Eq0;injection Eq0 as ->.
pose proof(eq_trans(eq_sym Hcap)Ptr)as Ec;injection Ec as ->.
assert(After:Yo t top)by(unfold Yo;rewrite Gl,!FLOOKUP_UPDATE;reflexivity).
assert(Ts:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))by(rewrite Gl,!FLOOKUP_UPDATE;reflexivity).
assert(Old:Yxi s t hp log)by(intros a Ha;exact(Write a(or_introl Ha))).
split.
2:{ intros R;refine(Yhkp s t bs tx msg fence first owns log YJ hp top Tables Owned ltac:(lia)ltac:(lia)R Ptr After(proj1 Span)Dom Byte _).
intros a Ha Hole;apply Old;lia. }
split;[exact St|split].
2:{ destruct(YerO s t bs tx msg fence first owns hp log hp Tables Ptr Owned ltac:(lia) (N.le_refl _)Storage Account Ts Dom Byte Old)as(Empty&Ready).
split;[exact(conj Empty(ex_intro _ top(conj After(Yhqg t tx hp top Ready(proj1 Span)))))|].
split.
- unfold Yj;rewrite Write;[exact Link| |];destruct Fr as(Lo&Hi&_);change(w2n ev+280<=2965299200)in Hi;
change(w2n hp<=w2n top<=scratchStart)in Span;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- assert(Same:forall j,j<=168 ->Yj t msg j=Yj s msg j).
{ intros j Hj;unfold Yj;apply Old;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
rewrite(Same 16 ltac:(lia)),(Same 32 ltac:(lia));split;[exists src|exists dst];auto. }
destruct Cache as((w&item&Gaps&Place&Live0&Journal&Group) &
(u&q&other&bytes&Region&MsgGap&Own&End&Work&Placed&L&Gap&Apart&Extra)).
destruct(live_cache_unique s w item u q Live0 L)as(-> & ->).
set(X:=Ymo w item bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
set(R:=fun b len=>owns b len \/X b len \/other b len).
assert(Full:Y7 s bs tx msg fence first R).
{ exact(Yid s bs tx msg fence first owns _ Tables
(Yid s bs tx msg fence first X other Group Extra)). }
pose proof Live0 as(h&H&A&Max&Base&Ready).
pose proof Place as(lo&hi&Min&Forest).
pose proof Forest as(tab&_&_&_&_&Eq&Fit&_).
pose proof Ready as(_& (_&Slot) &_&Size&_).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
set(watch:=fun a=>w2n w<=w2n a/\exists b len,R b len/\YB b len a/\
~(w2n log<=w2n a<w2n log+YJ)).

pose proof(eq_trans(eq_sym H)Ptr)as Eh;injection Eh as ->.
assert(New:Y7 t bs tx msg fence first R).
{ refine(YU4 s t bs tx msg fence first hp top R log Full Ptr After Al Span BL ltac:(lia)(or_introl Owned)_ Ts Dom Byte Old).
rewrite Gl,!FLOOKUP_UPDATE;reflexivity. }
assert(Keep:forall a,watch a ->memory t a=memory s a).
{ intros a(_&b&len&O& (Low&High) &Away);apply Old;[|exact Away].
destruct Full as(h1&_&_&_&H1&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
pose proof(eq_trans(eq_sym H1)Ptr)as Eq1;injection Eq1 as ->.
destruct(Bounds b len O);lia. }
pose proof(proj1 Span)as Grow;pose proof(proj2 Span)as Limit.
assert(Stable:Ycd t w bs).
{ exists lo,hi;split;[exact Min|].
apply(Yrg s t w bs lo hi(Yx item)Forest Eq Size).
intros a Low High;apply Keep;split;[lia|];exists(n2w 88),(w2n bs+80-88).
split;[right;left;left;apply Yka|].
unfold YB;change(w2n(n2w 88:word 64))with 88.
assert(88<=w2n w)by(change sourceBase with 2701131776 in Base;lia).
split;[split|];lia. }
assert(Cache:YaC t w item).
{ exists top;refine(conj After(conj Al(conj Limit(conj Base _)))).
refine(Yis s t hp top w item Ready Grow
ltac:(rewrite Gl,!FLOOKUP_UPDATE;reflexivity)Dom Byte _).
intros b len a Reg C;apply Keep;split.
{ destruct C as(Low&_);destruct Reg as[(-> & ->)|Seg];[lia|].
pose proof(YtL s hp item(proj2(proj2(proj2(proj2 Ready))))b len Seg);lia. }
exists b,len.
split;[right;left;now right|split;[exact C|]].
unfold YB in C;destruct Reg as[(-> & ->)|Seg];[lia|].
destruct(proj1 Gap b len Seg);lia. }
split.
+exists w,item;exact(conj Gaps(conj Stable(conj Cache(conj Journal
(Yd0 t bs tx msg fence first R X(fun _ _ O=>or_intror(or_introl O))New))))).
+exists w,item,other,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Own(conj End(conj Work(conj Stable(conj Cache(conj Gap(conj Apart
(Yd0 t bs tx msg fence first R other(fun _ _ O=>or_intror(or_intror O))New)))))))).
Qed.
End Transfer.

End ClearArea.
End Qcwv.

Module Qcww.
Import Qcwv Qcve Q1L QcDh QiD QnK Q6y QckB QdC QbKu Qd5 QckA QcDk QcDj QcD2 Qjz QcCd QgO QBw QcDg QZa QcDE QcDF QcDG Qcwk QqP Qcwl Qao.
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
Import Qaz Qcc Qcr QeQ QY Qan.
Open Scope N_scope.

Import alignment.
Import Qez Qb1 Qar Qe9 Qh5 Qcj Qb9 Qas QbA Qbb Qmt Qic Qbs QaW Qem Qkp Qes Qcl Qnl QkX Qaq QeR Qad QaI Qyk QaA QaQ Qkk QB1 QlP QNM Qa5 QU Qaa QQ QN QT Qaf QJ QaH QY QaO QbQ QbR Qje QdV Qbj QaR QaC QgO Qdf Qbd Qbt QcF Qdc QmQ Qd7 QiC Qb2w QcJ Qb2y QCR QTd Qab Qac QZa Qb3l QVL QiI Qb3m QFr QEP QiX QsI QdA QbG QZ Qae.
Import panLang.
Import QYg Qbg Qeu QB9 QVj Qag Qbp QZ.

Import QJ5 QiD Qb6 QcM Ql7 Qol QhF Qir QcvW Qn7 Q3X QfJ Qcq Qah QdC QbKu QqP QcL.
Import HostMemory.
Import Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.

Import Qchs QcG9 Qh4 Q1e Qaj Qcd Qd0 Qai QG.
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
Import QGY QG QT QN QU QQ QJ Qaf Qaa Qaj Qau QnS Qca Qa9 Qby Qgx Qbk Qkd QaT QbV Qao Qbv QgG QaL Qfc Qh4 QcR Q30 Qb3J QiD QgZ Qa8 QdI Qam QdW QaR QeH QfH QaA Qaq Qad QfP QbG Qar QZ QY Qab Qb1 Qbs Qaz QgE QcJ QaU Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qbb Qaq Qas QaQ QU Qad QsI Qb9 Qbt Qcj QbA.

Import Qcvc Qcvb Qchz Q30 Qb3J Qa8 Q9B QTd Qa5 Qae QDn Qcvd QS7 QxU Qao Qbq Qcw Qb3f Qci0 Qb3k QaW Qbd QcCP QcCR Qcwm QbKC QMo Qh4 QXC Qap QZ QmS Qb2 QdA Qcve QfP Qb6 QeH QfH.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).


Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet
(w2n stop-w2n packet)msg fence first R/\Yby s msg).

Variables(head:S) (written second tab:word 64)(Ex:word 64->N->Prop).
Local Abbreviation live:=(reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second
(fun a=>(Yir pl bo a \/auth_band start bs a) \/Yh6 ev msg tab a)ev addresses Ex).
Local Abbreviation Lay:=(fun u=>YkT written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u Ex).


Local Abbreviation L:=(commit_layout start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev head written second tab Ex).

Local Abbreviation jset:=(Yh guestFn_jset).

Local Abbreviation row48:=(Build_record_table 48 32 32 8).
Local Abbreviation Qst:=(fun x=>live x/\YcU x tx).
Lemma code_48_set(s t:S)dst key val ret:
mapped s ->(forall b len,base b len ->owns b len) ->YH ev ->
w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->Yj head msg 152=Word tab ->
Yb5 32 owns key ->Yj s tx 48=Word dst ->
Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
Qst s ->Qst t.
Proof.
intros M Sub Fr PB BT Link Q Slot T K V Run((Ls&Data) &Rs).
pose proof Ls as(LayS& (Sc&Ix) &_).
assert(Tin:List.In row48 tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
assert(Off:~List.In(record_offset row48)[8;24;40;56])by(vm_compute;intuition discriminate).
pose proof(Yhkz s tx row48 dst Rs(or_intror eq_refl)Slot)as Strong.
pose proof(YitH start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses head written second tab Ex s t row48 dst key val ret M Fr Sub PB BT Link Tin Off ltac:(cbn;lia)Strong Slot Q T K V Run Ls)as(Lt&NextRows).
assert(Post:forall R:word 64->N->Prop,(forall b len,owns b len ->R b len) ->Y7 s bs tx msg fence first R ->
Y7 t bs tx msg fence first R).
{ intros R Inc RT.
pose proof(Yid s bs tx msg fence first owns R(proj1 Sc)RT)as Full.
assert(QR:Yb5 32 R key).
{ split;[exact(proj1 Q)|intros x X;destruct(proj2 Q x X)as(b&len&O&Fit);exists b,len;exact(conj(Inc _ _ O)Fit)]. }
destruct(Yhky s t written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns R row48 dst key val ret
M LayS Ix Full Sub Tin Off ltac:(cbn;lia)Strong Slot(proj1 Q) (proj2 QR)T K V Run)as(_&_&New&_).
exact(Yd0 t bs tx msg fence first _ R(fun b len O=>or_intror O)New). }
split;[split;[exact Lt|]|exact(NextRows(or_intror eq_refl)Rs)].
refine(mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s t(Some false)row48 dst key val ret M Fr Sub Tin _ Slot T K V Run _ Data).
- split;discriminate.
- intros R Inc((RT&_) &_);destruct Lt as(_& ((_&Cat) &Sep) &_).
exact(conj(conj(Post R Inc RT)Cat)Sep).
Qed.

Theorem loop_code_publish(root:prog 64)(entry s t:S)dst key val rv:
mapped entry ->reached root entry jset s ->
(forall b len,base b len ->owns b len) ->YH ev ->
YbM bs tx log bo arr floor ->
w2n pl+64<=w2n bs ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->
w2n written+88<=w2n second ->Yj head msg 152=Word tab ->
Ybt s log ->
Yb5 32 owns key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->
Yj s tx 48=Word dst ->evaluate(jset,s)=(Some(panSem.Return rv),t) ->
Qst s ->Qst t.
Proof.
intros M At Base Fr Geo PB MT TW Ord Link(J&Cap)Q Tab K0 Value Slot Run((Init&Data) &Rows).
pose proof Geo as(Before&JB&BA&AT&FloorLo).
pose proof Init as(_& (R&_) &_).
pose proof(proj1 R)as(h&os&fs&ws0&H&_&Max&BL&TL&MF&Ff&Fh&_).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YDf root entry s t h log dst key val rv Ms H Max ltac:(pose proof(w2n_lt tx);lia)J Cap Tab K0 Value At Run)
as(en&fin&v&top&count&Visit&Exec&End&_&T&K&V&Al&Span&_&Names&Dom&Byte&Write).
assert(Jown:owns log YJ)by(apply Base;left;left;left;right;right;right;left;right;auto).
assert(Field:Yj en tx 48=Word dst).
{ unfold Yj;rewrite Write;[exact Slot| |];rewrite Yq by(pose proof(w2n_lt h);lia);lia. }
pose proof(path_mapped _ _ _ _ M Visit)as Me.
assert(Grow:forall q,Yo s q ->w2n q<=w2n top/\w2n top<=w2n Yz/\YQA s en q top log).
{ intros q Hq;rewrite(Yu3 _ q h Hq H);exact(conj(proj1 Span)(conj(proj2 Span)Write)). }
pose proof(YitI start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev owns head written second tab Ex s en top _ Ms Fr
ltac:(apply Base;left;apply Yka)ltac:(lia)Jown Before JB BA AT FloorLo PB MT TW Names Dom Byte Al Grow Init)as Mid.
destruct(loop_journal_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s en h top _ Ms H Al Span Names Dom Byte Write Fr Jown Geo Data(proj1(proj2 Mid)))as(MidData&Rnext).
destruct(code_48_set en fin dst key val v Me Base Fr PB ltac:(lia)Link Q Field T K V Exec(conj(conj Mid MidData)(Rnext Rows)))as(Last&Rd).
split;[|change(YcU(Yl t)tx);rewrite End;exact Rd].
exact(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second _ ev addresses Ex ltac:(apply Base;left;right;auto)Ord Fr fin t(YQ _ _ _ _ Exec Me)
(f_equal(fun x=>(memory x,globals x))End)(f_equal memaddrs End)(f_equal be End)Last).
Qed.
End Storage.

End ClearArea.
End Qcww.

Module Qcwx.
Import QaQ Qcwr QZN QSt Qck0 Qaz QgG Qcwh QkU Qck4 QaW QbIu Qa2 QaU QbG QfP Qcwu Qcww QbE8 Qtm QcCj QcCe QpP QdW QaV QdC QaA Qar QiD QJ QU QbR Qcwl QcCv Q1L QcCx Qcwk QqP Qas Qaj QQ Qbw Qbh Qae QcR Qap QN Qag QT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qau Qah QQ QG Qaf QJ Qao Qaa Qab Qad QaU QbMF QaS Qan Qbu QbJN Q1B Qtm Qbq Qdk Qci.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QdJ Qjp Qxa Qm1 Qax QhQ Qcwm Qcvc QcvV Q3X Qcvb Q9B Qcd QcM QhF QNU.
Import HostMemory.
Import Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qcjs QbMH QbMI Q9y Q88 QRx QaR QeH QLv QBw QMo QGY QZ Qh4 QfP QXC Qaq QY QQL Qjz QbA Qa5 Qn7 QNQ Qbs.


Import Qcws Q6z QHJ QbiO QdA Qb2 Qm1 Qah Qax Qjd Q2g QG Qac.
Import lemmas.
Local Abbreviation root:=(Yh guestFn_set_code).
Import Qcwt Qck7 QiD Qbp.

Theorem authorization_code_site(start head call hs u t:S) (lower:N) (child:word 64)
(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns addresses Ex:word 64->N->Prop)tab key q xs b ls rt o:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ycs call ->
reached Ycs call Yiv hs ->Ya hs(strlit "authority")key ->Yb5 20 owns key ->
lreach Yiv hs q u ->YN q(strlit "set_code")xs ->QJ.entry_call u(strlit "set_code")xs b ls rt ->
let s:=set_locals ls(dec_clock u)in evaluate(b,s)=(o,t) ->Yaf o ->lower<=clock t ->
YH child ->(forall a len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp a len ->owns a len) ->
YbM bs tx log bo arr floor ->
w2n bs<=w2n written ->w2n written+88<=w2n second ->w2n YG<=w2n pl ->
w2n pl+64<=w2n bs ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->Yj head msg 152=Word tab ->
(forall x,reached Ycs call(Yh guestFn_jset)x ->Ybt x log) ->
let live:=fun R=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first R written second
(fun a=>(Yir pl bo a \/auth_band start bs a) \/Yh6 child msg tab a)child addresses Ex in
(forall(R:word 64->N->Prop)p x y v,(forall a len,owns a len ->R a len) ->
(p=Yh guestFn_get_account \/p=Yh guestFn_modify_state_commit) ->
reached Ycs call p x ->Ya x(strlit "addr")key ->Yb5 20 R key ->
evaluate(p,x)=(Some(panSem.Return v),y) ->lower<=clock y ->
live R x ->YcU x tx ->(live R y/\YcU y tx) /\(loop_rollback bs tx log fence x ->loop_rollback bs tx log fence y)) ->
live owns s ->YcU s tx ->(live owns t/\YcU t tx) /\(loop_rollback bs tx log fence s ->loop_rollback bs tx log fence t).
Proof.
intros M Base Root Hs Auth Query Path Here Enter s Run Fin Time Fr Sub Geo BsW Ord Sp Pl Mt Tw Link Journal live Step Old Rd.
pose proof(path_mapped _ _ _ _ M Root)as Mc.
pose proof(Yn _ _ _ _ _ _ Hs(Yac _ _ _ _ Path))as Ru.
pose proof(path_mapped _ _ _ _ Mc Ru)as Mu.
destruct(YfWz call u q xs b ls rt(proj1 Mc)Ru Here Enter)as(-> &ptr&clen&Hcode&Hlen&_).
pose proof(Yhja hs u q _ xs _ ls rt key(proj1 Mu)(or_introl eq_refl)Path Here Enter Auth)as Addr.
destruct(YcF u t(strlit "set_code")xs _ ls rt o(proj1 Mu)ltac:(vm_compute;reflexivity)Enter Run Fin)as[ret ->].
pose proof(YbK _ _ _ _ _ _ _ _ _ Ru Here Enter)as At.
pose proof Old as((_&_& (hp&a0&b0&H&_) &_) &_).
pose proof Geo as(BL&LB&BA&AT&AF).
refine(reserved_set_code start head s t child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns addresses Ex tab hp clen ptr ret
M Base(Yn _ _ _ _ _ _ Root At)H Hlen Run Fr ltac:(apply Sub;left;apply Yka)ltac:(apply Sub;left;left;apply active_key_region)
ltac:(lia)AF BsW Ord Sp Pl ltac:(lia)ltac:(lia)Mt Tw Hcode ltac:(apply Sub;left;right;auto)_ _ Old Rd).
- intros en x y v dst desc Visit Rj Q T K V Slot OldX EvalX.
split.
2:{ intros(A&B&L&Fee&St).
refine(conj A(conj B(conj L _))).
set(row:=Build_record_table 48 32 32 8).
refine(mutable_jset_rollback x y bs tx log msg fence first(fun a len=>owns a len \/(a=hp/\len=32))
row dst hp desc v(path_mapped _ _ _ _(Mu:mapped s) (Yn _ _ _ _ _ _ Visit Rj))
_ _ _(Journal x(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Visit Rj)))
BL L _ _ Slot _ Q T K V(proj1(proj1(proj1(proj2(proj1 OldX)))))EvalX Fee St).
- left;apply Sub;left;left;left;left;auto.
- left;apply Sub;left;left;right;auto.
- left;apply Sub;left;left;left;right;right;right;left;right;auto.
- unfold tx_rows;cbn[List.In];unfold row;tauto.
- cbn;lia.
- now right;left. }
refine(loop_code_publish start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet endp _ child addresses head written second tab Ex
YiD en x y dst hp desc v(path_mapped _ _ _ _(Mu:mapped s)Visit)Rj _ Fr Geo Pl Mt Tw Ord Link
(Journal x(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Visit Rj)))Q T K V Slot EvalX OldX).
intros a len O;left;exact(Sub a len O).
- intros p x y v Kind Hit Inh(X&RX)EvalX.
pose proof(YaO _ _ _ _ Hit)as ClockX;rewrite Run,EvalX in ClockX;cbn[snd]in ClockX.
refine(Step(fun a len=>owns a len \/(a=hp/\len=32))p x y v(fun _ _ O=>or_introl O)Kind
(Yn _ _ _ _ _ _ At Hit)(Inh key Addr)_ EvalX ltac:(lia)X RX).
split;[exact(proj1 Query)|intros c C;destruct(proj2 Query c C)as(a&len&O&Fit);exists a,len;exact(conj(or_introl O)Fit)].
Qed.

End ClearArea.
End Qcwx.

Module Qcwy.
Import Qao.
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
Import Qaz Qcc Qcr QeQ QY Qan.
Open Scope N_scope.

Import alignment.
Import Qez Qb1 Qar Qe9 Qh5 Qcj Qb9 Qas QbA Qbb Qmt Qic Qbs QaW Qem Qkp Qes Qcl Qnl QkX Qaq QeR Qad QaI Qyk QaA QaQ Qkk QB1 QlP QNM Qa5 QU Qaa QQ QN QT Qaf QJ QaH QY QaO QbQ QbR Qje QdV Qbj QaR QaC QgO Qdf Qbd Qbt QcF Qdc QmQ Qd7 QiC Qb2w QcJ Qb2y QCR QTd Qab Qac QZa Qb3l QVL QiI Qb3m QFr QEP QiX QsI QdA QbG QZ Qae.
Import panLang.
Import QYg Qbg Qeu QB9 QVj Qag Qbp QZ.

Import QJ5 QiD Qb6 QcM Ql7 Qol QhF Qir QcvW Qn7 Q3X QfJ Qcq Qah QdC QbKu QqP QcL.
Import HostMemory.
Import Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.

Import Qchs QcG9 Qh4 Q1e Qaj Qcd Qd0 Qai QG.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).

Import Qcvc QcvZ Qcvb QeH QfH Qap.
Section Transfer.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Live:=(live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).


Variables(ev:word 64)(addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation Scan:=(fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet
(w2n stop-w2n packet)msg fence first owns/\Yby u msg).

Theorem loop_commit_data input ctxt s0 k lower(s t:S)key ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start commit s ->lower<=clock t ->
Ybt s log ->
mapped s ->Ya s(strlit "addr")key ->Yb5 20 owns key ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
w2n msg+176<=w2n packet ->YH ev ->
YbM bs tx log bo arr floor ->
evaluate(commit,s)=(Some(panSem.Return ret),t) ->
P s ->Scan t ->P t.
Proof.
intros D Init U Pair Root Time Names M Addr Q Sub Room Fr Bounds Run
((Sc&Ix) &Cache&Rows&Link& (src&From&Src) &dst&To&Dst)End.
assert(Reg:Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)).
{ destruct Sc as(Tables&hp&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Packet&Heat) &IX).
split;[exact Tables|];exists hp,parts,records,zones,old,fresh,index;do 18(split;[assumption|]);exact IX. }
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Sub;right;auto).
destruct(transfer_leaf_cache start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
input ctxt s0 k lower commit s t key ret D Init U Pair Root Time(or_introl(conj eq_refl Names))
M Addr Q Owned Room Bounds Rows Run(conj Reg Cache))as(Next&_&CT).
pose proof(proj1 Sc)as(h&os&fs&wm&Ptr&A&Max&Bt&Tf&Fm&Mf&First&_).
pose proof(w2n_lt h)as HL.
destruct Bounds as(BL&LB&BA&AT&AF).
destruct Names as(J&Cap).
set(watch:=fun a:word 64=>a=(ev+n2w 112)%w \/a=(msg+n2w 16)%w \/a=(msg+n2w 32)%w).
assert(Cover:forall a,watch a ->scratchStart<=w2n a \/exists b len,owns b len/\YB b len a).
{ intros a[->|Cases].
- left;destruct Fr as(Lo&Hi&_);change(w2n ev+280<=2965299200)in Hi.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- right;exists fence,(w2n first-w2n fence);split;[apply Sub;left;right;auto|].
unfold YB;destruct Cases as[->| ->];rewrite Yq by lia;lia. }
assert(Away:forall a,watch a ->~(w2n log<=w2n a<w2n log+YJ)).
{ intros a Hit;destruct(Cover a Hit)as[H|_].
- change(2952790016<=w2n a)in H;change(w2n h<=2952790016)in Max;lia.
- destruct Fr as(Lo&Hi&_);change(2952790016<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi.
change(w2n h<=2952790016)in Max.
destruct Hit as[->|[->| ->]];rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(YfsH s t bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch key ret
M Addr Q Sub Room Cover Away BL ltac:(lia)ltac:(lia)ltac:(lia)J Cap Reg Rows Run)as(_&_&Keep).
split;[exact End|split;[exact CT|]].
split;[exact Next|split;[unfold Yj;rewrite Keep by(now left);exact Link|]].
split;[exists src|exists dst];split;try assumption;unfold Yj;rewrite Keep by(right;auto);assumption.
Qed.
End Transfer.

End ClearArea.
End Qcwy.

Module Qcwz.
Import Qcwr Qck4 Qcwh QEP QFr QaW Q1L QckE Qcwy QJ5 Q6y QnK QTd QYg QB9 QVj QckB QdC QbKu Qd5 QckA QcDk QcDj QcD2 Qjz QcCd QgO QBw Qb8N QcDE QcDF QcDG Qcwk QqP Qcwl Qao.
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
Import Qaz Qcc Qcr QeQ QY Qan.
Open Scope N_scope.

Import alignment.
Import Qez Qb1 Qar Qe9 Qh5 Qcj Qb9 Qas QbA Qbb Qmt Qic Qbs QaW Qem Qkp Qes Qcl Qnl QkX Qaq QeR Qad QaI Qyk QaA QaQ Qkk QB1 QlP QNM Qa5 QU Qaa QQ QN QT Qaf QJ QaH QY QaO QbQ QbR Qje QdV Qbj QaR QaC QgO Qdf Qbd Qbt QcF Qdc QmQ Qd7 QiC Qb2w QcJ Qb2y QCR QTd Qab Qac QZa Qb3l QVL QiI Qb3m QFr QEP QiX QsI QdA QbG QZ Qae.
Import panLang.
Import QYg Qbg Qeu QB9 QVj Qag Qbp QZ.

Import QJ5 QiD Qb6 QcM Ql7 Qol QhF Qir QcvW Qn7 Q3X QfJ Qcq Qah QdC QbKu QqP QcL.
Import HostMemory.
Import Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.

Import Qchs QcG9 Qh4 Q1e Qaj Qcd Qd0 Qai QG.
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
Import QGY QG QT QN QU QQ QJ Qaf Qaa Qaj Qau QnS Qca Qa9 Qby Qgx Qbk Qkd QaT QbV Qao Qbv QgG QaL Qfc Qh4 QcR Q30 Qb3J QiD QgZ Qa8 QdI Qam QdW QaR QeH QfH QaA Qaq Qad QfP QbG Qar QZ QY Qab Qb1 Qbs Qaz QgE QcJ QaU Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qbb Qaq Qas QaQ QU Qad QsI Qb9 Qbt Qcj QbA.

Import Qcvc Qcvb Qchz Q30 Qb3J Qa8 Q9B QTd Qa5 Qae QDn Qcvd QS7 QxU Qao Qbq Qcw Qb3f Qci0 Qb3k QaW Qbd QcCP QcCR Qcwm QbKC QMo Qh4 QXC Qap QZ QmS Qb2 QdA Qcve QfP Qb6 QeH QfH.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).


Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet
(w2n stop-w2n packet)msg fence first R/\Yby s msg).

Variables(head:S) (written second tab:word 64)(Ex:word 64->N->Prop).
Local Abbreviation live:=(reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second
(fun a=>(Yir pl bo a \/auth_band start bs a) \/Yh6 ev msg tab a)ev addresses Ex).
Local Abbreviation Lay:=(fun u=>YkT written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u Ex).


Local Abbreviation L:=(commit_layout start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev head written second tab Ex).

Local Abbreviation jset:=(Yh guestFn_jset).

Local Abbreviation Track:=(loop_rollback bs tx log fence).
Theorem loop_commit input ctxt s0 k lower(en t:S)key ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start commit en ->lower<=clock t ->
Ybt en log ->
mapped en ->Ya en(strlit "addr")key ->Yb5 20 owns key ->
(forall b len,base b len ->owns b len) ->
w2n msg+176<=w2n packet ->YH ev ->
YbM bs tx log bo arr floor ->
w2n pl+64<=w2n bs ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->
w2n written<=w2n second ->Yj head msg 152=Word tab ->
evaluate(commit,en)=(Some(panSem.Return ret),t) ->
live en ->live t/\(YcU en tx ->YcU t tx) /\(Track en ->Track t).
Proof.
intros D Init U Pair Root Time Names Map Key Q Base Room Fr Bounds PB MT TW Ord Link Run(Layout&Data).
assert(Owned:owns fence(w2n first-w2n fence))by(apply Base;left;right;auto).
set(IH:=fun x:S=>mapped x ->commit_rows x tx fence/\L x/\(YcU en tx ->YcU x tx) /\(Track en ->Track x)).
assert(Same:forall s z,mapped s ->Yy z=Yy s ->memaddrs z=memaddrs s ->be z=be s ->IH s ->IH z).
{ intros s z Ms Eq Dom Byte Is _.
destruct(Is Ms)as((St&hp&H&A) &Ls&Ready&TrackS).
pose proof(f_equal fst Eq:memory z=memory s)as Mem;pose proof(f_equal snd Eq:globals z=globals s)as Gl.
split;[|split;[|split]].
4:{ intros Old;destruct(TrackS Old)as(A0&B0&L0&Fee&St0).
refine(conj A0(conj B0(conj L0 _))).
exact(same_journal bs msg tx log fence first owns L0 s z(proj1(proj1(proj1(proj2 Ls))))Owned Eq Dom Byte Fee St0). }
2:{ exact(YitJ start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev owns head written second tab Ex s z Owned Ord Ms Eq Dom Byte Ls). }
2:{ intros R0;destruct(Ready R0)as(hq&Hq&Rq).
exists hq;split;[unfold Yo;now rewrite Gl|].
intros i Off;destruct(Rq i Off)as(r0&Sl&Ry).
exists r0;split;[unfold Yj;rewrite Mem;exact Sl|].
exact(ready_frame s z hq hq r0 Ry(N.le_refl _)Dom Byte(fun b n c _ _=>f_equal(fun m=>m c)Mem)). }
split.
- apply(YC3 s z tx fence St Dom);[now rewrite Gl|intros;now rewrite Mem].
- exists hp;split;[unfold Yo;now rewrite Gl|].
apply(YUo s z tx hp A Dom Byte);[unfold Yj;now rewrite Mem|intros;now rewrite Mem]. }
assert(Final:IH t).
{ refine(YZx en t IH ret Map Run _ Same _(fun _=>conj(proj1(proj2(proj2 Data)))(conj Layout(conj(fun R=>R)(fun J=>J))))).
- intros x y Eq Ix My.
assert(Mx:mapped x)by(change(mapped(Yl x));rewrite<-Eq;exact My).
exact(Same x y Mx(f_equal(fun w=>(memory w,globals w))Eq)(f_equal memaddrs Eq)(f_equal be Eq)Ix My).
- intros body u v value Kind Visit Eval Iu Mv.
pose proof(path_mapped _ _ _ _ Map Visit)as Mu.
destruct(Iu Mu)as(C&Lu&ReadyU&Ju0).
destruct Kind as[->| ->].
2:{ pose proof(YO9 u v value Mu(Y8q u tx fence(proj1 C))Eval)as Eq.
destruct(evaluate_invariants _ _ _ _ Eval)as(Dm&_&Bm&_);exact(Same u v Mu Eq Dm Bm Iu Mv). }
pose proof(Ym3 en u commit jset(or_introl eq_refl) (proj1 Map)Visit)as Bind.
assert(Ju:Ybt u log).
{ destruct Names as(J&Cap);split;rewrite Bind;first[exact J|exact Cap|cbn[transfer_table_bindings List.map List.In];tauto|vm_compute;intuition|simpl;intuition]. }
destruct(YitK start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev owns head written second tab Ex en u v key value Map Visit Key Q Base Fr Bounds PB MT TW Ord Link Ju C Eval Lu)as(Lv&KeepRows).
split.
2:{ refine(conj Lv(conj(fun R=>KeepRows(ReadyU R))_)).
intros Old;destruct(Ju0 Old)as(A&B&L0&Fee&St).
refine(conj A(conj B(conj L0 _))).
pose proof(proj1(proj1(proj1(proj2 Lu))))as Gr.
pose proof Gr as(h&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
destruct(YyE en u tx(proj1 Map)Visit Ts)as(dst&arg&val&_&Slot&Tab&Arg&Value).
pose proof(Yx1 en u key(proj1 Map)Key Visit)as K0.
change(Ya u(strlit "key")key)in K0.
refine(mutable_jset_rollback u v bs tx log msg fence first owns Yvy dst key val value
Mu _ _ _ Ju(proj1 Bounds)L0 _ _ Slot _ Q Tab K0 Value Gr Eval Fee St).
- apply Base;left;left;left;left;auto.
- apply Base;left;left;right;auto.
- apply Base;left;left;left;right;right;right;left;right;auto.
- now right;left.
- cbn;lia.
- now left. }
destruct Bounds as(BL&LB&BA&AT&AF).
refine(proj1(Yerf en u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key value
Map Visit Key Q Base _ BL ltac:(lia)ltac:(lia)ltac:(lia)(proj1 Ju)(proj2 Ju)C Eval)).
destruct Lu as(_& (Sc&_) &_).
destruct Sc as(Tables&hp&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Packet&Heat) &IX).
split;[exact Tables|];exists hp,parts,records,zones,old,fresh,index;do 18(split;[assumption|]);exact IX. }

pose proof(proj2(Final(YQ _ _ _ _ Run Map)))as(Lt&Rt).
split;[|exact Rt].
split;[exact Lt|].
exact(loop_commit_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses input ctxt s0 k lower en t key ret
D Init U Pair Root Time Names Map Key Q Base Room Fr Bounds Run Data(proj1(proj2 Lt))).
Qed.
End Storage.

End ClearArea.
End Qcwz.

Module Qcx0.
Import Qcwr QSt Qcwh QkU Qcjq Q1L QcCt QQL Qbp QckH Qcwl.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QGY QaU Qav Qa5u QaAc QaEx Qkw Qwe QqE Qaw QJ QQ QdP QaR Qh4 QfP Qaq QnK QeH QfH Qae Qad QbA Qbb QZ QU QbX Qab Qaj QN QT QQv.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qrq Q8Q Qbg Qag Qac QNR Qao QaV Qa3 Qah ProtectedGlobal Qb3e Qxo QaM QdW Qb0F Qam.
Import Qcw Qbq Qgj QxU.

Import QS7 Qb3f Qcvc QcCM Qchz QcvX QG Qap QY QZ Qbh QcR Qaa.
Import HostMemory.
Import Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcwm QBw QbKC Q6y QUE QMo.
Section Dispatch.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (head:S) (written second:word 64) (watch:word 64->Prop) (addresses Ex:word 64->N->Prop).


Local Abbreviation P:=(fun u=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second watch ev addresses Ex u/\YcU u tx).


Local Abbreviation Track:=(loop_rollback bs tx log fence).
Theorem loop_nonce(s t:S)ret:
mapped s ->w2n written+88<=w2n second ->
(forall a,watch a ->w2n a+8<=w2n written \/w2n Yz<=w2n a) ->
YH ev ->owns fence(w2n first-w2n fence) ->
evaluate(Yh guestFn_increment_nonce,s)=(Some(panSem.Return ret),t) ->
P s ->
(forall f,f=guestFn_get_account \/f=guestFn_modify_state_commit ->
forall en last v,reached(Yh guestFn_increment_nonce)s(Yh f)en ->
(forall key,Ya s(strlit "addr")key ->Ya en(strlit "addr")key) ->P en ->
evaluate(Yh f,en)=(Some(panSem.Return v),last) ->P last/\(Track en ->Track last)) ->P t/\(Track s ->Track t).
Proof.
intros Ms Order Outside Rec Region Run Initial Step.
assert(Same:forall s t,mapped s ->Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros ss tt Ms0 E Dm Bm(Init0&Rows0);split;[|exact(YA7 ss tt tx Rows0(f_equal fst E)(f_equal snd E)Dm Bm)].
exact(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second watch ev addresses Ex Region Order Rec ss tt Ms0 E Dm Bm Init0). }

set(R:=fun u:S=>mapped u ->P u/\(Track s ->Track u)).
assert(Lift:forall u v,Yl v=Yl u ->R u ->R v).
{ intros u v E Ru Mv.
assert(Mu:mapped u)by(change(mapped(Yl u));rewrite<-E;exact Mv).
destruct(Ru Mu)as(Pu&Ju);split.
2:{ intros First;destruct(Ju First)as(A&B&L&Fee&St).
refine(conj A(conj B(conj L _))).
exact(same_journal bs msg tx log fence first owns L u v(proj1(proj1(proj1(proj2(proj1 Pu)))))Region
(f_equal(fun z=>(memory z,globals z))E)(f_equal memaddrs E)(f_equal be E)Fee St). }
exact(Same u v Mu(f_equal(fun z=>(memory z,globals z))E)(f_equal memaddrs E)(f_equal be E)Pu). }
refine(YitM s t ret R R Ms(fun _=>conj Initial(fun R=>R))Lift Lift _ _ _ _ Run(YQ _ _ _ _ Run Ms)).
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
exact(fee_links_outside_message sub y bs tx log msg fence first h top owns(proj1 Gr)Region
Ptr Top(proj1 Grow) (table_block_pointer _ _ _ _ Fm) (table_transaction_pointer _ _ _ _ Fm)
Dom B(fun a Bound _=>Keep a Bound)L0(Nm _(or_intror(or_intror(or_intror(or_introl eq_refl)))))Fee St). }
assert(Next:registered_scan_tables y bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\Yby y msg).
{ exact(YGg sub y bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns h top
Mu Gr Ix Region Ptr Top Align Grow Keys Dom B(fun a Bound _=>Keep a ltac:(lia))). }
split.
2:{ pose proof(proj1 Gr)as(h0&_&_&_&H0&_&_&_&Tx&Fm0&Mf&End&_).
pose proof(YlE sub h0 h H0 Ptr)as Eq0;subst h0.
exact(YE8 sub y tx h top Rows0 Ptr Top(proj1 Grow)Dom B ltac:(lia) (fun a Fit=>Keep a ltac:(lia))). }
split;[|split;[exact Next|]].
+split;[|split;[exact Next|split]].
*exact(YOZ written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns sub y h top _ Lay Ix Mu Ptr Top Align Grow Keys Dom B(fun c Fit=>Keep c ltac:(lia))).
*exact(YuD sub y written second h top Pair Ptr Top Align Grow Dom B(fun c _ Fit=>Keep c ltac:(lia))ltac:(lia)).
*pose proof(Yun sub written second h Pair Ptr)as Floor.
intros a Hit;rewrite<- (Words a Hit).
destruct(Outside _ Hit)as[Low|High];[apply Keep;lia|].
apply Hi;exact High.
+split.
*refine(packet_cache_message_write start sub y h top bs pl rows n bo arr tx log buf msg fence first packet 48
Ptr Top Align Grow ltac:(lia)ltac:(lia)ltac:(lia)_ _ Dom B(fun a Bound _=>Keep a ltac:(lia))Cold Cache).
-- apply Nm;right;right;left;reflexivity.
-- intros name[-> | ->];apply Keys;cbn;tauto.
*refine(Yu1 sub y bs tx msg fence first addresses h top 48 ev owns(proj1 Gr)Region
Ptr Top(proj1 Grow)ltac:(lia)ltac:(lia)ltac:(lia)Dom B _(fun a Bound _=>Keep a ltac:(lia))_ Fields).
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

End ClearArea.
End Qcx0.

Module Qcx1.
Import QckJ Qcwr Qa3 QkU QaC Qah Qcjq Q1L QcCt QQL QU Qcjo QY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QXx Qbw QdP Qag Qab QQ QG Qaf QJ Qao Qaa.
Open Scope N_scope.

Import QNR QgI Qbg QcD QN QT QaV Qbq QaU QcR Qbh Qam.
Local Opaque evaluate Yi guestAst.


Import Qtm QOj.

Import SourceSemantics Parameters.
Import QBw Q8S QbIV QbIU QeH QnK QfH Qjd QF1 QbQ QZ Qad Qae Qbh.

Import QpP Qa2 QMo Q6y.

Import QbKC Qcvc Qchz QcvX Qap QbZ.
Import HostMemory.
Import Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qcwl QbIu QcCe QcCE Q0L QdZ.

Import Qcwj QciW QcCs Qnw Qve Qah Qir Qci QaR QeH Qbb QiD.
Theorem cache_authorization_setter(start head u t:S)ls written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns
q args body rt o initial key0(watch:word 64->Prop)child addresses:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ygg head ->
Ya head(strlit "written")written ->Ya head(strlit "set_for")second ->written<>second ->
lreach Ygg head q u ->YN q(strlit "htab_set")args ->
QJ.entry_call u(strlit "htab_set")args body ls rt ->
let entry:=set_locals ls(dec_clock u)in
evaluate(body,entry)=(o,t) ->Yaf o ->
Yo head initial ->w2n initial<=w2n Yz ->
Ya u(strlit "authority")key0 ->w2n fence<=w2n written ->
(forall c,watch c ->w2n c+8<=w2n written \/w2n Yz<=w2n c) ->
YH child ->
let live:=reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second watch child addresses(fun b len=>b=key0/\len=24)in
live entry/\YcU entry tx ->cache_below entry written ->
(live t/\YcU t tx) /\cache_below t written/\
(loop_rollback bs tx log fence entry ->loop_rollback bs tx log fence t).
Proof.
intros M0 Base Global W S0 Dist Lex Here En entry E Fin Init InitCap Key0 FW Outside Fr live
(((Lay& (Sc&Ix) &Tb&Wt) &_& (Cold&Cache) &Fields) &Rows0)Below.
pose proof(Yhjj head u t ls written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns start q args body rt o initial key0
M0 Base Global W S0 Dist Lex Here En E Fin Init InitCap Key0 Lay(conj Sc Ix)Rows0)as RowsT.
destruct(Yhjh head u t ls written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns start q args body rt o initial key0
M0 Base Global W S0 Dist Lex Here En E Fin Init InitCap Key0 Lay(conj Sc Ix))as(Lt& (Sct&Ixt) &Tbt&Kept&Read).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Global(Yac _ _ _ _ Lex)))as Mu.
assert(Me:mapped entry)by exact Mu.
pose proof(Qci.entry_body _ _ _ _ _ _(proj1 Mu)En)as Id;change(body=Yh guestFn_htab_set)in Id;subst body.
destruct(YcNe _ t o(proj1 Me)E Fin)as[ret ->].
pose proof Tb as(hp&a0&b0&H&Al&Cap&Grp).
destruct(YoS _ t hp ret Me H Al Cap E)as(Gk& (stop&Ht&At&Span)).
assert(BG:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals entry)(strlit "bs"))by(apply Gk;left;reflexivity).
assert(TG:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals entry)(strlit "ts"))by(apply Gk;right;left;reflexivity).
destruct(evaluate_invariants _ _ _ _ E)as(Dm&_&Bm&_).
pose proof(Yun entry written second hp Tb H)as Floor.
pose proof(proj1 Sc)as(_&_&_&_&_&_&_&Bs&Tx&_).
destruct(packet_lookup start entry t hp stop written bs pl rows n bo arr tx log buf msg fence first packet owns H Ht At Span Dm Bm BG TG
(Yap _ _(proj1 ws_pointer_after_init)(Yh guestFn_htab_set,entry)(proj1 Me)eq_refl _ _ E)
ltac:(lia)ltac:(lia) (fun a K=>Kept a(or_introl K))Read Below(proj1 Sc)Cold Cache)as(Bt&Ct&Pt).
split.
2:{ split;[exact Bt|].
intros(A&B&L&Fee&St).
refine(conj A(conj B(conj L _))).
refine(fee_links_lookup entry t bs tx log msg fence first hp stop owns(proj1 Sc)H Ht(proj1 Span)
BG TG Dm Bm ltac:(intros;apply Kept;left;lia)Read L _ Fee St).
exact(YbG journal_key _(Ybx journal_key 10)(Yh guestFn_htab_set)
ltac:(vm_compute;reflexivity)entry t _(proj1 Me)E). }
split;[|exact RowsT].
split.
- split;[exact Lt|].
split;[exact(conj Sct Ixt)|split;[exact Tbt|]].
intros a A;rewrite(Kept a(Outside a A));exact(Wt a A).
- split;[exact(conj Sct Ixt)|split;[exact(conj Ct Pt)|]].
refine(YisA entry t bs tx msg fence first addresses hp stop child owns(proj1 Sc)H Ht(proj1 Span)
Dm Bm TG ltac:(intros;apply Kept;left;lia)Read _ Fields).
unfold Yj;apply Kept;right.
destruct Fr as(Lo&Hi&_);change(2952790016<=w2n child)in Lo;change(w2n child+280<=2965299200)in Hi.
change(w2n Yz)with 2952790016;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

End ClearArea.
End Qcx1.

Module Qcx2.
Import Qcjq Q1L QcCx Qcwk QqP Qas Qaj QQ Qbw Qbh Qae QcR Qap QN Qag QT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qau Qah QQ QG Qaf QJ Qao Qaa Qab Qad QaU QbMF QaS Qan Qbu QbJN Q1B Qtm Qbq Qdk Qci.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QdJ Qjp Qxa Qm1 Qax QhQ Qcwm Qcvc QcvV Q3X Qcvb Q9B Qcd QcM QhF QNU.
Import HostMemory.
Import Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qcjs QbMH QbMI Q9y Q88 QRx QaR QeH QLv QBw QMo QGY QZ Qh4 QfP QXC Qaq QY QQL Qjz QbA Qa5 Qn7 QNQ Qbs.
Theorem cache_recovery_step input ctxt s0 k(head x t:S)site(child:word 64)args b ls rt o
(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop)tab:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start site x ->YN site(strlit "recover_authority")args ->
QJ.entry_call x(strlit "recover_authority")args b ls rt ->let entry:=set_locals ls(dec_clock x)in
evaluate(b,entry)=(o,t) ->Yaf o ->
YH child ->owns(n2w 88)(w2n bs+80-88) ->
w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->
YhA start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->
w2n bs<=w2n bo ->w2n bo+72<=w2n tx ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->
let live:=cache_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second
(fun a=>(Yir pl bo a \/auth_band start bs a) \/Yh6 child msg tab a)child in
live entry/\YcU entry tx ->live t/\YcU t tx.
Proof.
intros D start G Here Enter entry Run Fin Fr Pre BsA ArrF BsW Ord Dig Sp Pl Bo Bt Mt Tw live
(((Lay& (Sc&Ix) &Tb&Wt) &_& (Cold&Cache) &Q&Link&Src&Dst) &Rows0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(YbK _ _ _ _ _ _ _ _ _ G Here Enter)as Re.
pose proof(path_mapped _ _ _ _ M Re)as Me.
pose proof Tb as(hp&a0&b0&H&Al&Cap&Grp).
destruct(Yit8 input ctxt s0 k x t site args b ls rt o hp D G Here Enter Run Fin H Cap)as(Low&High&World).
pose proof(YP _ _(proj1 M)_ _ G)as Cx.
pose proof(entry_body _ _ _ _ _ _ Cx Enter)as Id;change(b=YkQ)in Id;subst b.
assert(BaseE:base_addr entry=n2w sourceBase)by exact(eq_trans(YOE _ _ _ _ Re)(Yae _ _ _ D)).
pose proof(Yun entry written second hp Tb H)as Bw.
assert(SrcHp:sourceBase<=w2n hp).
{ destruct(proj1 Grp(auth_row written a0)(or_introl eq_refl))as((L&_) &_).
change(Yx(auth_row written a0))with written in L;lia. }
destruct(Yfl5 entry t hp o(proj1 Me)BaseE H SrcHp Al Cap Run(YY1 o Fin))as(top&Ht&At&Sp1&Sp2).
pose proof(YfwI entry t o(proj1 Me)Run)as Names.
destruct(evaluate_invariants _ _ _ _ Run)as(Dm&_&Bm&_).
pose proof(proj1 Sc)as RT.
pose proof RT as(h1&_&_&_&H1&_&_&L1&L2&L3&L4&L5&Gbs&Gts&_).
pose proof(YlE entry h1 hp H1 H)as E1;subst h1.
assert(Band:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a).
{ intros a Lo Hi;apply Low;[lia|intros d Hd;pose proof(Dig _ Hd);lia|exact Hi]. }
destruct(YfwL entry t written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns hp top(w2n bs)
Lay Ix Me H Ht At(conj Sp1 Sp2)
(fun old fresh warm _ _ _ Gr a C=>YWh entry bs tx msg fence first hp owns old fresh warm RT Pre H Gr a C)
ltac:(lia)BsA BsW Ord Names Dm Bm(fun a Lo Hi=>Band a ltac:(lia)Hi))as(Lt&Ixt).
pose proof Lt as(ht&at0&bt0&Xt&_&_&_&_&_&_&_&RCt&_).
pose proof(Yei t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns _ RCt)as Next.
split;[|exact(Yhjn entry t bs tx msg fence first owns hp top RT Pre Rows0 H Ht Sp1 ltac:(lia)Dm Bm(fun a Lo Hi=>Band a ltac:(lia)Hi))].
split;[split;[exact Lt|split;[exact(conj Next Ixt)|split]]|].
- exact(YuD entry t written second hp top Tb H Ht At(conj Sp1 Sp2)Dm Bm(fun a Wa Ha=>Band a ltac:(lia)Ha)Ord).
- intros a W;rewrite<-(Wt a W).
destruct(auth_band_cases start bs pl bo child msg tab a W)as[Wold|(EndA&SpA&DigA&NibA)];clear W;[rename Wold into W|].
2:{ apply Low;[exact SpA|exact DigA|lia]. }
destruct(Y2p child msg tab hp pl bo a Fr ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)W)as[Fit|Up];[|exact(High _ Up)].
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
pose proof Cache as(w&item&owner&bytes&_&_&_&_&Work&Place&Live0&_).
destruct Work as(Front&_& (digits&Hp&Early) &_).
pose proof Live0 as(h0&Ptr&_&_&_&Name& (_&Slot) &_&Room&_).
assert(Below:forall a,w2n w<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a).
{ intros a Lo Hi;apply Low;[lia| |exact Hi].
intros d Hd;pose proof(YlE _ digits d Hp Hd)as ->;lia. }
pose proof(Names(strlit "ts") (or_intror(or_introl eq_refl)))as Ts.
split.
+exact(proj2(packet_interval start entry t hp top bs pl rows n bo arr tx log buf msg fence first packet owns w H Ht At
(conj Sp1 Sp2)Dm Bm(Names _(or_introl eq_refl))Ts World Name Below RT Cold Cache)).
+destruct(YTC entry t bs tx msg fence first owns hp RT Pre H Q Dm Bm Ts(fun a Lo Hi=>Band a ltac:(lia)Hi))as(Storage&Rows).
split;[exact(conj Storage(ex_intro _ top(conj Ht(Yhqg t tx hp top Rows Sp1))))|].
split.
*unfold Yj in*;rewrite High;[exact Link|].
destruct Fr as(Lo&Hi&_);change(w2n child+280<=2965299200)in Hi.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
*assert(Same:forall j,j<=168 ->Yj t msg j=Yj entry msg j).
{ intros j Hj;unfold Yj;apply Band;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
rewrite(Same 16 ltac:(lia)),(Same 32 ltac:(lia));auto.
Qed.

End ClearArea.
End Qcx2.

Module Qcx3.
Import Qcjq Q1L QcCx Qcwl QcCv Qcwk QqP Qcx2 QbiN QbIY QbEI Q1B QdA QaR Qas Qaj QQ Qbw Qbh Qae QcR Qap QN Qag QT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qau Qah QQ QG Qaf QJ Qao Qaa Qab Qad QaU QbMF QaS Qan Qbu QbJN Q1B Qtm Qbq Qdk Qci.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QdJ Qjp Qxa Qm1 Qax QhQ Qcwm Qcvc QcvV Q3X Qcvb Q9B Qcd QcM QhF QNU.
Import HostMemory.
Import Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qcjs QbMH QbMI Q9y Q88 QRx QaR QeH QLv QBw QMo QGY QZ Qh4 QfP QXC Qaq QY QQL Qjz QbA Qa5 Qn7 QNQ Qbs.
Theorem cache_authority_seed input ctxt s0 k(head x t:S)site(child:word 64)args b ls rt rv
(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop)tab:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start site x ->YN site(strlit "recover_authority")args ->
QJ.entry_call x(strlit "recover_authority")args b ls rt ->let entry:=set_locals ls(dec_clock x)in
evaluate(b,entry)=(Some(panSem.Return rv),t) ->rv<>ValWord(n2w 0) ->
YH child ->owns(n2w 88)(w2n bs+80-88) ->
w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->
YhA start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->
w2n bs<=w2n bo ->w2n bo+72<=w2n tx ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->
let live:=cache_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second
(fun a=>(Yir pl bo a \/auth_band start bs a) \/Yh6 child msg tab a)child in
live entry/\YcU entry tx ->exists key,Yo entry key/\rv=ValWord key/\reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second
(fun a=>(Yir pl bo a \/auth_band start bs a) \/Yh6 child msg tab a)child owns(fun p len=>p=key/\len=24)t/\
YcU t tx/\Y7 t bs tx msg fence first(YjX owns key) /\
Yb5 20(YjX owns key)key.
Proof.
intros D start G Here Enter entry Run Nz Fr Pre BsA ArrF BsW Ord Dig Sp Pl Bo Bt Mt Tw live Seed.
pose proof(cache_recovery_step input ctxt s0 k head x t site child args b ls rt _ written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns tab D G Here Enter Run I Fr Pre BsA ArrF BsW Ord Dig Sp Pl Bo Bt Mt Tw Seed)as(Final&RowsT).
destruct Seed as[Seed Rows0].
pose proof Seed as((Lay& (Sc&Ix) &Tb&Wt) &_& (Cold&Cache) &Q&Link&Src&Dst).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(YbK _ _ _ _ _ _ _ _ _ G Here Enter)as Re.
pose proof(path_mapped _ _ _ _ M Re)as Me.
pose proof Tb as(hp&a0&oldb&H&Al&Cap&Grp).
destruct(Yit8 input ctxt s0 k x t site args b ls rt _ hp D G Here Enter Run I H Cap)as(Low&High&World).
pose proof(YP _ _(proj1 M)_ _ G)as Cx.
pose proof(entry_body _ _ _ _ _ _ Cx Enter)as Id;change(b=YkQ)in Id;subst b.
assert(BaseE:base_addr entry=n2w sourceBase)by exact(eq_trans(YOE _ _ _ _ Re)(Yae _ _ _ D)).
pose proof(Yun entry written second hp Tb H)as Bw.
assert(SrcHp:sourceBase<=w2n hp).
{ destruct(proj1 Grp(auth_row written a0)(or_introl eq_refl))as((L&_) &_).
change(Yx(auth_row written a0))with written in L;lia. }
destruct(Yfl5 entry t hp(Some(panSem.Return rv))(proj1 Me)BaseE H SrcHp Al Cap Run(YY1(Some(panSem.Return rv))I))as(top&Ht&At&Sp1&Sp2).
pose proof(YfwI entry t _(proj1 Me)Run)as Names.
destruct(evaluate_invariants _ _ _ _ Run)as(Dm&_&Bm&_).
pose proof(proj1 Sc)as RT.
pose proof RT as(h1&_&_&_&H1&_&_&L1&L2&L3&L4&L5&Gbs&Gts&_).
pose proof(YlE entry h1 hp H1 H)as E1;subst h1.
assert(Band:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a).
{ intros a Lo Hi;apply Low;[lia|intros d Hd;pose proof(Dig _ Hd);lia|exact Hi]. }

destruct(YfXv entry t hp rv Me H Al Cap Run Nz)as(Erv&Hz&B1&B2).
pose proof(YlE _ top(Yab hp(n2w 24))Ht Hz)as Etop;rewrite<-Etop in B1,B2,Hz.
destruct(YfXq start entry t rv M(Yae _ _ _ D)Re Run Nz)as(gate&key2&_&Ek&_&_&_&_&_&Words).
rewrite Erv in Ek;injection Ek as<-.
assert(Ex:YfqV written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns entry hp).
{ apply(YfqZ written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns entry hp Lay).
intros h row Ph Ready _ b0 len Seg.
rewrite(YlE entry h hp Ph H)in Ready.
destruct(Yda entry hp row b0 len Ready Seg)as(_&Le);unfold YU;right;exact Le. }
destruct(Yhjl entry t written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns hp top(w2n bs)
Ex Ix Me H Ht At(conj Sp1 Sp2)
(fun old fresh warm _ _ _ Gr a C=>YWh entry bs tx msg fence first hp owns old fresh warm RT Pre H Gr a C)
ltac:(lia)BsA BsW Ord Names Dm Bm(fun a Lo Hi=>Band a ltac:(lia)Hi))as(Lt&_).
exists hp;split;[exact H|split;[exact Erv|split;[exact(conj(conj Lt(proj2(proj1 Final)))(proj2 Final))|split;[exact RowsT|split]]]].
- exact(YgrE entry t bs tx msg fence first hp _ owns RT Pre H Hz At B1 B2
(Names _(or_introl eq_refl))(Names _(or_intror(or_introl eq_refl)))Dm Bm(fun a Lo Hi=>Band a ltac:(lia)Hi)).
- split;[pose proof(w2n_lt top);lia|].
intros a A;exists hp,24;split;[right;auto|exact(Words a A)].
Qed.

End ClearArea.
End Qcx3.

Module Qcx4.
Import Qcwr Qcjt QcjV Qcwh QgG Qaz QaW QaQ Qcjq Q1L QcCx Qcwk QqP Qcwl QiD QbG QU Qao Qcx2 QbiN QbIY QbEI Q1B QdA QaR Qas Qaj QQ Qbw Qbh Qae QcR Qap QN Qag QT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qau Qah QQ QG Qaf QJ Qao Qaa Qab Qad QaU QbMF QaS Qan Qbu QbJN Q1B Qtm Qbq Qdk Qci.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QdJ Qjp Qxa Qm1 Qax QhQ Qcwm Qcvc QcvV Q3X Qcvb Q9B Qcd QcM QhF QNU.
Import HostMemory.
Import Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qcjs QbMH QbMI Q9y Q88 QRx QaR QeH QLv QBw QMo QGY QZ Qh4 QfP QXC Qaq QY QQL Qjz QbA Qa5 Qn7 QNQ Qbs.

Import Q0L Qcx3 QRc QbMC QaB QHu Qm6 Qcwn QaA Qar QxU Qc6 Qgj.
Theorem cache_warm_capture input ctxt s0 k(head x z t:S) (child:word 64)b ls rt rv p loc sh o
(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop)tab:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YlH x ->
QJ.entry_call x(strlit "recover_authority")[Ysk]b ls rt ->let entry:=set_locals ls(dec_clock x)in
evaluate(b,entry)=(Some(panSem.Return rv),z) ->rv<>ValWord(n2w 0) ->
YH child ->owns(n2w 88)(w2n bs+80-88) ->
w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->
YhA start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->
w2n bs<=w2n bo ->w2n bo+72<=w2n tx ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->
let live:=cache_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second
(fun a=>(Yir pl bo a \/auth_band start bs a) \/Yh6 child msg tab a)child in

(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->owns b len) ->
w2n written+88<=w2n second ->Yj head msg 152=Word tab ->Yj head tab 72=Word(n2w 0) ->
Yj head child 168=Word tab ->
let u:=set_var(strlit "rec")rv(set_locals(locals x)z)in
FLOOKUP(globals u)(strlit "ev")=Some(ValWord child) ->
QJ.entry_call u(strlit "warm_address")[Var Local(strlit "rec")]p loc sh ->
let call:=set_locals loc(dec_clock u)in evaluate(p,call)=(o,t) ->Yaf o ->
live x/\YcU x tx ->exists key,rv=ValWord key/\
reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first(YjX owns key)written second
(fun a=>(Yir pl bo a \/auth_band start bs a) \/Yh6 child msg tab a)child owns(fun p len=>p=key/\len=24)t/\YcU t tx/\Yb5 20(YjX owns key)key/\
(loop_rollback bs tx log fence x ->loop_rollback bs tx log fence t).
Proof.
intros D start G Enter entry Run Nz Fr Pre BsA ArrF BsW Ord Dig Sp Pl Bo Bt Mt Tw live Sub Order Link Free TabHead u Ev En call Eval Fin(Old&Rows0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M G)as Mx.
assert(Here:YN YlH(strlit "recover_authority")[Ysk])by(destruct selection_ast as(_&_& ->&_);split;reflexivity).
assert(Own:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
assert(Same:forall s y,mapped s ->Yy y=Yy s ->memaddrs y=memaddrs s ->be y=be s ->live s ->live y).
{ exact(loop_live_same start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second
(fun a=>(Yir pl bo a \/auth_band start bs a) \/Yh6 child msg tab a)child Own Order Fr). }
destruct(cache_authority_seed input ctxt s0 k head x z YlH child[Ysk]b ls rt rv written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns tab
D G Here Enter Run Nz Fr Pre BsA ArrF BsW Ord Dig Sp Pl Bo Bt Mt Tw(conj(Same x entry Mx eq_refl eq_refl eq_refl Old)Rows0))
as(key&Ptr&Erv&Recovered&RowsZ&RT&Q).
set(watch:=(fun a=>(Yir pl bo a \/auth_band start bs a) \/Yh6 child msg tab a)).
set(Ex:=fun(p:word 64)(len:N)=>p=key/\len=24).
pose proof(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second watch child owns Ex Own Order Fr)as Transport.
pose proof(Transport z call(YQ _ _ _ _ Run Mx)eq_refl eq_refl eq_refl Recovered)as Seed.
assert(Mc:mapped call)by exact(YQ _ _ _ _ Run Mx).
destruct(Ydh u _ _ p loc sh _ _ _ 0%nat(strlit "addr")(Var Local(strlit "rec"))(proj1 Mc)En warm_address_lookup eq_refl eq_refl)
as(arg& -> &A&K).
unfold u in A;cbn[eval lookup_kvar set_var set_locals locals]in A;rewrite FLOOKUP_UPDATE,Erv in A;injection A as<-.
destruct(YfwA call t o(proj1 Mc)Eval Fin)as(ret& ->).
rewrite(proj1 warm_address_facts)in Eval.
pose proof(fun Hf=>YaD _ _ call t ret Hf Eval)as RS;destruct(RS eq_refl)as(mid&SetRun&EndRun).
destruct(YQe warm_addresses call mid None(proj1 Mc)SetRun I)as(pb&ll&rr&v&fin&Callee&Body& ->).
destruct(Yz6 call warm_addresses pb ll rr(proj1 Mc)Callee)as(-> &holder&dst&actual& (Hg&Dom&Slot&Dst&Key&Val) &Actual).
change(FLOOKUP(globals u)(strlit "ev")=Some(ValWord holder))in Hg;rewrite Ev in Hg;injection Hg as<-.
change(Ya call(strlit "addr")actual)in Actual;fold call in K;unfold Ya in Actual,K;rewrite K in Actual;injection Actual as<-.
assert(SlotHead:Yj call child 168=Word tab).
{ unfold Yj;rewrite(proj2(proj2(proj2(proj1 Seed))))by(right;left;left;reflexivity);exact TabHead. }
change(Yj call child 168=Word dst)in Slot;rewrite SlotHead in Slot;injection Slot as<-.
set(sub:=set_locals ll(dec_clock call)).
assert(Full:Y7 sub bs tx msg fence first(YjX owns key)).
{ pose proof RT as(hz&_&_&_&Hz&Az&Lz&_).
destruct(Yzg z bs tx msg fence first hz _ RT Hz)as(os&fs&wm&_&_&_&_&Frame).
exact(Frame sub hz Hz Az(conj(N.le_refl _)Lz)eq_refl eq_refl eq_refl eq_refl(fun _ _=>eq_refl)). }
set(R:=YjX owns key).
assert(Inc:forall b0 len,owns b0 len ->R b0 len)by(intros;left;assumption).
set(Ext:=reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first R written second watch child owns Ex).
assert(Init:Ext sub)by exact(reserve_loop start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second watch child owns Ex sub R
(Transport call sub Mc eq_refl eq_refl eq_refl Seed)Full).
pose proof(loop_warm_mark start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet endp R child owns head written second tab Ex
sub fin key(n2w 1)v R Mc Fr(fun b0 len H=>Inc b0 len(Sub b0 len H))Pl Bt Link Free Full Q Dst Key Val Body(conj Init RowsZ))as(Final&RowsF).
pose proof(YQ _ _ _ _ Body Mc)as Mf.
destruct(evaluate_invariants _ _ _ _ EndRun)as(Dm&_&Bm&_).
assert(Exit:Ext t).
{ exact(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first R written second watch child owns Ex
(Inc _ _ Own)Order Fr fin t Mf(Yf5(fun _=>false)ltac:(intros f Bad;discriminate Bad)(panLang.Return(panLang.Const(n2w 0)))eq_refl(set_locals(locals call)fin)t _(proj1 Mf)EndRun)Dm Bm Final). }
pose proof(Yf5(fun _=>false)ltac:(intros f Bad;discriminate Bad)(panLang.Return(panLang.Const(n2w 0)))eq_refl(set_locals(locals call)fin)t _(proj1 Mf)EndRun)as Read.
exists key;refine(conj Erv(conj Exit(conj(YA7 fin t tx RowsF(f_equal fst Read)(f_equal snd Read)Dm Bm)(conj Q _)))).
intros Track.
pose proof(Same x entry Mx eq_refl eq_refl eq_refl Old)as LiveE.
pose proof(proj1(proj1(proj1(proj2 LiveE))))as Group.
assert(InitJ:loop_rollback bs tx log fence entry).
{ destruct Track as(A&B&L&Fee&St).
refine(conj A(conj B(conj L _))).
exact(same_journal bs msg tx log fence first owns L x entry(proj1(proj1(proj1(proj2 Old))))Own eq_refl eq_refl eq_refl Fee St). }
destruct(recovery_rollback input ctxt s0 k x z YlH[Ysk]b ls rt(Some(panSem.Return rv))bs pl tx log msg fence first written second owns
D G Here Enter Run I Pre ltac:(apply Sub;left;left;apply active_key_region)Dig Sp Pl Group
(proj1(proj2(proj2(proj1 LiveE))))InitJ)as(A&B&L&Fee&St).
refine(conj A(conj B(conj L _))).
destruct(same_journal bs msg tx log fence first R L z sub RT(Inc _ _ Own)eq_refl eq_refl eq_refl Fee St)as(Fs&Ss).
assert(MsgSlot:Yj sub msg 152=Word tab).
{ unfold Yj;rewrite(proj2(proj2(proj2(proj1 Init))))by(right;left;right;left;reflexivity);exact Link. }
destruct(mark_fee_links sub fin bs tx msg fence first R log None(Build_record_table 152 20 24 4)tab key(n2w 1)v
Full ltac:(now left)I MsgSlot Mc Dst Key Val Body
ltac:(apply Inc;apply Sub;left;left;left;left;split;reflexivity) (Inc _ _ Own)I
ltac:(apply Inc;apply Sub;left;left;right;split;reflexivity)
ltac:(apply Inc;apply Sub;left;left;left;right;right;right;left;right;split;reflexivity)
Fs Ss)as(Ff&Sf).
exact(same_journal bs msg tx log fence first R L fin t(proj1(proj1(proj1(proj2 Final)))) (Inc _ _ Own)Read Dm Bm Ff Sf).
Qed.

End ClearArea.
End Qcx4.

Module Qcx5.
Import QZN QSt QHL QMP QaC QkU Qf7 Qcjq Q1L QcCt QcCx QcDZ QcCv Qcwk QqP Qcwl QNU QXC Qa3 Qau Qaj QbMH Qfc Qag Qnc Qda Qao.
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
Import Qaz Qcc Qcr QeQ QY Qan.
Open Scope N_scope.

Import alignment.
Import Qez Qb1 Qar Qe9 Qh5 Qcj Qb9 Qas QbA Qbb Qmt Qic Qbs QaW Qem Qkp Qes Qcl Qnl QkX Qaq QeR Qad QaI Qyk QaA QaQ Qkk QB1 QlP QNM Qa5 QU Qaa QQ QN QT Qaf QJ QaH QY QaO QbQ QbR Qje QdV Qbj QaR QaC QgO Qdf Qbd Qbt QcF Qdc QmQ Qd7 QiC Qb2w QcJ Qb2y QCR QTd Qab Qac QZa Qb3l QVL QiI Qb3m QFr QEP QiX QsI QdA QbG QZ Qae.
Import panLang.
Import QYg Qbg Qeu QB9 QVj Qag Qbp QZ.

Import QJ5 QiD Qb6 QcM Ql7 Qol QhF Qir QcvW Qn7 Q3X QfJ Qcq Qah QdC QbKu QqP QcL.
Import HostMemory.
Import Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.

Import Qchs QcG9 Qh4 Q1e Qaj Qcd Qd0 Qai QG.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import QN.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QcG7 QaV QA4 QbI Qau Qb3j Q1e QR7 Qh4 QcJ QT QG QQ QJ Qaf Qab Qad QgE Qaq Qar QaA QbG.
Open Scope N_scope.

Import SourceSemantics.
Import Qb3O Qb3N Qcw Qai Qd0 Qan QaR Qgo QcB Qf7 Qgg Qaa Qao Qbq QU Qae Qb1.
Import panProps.

Import Qb3M Qaj QiD.
Import finite_map.
Import string.
Import mlstring.
Import Qbs QCR Qb3l QdA QsI QcI Qbp.
Import panLang.
Import QgI QS7 Q8Q QNR QdP Qbw Qb3k QYg QTd Qas Qa5.
Local Opaque evaluate Yi guestAst.

Import QcG9 QYg QbKu QcGA.

Import Qcvc Qcvb QcvV Qb9I Qb3L Qa8 Qf8 QbHx QaF3 Qe3 Qdk Qap Qae Q9B Qb3k Qd0 Qcjs QbMH QbMI Q9y Q88 QRx QaR QeH QLv QZ Qh4 QfP QXC Qaq QY QQL Qjz QbA Qa5 Qn7 QNQ Qbs.

Import Qcwm QZA QGY QOj QBw QMo Qcwr.
Local Example tail_names_checked:
List.forallb(fun key=>call_global_check key(preserves_key key 14)after_block_read)dispatch_names=true.
Proof. vm_compute;reflexivity. Qed.

Theorem loop_witness input ctxt s0 k lower(head after depth entry t:S) (child:word 64)r
(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop)tab(addresses Ex:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
wrapper_packet_origin start lower Yax after msg packet ->
reached QG.entry_call start Yax after ->opened_child_layout after child ->
reached Yax after YaY depth ->Yy depth=Yy after ->
reached YaY depth after_block_read entry ->
evaluate(after_block_read,entry)=(r,t) ->YaW r ->lower<=clock t ->
owns(n2w 88)(w2n bs+80-88) ->
w2n bs+80<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->
Ybc start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->
w2n bs<=w2n bo ->w2n bo+72<=w2n tx ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->
let live:=reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second
(fun a=>(Yir pl bo a \/auth_band start bs a) \/Yh6 child msg tab a)child addresses Ex in
live entry/\YcU entry tx ->(live t/\YcU t tx) /\
(owns(YE bs)64 ->w2n bs+80<=w2n(YE bs) ->
w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->
Yeg tx log entry ->Yo3 entry tx fence ->
Yeg tx log t/\Yo3 t tx fence).
Proof.
intros D start U Pa Origin Root(Fr&_&rec0&Cur&Ahead)At Same Rel Run Flow Cut Pre BsA ArrF BsW Ord Npl Sp Pl Bo Bt Mt Tw live
(((Lay& (Sc&Ix) &Tb&Wt) &_& (Cold&Cache) &Q&Link&Src&Dst) &Rows0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(Yn _ _ _ _ _ _ Root At)as To.
pose proof(Yn _ _ _ _ _ _ To Rel)as Hit.
pose proof(path_mapped _ _ _ _ M Hit)as Me.
pose proof(proj1 Me)as Code.
destruct(Y2b entry t r Code Run Flow)as[v ->].
pose proof Tb as(hp&a0&b0&H&Al&Cap&Grp).
pose proof(Yun entry written second hp Tb H)as Bw.
pose proof(proj1 Sc)as RT.
pose proof RT as(h1&_&_&_&H1&_&_&L1&L2&L3&L4&L5&Gbs&Gts&_).
pose proof(YlE entry h1 hp H1 H)as E1;subst h1.
pose proof Cache as(w&item&owner&bytes&_&_&_&_&Work&Place&Live0&_).
destruct Work as(Front&_&_&nib0&Nib&NibEarly).
assert(Order:Ybc start w)by(intros z Name;rewrite Nib in Name;injection Name as<-;exact NibEarly).
destruct(wrapper_path_nibble input ctxt s0 k lower Yax after msg packet after_block_read entry w D Origin
(Yn _ _ _ _ _ _ At Rel)Order)as(nib&Bound&Gap).
destruct(wrapper_path_nibble input ctxt s0 k lower Yax after msg packet after_block_read entry pl D Origin
(Yn _ _ _ _ _ _ At Rel)Npl)as(nib1&Name1&GapPl).
rewrite Bound in Name1;injection Name1 as<-.
pose proof Live0 as(h0&Ptr&_&_&_&Name& (_&Slot) &_&Room&_).
assert(Le:w2n w<=w2n bs).
{ destruct Place as(_&_&_&a&_&_&_&_&Value&Span&_).
unfold Yj in Slot;rewrite Value in Slot;injection Slot as ->;lia. }
pose proof(Y4q input ctxt s0 k entry t lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet endp nib v owns
Pre D Hit Bound ltac:(lia)ltac:(lia)ltac:(lia)U Pa Sc Run Cut)as Grt.
pose proof(proj1 Grt)as(top&_&_&_&Ht&Atop&Sp2&_).
destruct(Yho after_block_read entry t(w2n hp)v Code eq_refl eq_refl eq_refl
(ex_intro _ hp(conj H(conj(N.le_refl _)Cap)))Run)as(next&Hn&Grow).
unfold Yo in Ht;rewrite Ht in Hn;injection Hn as<-.
pose proof(proj1 Grow)as Sp1.
destruct(evaluate_invariants _ _ _ _ Run)as(Dm&_&Bm&_).
assert(Names:forall key,List.In key dispatch_names ->FLOOKUP(globals t)key=FLOOKUP(globals entry)key).
{ intros key I;pose proof(proj1(List.forallb_forall _ _)tail_names_checked key I)as Check;cbv beta in Check.
exact(YbG key _(Ybx key 14)after_block_read Check entry t _ Code Run). }
pose proof(Yap _ _(proj1 ws_pointer_after_init) (after_block_read,entry)Code eq_refl _ _ Run)as World.
assert(Keep:forall a,w2n nib+64<=w2n a ->w2n YG<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a).
{ intros a Low SP Size;apply(YjQ entry t a v Code);[|exact Run].
exact(initialized_witness_word input ctxt s0 k entry t hp nib a lower v D Hit H Cap Size Bound Low SP U Pa Run Cut). }
assert(Band:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a)by(intros;apply Keep;lia).
split.
2:{ intros KeyOwn BsKey KeyLog LogTx Fee St.
assert(Check:List.forallb(Qah.entry_ok journal_key Yqs)(functions guestAst)=true/\
keeps_key journal_key Yqs after_block_read=true)by(vm_compute;split;reflexivity).
refine(fee_links_scratch entry t bs tx log msg fence first hp top owns(YE bs) (w2n pl)
ltac:(lia)BsKey KeyLog KeyOwn Pre RT H Ht Sp1 _ _ Dm Bm(fun a Lw Hi _=>Band a Lw Hi)LogTx
(Yap _ _(proj1 Check)(after_block_read,entry)Code(proj2 Check)_ _ Run)Fee St);
apply Names;cbn;tauto. }
destruct(YES _ depth(proj1 M)To)as(_&rec&Record&Order0).
rewrite(f_equal snd Same:globals depth=globals after),Cur in Record;injection Record as<-.
destruct(Y2H depth entry _(YP _ _(proj1 M)_ _ To)Order0 Rel)as(fp&sp&Fp&Spp&Range).
assert(High:forall a,w2n child<=w2n a ->memory t a=memory entry a).
{ intros a Hi;pose proof(proj1 Fr);change(w2n hp<=scratchStart)in Cap.
exact(Ye0Z input ctxt s0 k entry t v nib a hp sp lower D Hit ltac:(lia)H Cap Spp ltac:(lia)U Pa Cut Bound ltac:(lia)Run). }
destruct(Yhjl entry t written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns hp top(w2n bs)
Lay Ix Me H Ht Atop(conj Sp1 Sp2)
(fun old fresh warm _ _ _ Gr a C=>YWh entry bs tx msg fence first hp owns old fresh warm RT Pre H Gr a C)
ltac:(lia)ltac:(lia)BsW Ord Names Dm Bm(fun a Lo Hi=>Band a ltac:(lia)Hi))as(Lt&Ixt).
pose proof Lt as(ht&at0&bt0&Xt&_&_&_&_&_&_&_&RCt&_).
pose proof(Yei t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns _ RCt)as Next.
split;[|exact(Yhjn entry t bs tx msg fence first owns hp top RT Pre Rows0 H Ht Sp1 ltac:(lia)Dm Bm(fun a Lo Hi=>Band a ltac:(lia)Hi))].
split;[split;[exact Lt|split;[exact(conj Next Ixt)|split]]|].
- exact(YuD entry t written second hp top Tb H Ht Atop(conj Sp1 Sp2)Dm Bm(fun a Wa Ha=>Band a ltac:(lia)Ha)Ord).
- intros a W;rewrite<-(Wt a W).
destruct(auth_band_cases start bs pl bo child msg tab a W)as[Wold|(EndA&SpA&DigA&NibA)];clear W;[rename Wold into W|].
2:{ destruct(wrapper_path_nibble input ctxt s0 k lower Yax after msg packet after_block_read entry a D Origin
(Yn _ _ _ _ _ _ At Rel)NibA)as(na&Na&GapA).
rewrite Bound in Na;injection Na as<-;apply Keep;lia. }
destruct(Y2p child msg tab hp pl bo a Fr ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)W)as[Fit|Up].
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
+exact(proj2(packet_interval start entry t hp top bs pl rows n bo arr tx log buf msg fence first packet owns w H Ht Atop
(conj Sp1 Sp2)Dm Bm(Names _(or_introl eq_refl))Ts World Name Below RT Cold Cache)).
+destruct(YTC entry t bs tx msg fence first owns hp RT Pre H Q Dm Bm Ts(fun a Lo Hi=>Band a ltac:(lia)Hi))as(Storage&Rows).
split;[exact(conj Storage(ex_intro _ top(conj Ht(Yhqg t tx hp top Rows Sp1))))|].
split.
*unfold Yj in*;rewrite High;[exact Link|].
destruct Fr as(Lo&Hi&_);change(w2n child+280<=2965299200)in Hi.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
*assert(SameJ:forall j,j<=168 ->Yj t msg j=Yj entry msg j).
{ intros j Hj;unfold Yj;apply Band;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
rewrite(SameJ 16 ltac:(lia)),(SameJ 32 ltac:(lia));auto.
Qed.

End ClearArea.
End Qcx5.

Module Qcx6.
Import QHL QMP QSt Qcwh QaC QkU Qaz QZN Qcjq Q1L QcCt QcCx QcDZ QcDM Qcwk QqP Qcwl Qah Qao.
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
Import Qaz Qcc Qcr QeQ QY Qan.
Open Scope N_scope.

Import alignment.
Import Qez Qb1 Qar Qe9 Qh5 Qcj Qb9 Qas QbA Qbb Qmt Qic Qbs QaW Qem Qkp Qes Qcl Qnl QkX Qaq QeR Qad QaI Qyk QaA QaQ Qkk QB1 QlP QNM Qa5 QU Qaa QQ QN QT Qaf QJ QaH QY QaO QbQ QbR Qje QdV Qbj QaR QaC QgO Qdf Qbd Qbt QcF Qdc QmQ Qd7 QiC Qb2w QcJ Qb2y QCR QTd Qab Qac QZa Qb3l QVL QiI Qb3m QFr QEP QiX QsI QdA QbG QZ Qae.
Import panLang.
Import QYg Qbg Qeu QB9 QVj Qag Qbp QZ.

Import QJ5 QiD Qb6 QcM Ql7 Qol QhF Qir QcvW Qn7 Q3X QfJ Qcq Qah QdC QbKu QqP QcL.
Import HostMemory.
Import Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.

Import Qchs QcG9 Qh4 Q1e Qaj Qcd Qd0 Qai QG.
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
Import QGY QG QT QN QU QQ QJ Qaf Qaa Qaj Qau QnS Qca Qa9 Qby Qgx Qbk Qkd QaT QbV Qao Qbv QgG QaL Qfc Qh4 QcR Q30 Qb3J QiD QgZ Qa8 QdI Qam QdW QaR QeH QfH QaA Qaq Qad QfP QbG Qar QZ QY Qab Qb1 Qbs Qaz QgE QcJ QaU Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QaW Qbb Qaq Qas QaQ QU Qad QsI Qb9 Qbt Qcj QbA.

Import Qcvc Qcvb Qchz Q30 Qb3J Qa8 Q9B QTd Qa5 Qap Qae QDn Qcvd QS7 QxU Qao Qbq Qcw Qb3f Qcvj Qcwm Qcwr QcCQ QBw QMo QQL Qjz QUE QXC Q6y Qtm QNU.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (head:S) (written second tab:word 64) (addresses Ex:word 64->N->Prop).
Local Abbreviation P:=(fun u=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second
(fun a=>(Yir pl bo a \/auth_band start bs a) \/Yh6 ev msg tab a)ev addresses Ex u/\YcU u tx).
Local Abbreviation base:=(Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).


Theorem authorization_key_write(s t:S):
mapped s ->YH ev ->(forall b len,base b len ->owns b len) ->
w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
w2n arr+128<=floor ->w2n tx<=w2n written ->w2n written<=w2n second ->
w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->w2n(YE bs)+52<=w2n bo ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a ->memory t a=memory s a) ->
P s ->P t.
Proof.
intros Me Fr Sub KeyArr Tx ArrF TW Ord Pl BoTx KeyBo Mt Tab Gl Dm Bm Around(((Lay& (Sc&Ix) &Tb&Wt) &Seed) &Rows0).
pose proof(storage_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s t Me Fr Sub KeyArr Tx Gl Dm Bm Around Seed)as Final.

pose proof Tb as(hp&a0&b0&H&Al&Cap&Grp).
pose proof(proj1 Sc)as RT.
pose proof RT as(h1&_&_&_&H1&_&_&L1&L2&L3&L4&L5&Gbs&Gts&_).
pose proof(YlE s h1 hp H1 H)as E1;subst h1.
assert(OwnKb:owns(YE bs)64)by(apply Sub;left;left;apply active_key_region).
assert(Lo:w2n bs+80<=w2n(YE bs))by(apply YlF;lia).
assert(Hi:w2n(YE bs)+64<=w2n tx)by lia.
assert(Ht:Yo t hp)by(unfold Yo;now rewrite Gl).
assert(Names:forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k)
by(intros k _;rewrite Gl;reflexivity).
destruct(YhkU s t written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns hp hp(YE bs)
Lay Ix Me H Ht Al(conj(N.le_refl _)Cap)
(fun old fresh warm _ _ _ G a C=>Yhj5 s bs tx msg fence first hp _ owns old fresh warm RT OwnKb Lo Hi H G a C)
ltac:(lia)ltac:(lia)ltac:(lia)Ord Names Dm Bm(fun a _ Ho=>Around a ltac:(lia)))as(Lt&Ixt).
split;[|exact(Yhkp s t bs tx msg fence first owns(YE bs)64 hp hp RT OwnKb Hi ltac:(lia)Rows0 H Ht(N.le_refl _)Dm Bm(fun a _ Ho=>Around a ltac:(lia)))].
split;[|exact Final].
split;[exact Lt|split;[exact(proj1 Final)|split]].
- refine(YuD s t written second hp hp Tb H Ht Al(conj(N.le_refl _)Cap)Dm Bm _ Ord);intros a Wa Ha;apply Around;right;lia.
- intros a W;rewrite<-(Wt a W);apply Around.
destruct(auth_band_cases start bs pl bo ev msg tab a W)as[Wold|(EndA&SpA&DigA&NibA)];clear W;[rename Wold into W|].
2:{ left;lia. }
pose proof(Yun s written second hp Tb H).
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
Local Abbreviation Track:=(loop_rollback bs tx log fence).
Definition loop_set_sites lower(body:prog 64)(call:S):=
(forall u o t,reached body call after_block_read u ->evaluate(after_block_read,u)=(o,t) ->
YaW o ->lower<=clock t ->P u ->P t/\(Track u ->Track t)) /\
(forall tab xs u p loc sh o t,reached body call(Yku tab)u ->
YN(Yku tab) (strlit "htab_set")xs ->
QJ.entry_call u(strlit "htab_set")xs p loc sh ->
let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(o,t) ->Yaf o ->lower<=clock t ->P sub ->P t/\(Track sub ->Track t)).

Theorem loop_key_sites lower(origin:S)body call:
mapped origin ->FLOOKUP(globals origin)sk_key=Some(ValWord(YE bs)) ->
reached Ycs origin body call ->mapped call ->
YH ev ->(forall b len,base b len ->owns b len) ->
w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
w2n arr+128<=floor ->w2n tx<=w2n written ->w2n written<=w2n second ->
w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->w2n(YE bs)+52<=w2n bo ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->
loop_set_sites lower body call ->
loop_read_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev head written second
(fun a=>(Yir pl bo a \/auth_band start bs a) \/Yh6 ev msg tab a)addresses Ex body call.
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
{ rewrite(proj2(Yak _ _ Stable _ _ _ _(proj1 M0) (eq_refl:keeps_key sk_key Ydj Ycs=true)
(Yn _ _ _ _ _ _ At Visit)));exact Key0. }
pose proof(proj1(proj1(proj1(proj2(proj1 Seed)))))as(h&old&fresh&warm&Ptr&A&Max&BsEnd&TxEnd&Fence&After&Fit&Bs&_).
destruct(YcF x z(strlit "sk_make")args p ls rt r(proj1 M)ltac:(vm_compute;reflexivity)Enter Eval Flow)as[v ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
destruct Enter as(vs&Args&Look&Tick);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
destruct(Yjp en z(YE bs)v(proj1 M)Key ltac:(pose proof(w2n_lt tx);lia)Eval)as(G&W).
destruct(evaluate_invariants _ _ _ _ Eval)as(Dom&_&B&_).
split;[exact(authorization_key_write en z M Rec Sub Early Tx ArrF TW Ord Pl BoTx KeyBo Mt Tab G Dom B W Seed)|].
intros(BsKey&KeyLog&Before&Fee&St).
refine(conj BsKey(conj KeyLog(conj Before _))).
assert(Top:Yo z h)by(unfold Yo;now rewrite G).
refine(fee_links_scratch en z bs tx log msg fence first h h owns(YE bs)0(N.le_0_l _)BsKey KeyLog
_ _(proj1(proj1(proj1(proj2(proj1 Seed)))))Ptr Top(N.le_refl _)ltac:(now rewrite G)ltac:(now rewrite G)
Dom B _ Before ltac:(now rewrite G)Fee St).
- apply Sub;left;left;apply active_key_region.
- apply Sub;left;apply Yka.
- intros;apply W;lia.
Qed.
End Storage.

End ClearArea.
End Qcx6.

Module Qcx7.
Import QZN QSt QHL QMP QaC QkU Qf7 Qcjq Q1L QcCt QQL QckS Qcwk QqP Qcwl.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaU Q91 Qv7 QnP QyC Qqv QPY Qao QcR Qce QbX QI7 QOD Qts QbZ Qbn Qau QoA QnK QeH QfH QBD QaI QiC QcJ QiI QaR QIp QbJh Qh4 QaA QbG Qar QgE QfP Qaq Qe3 QdQ Qks Qbp Qad QY QZ Qae QWn QDQ Qg7 Qjs Qabt Qeh QaF Qb7 QaN Qdk Qaa Qac Qag QaV QJ Qaf QG QQ QN QT Qab QaL Qfc QU Qaj Qai Qbh Qbi Qcf ProtectedGlobal Qah Qa3.
Import QzG Qb3E QbJp QE7 QEp.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QbJo QbJr Qgj QxU Qb3O Qd0 Qan QgZ Qcw QDn Qaz QS7 QaF QbJs QacD QQE QGY QiW Qam Qf8 Qrq QAN QI3 QI9 QbJt QXC QbK9 QbHx QbK0 QbK2 QbJy QacN QQv Qbw QLw QbJv QbJu QbJx QK0 QtT Qb3F QbG Qap QOj QF1 Q6c QUE Qtm QbQ Qjd Qjs Qbq Qc0.

Import QNU QbKC QBw Q8S.

Import QCk Qbu Qah.

Import Qcwm Qcvc QcvX Qchz QbQQ Qbg QiZ.
Import HostMemory.
Import Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Lemma fee_globals {F} f:@YoY f=true ->@global_call F f.
Proof.
intros Fee vs b ls rt Lookup x y r C E.
assert(Env:@QiZ.global_env F(arithmetic_reader 12)).
{ intros g H args q loc ret L u v o Code Run;exact(f_equal snd(YbQ 12 g H args q loc ret L u v o Code Run)). }
assert(Check:globals_check(arithmetic_reader 12)b=true).
{ unfold YoY in Fee;apply orb_true_iff in Fee as[A|A];apply bool_decide_spec in A;subst f.
- assert(Fn:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
rewrite<-C in Lookup.
pose proof(Yai x _ _ _ _ _ _ _ _ C Fn Lookup)as ->;vm_compute;reflexivity.
- assert(Fn:FLOOKUP Yi(strlit "charge_state_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_state_gas,One)))by(vm_compute;reflexivity).
rewrite<-C in Lookup.
pose proof(Yai x _ _ _ _ _ _ _ _ C Fn Lookup)as ->;vm_compute;reflexivity. }
exact(globals_check_sound _ Env b Check x y r C E).
Qed.



Lemma cache_loop_fee(x head t:S)f args body ls rt r frame written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns tab start addresses(Ex:word 64->N->Prop):
let call:=set_locals ls(dec_clock x)in
let live:=reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns written second
(fun a=>(Yir pl bo a \/auth_band start bs a) \/Yh6 frame msg tab a)frame addresses Ex in
mapped x ->YF x frame ->YH frame ->w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg ->
w2n msg+176<=scratchStart ->w2n tab+88<=scratchStart ->w2n written<=w2n second ->
owns fence(w2n first-w2n fence) ->YoY f=true ->QJ.entry_call x f args body ls rt ->
evaluate(body,call)=(r,t) ->live call/\YcU call tx ->(live t/\YcU t tx) /\
(w2n log+YJ<=w2n tx ->Yeg tx log call ->Yo3 call tx fence ->
Yeg tx log t/\Yo3 t tx fence).
Proof.
intros call live M Active Fr Pl Bo Msg Tab Order Own Fee Enter Run((Inv&Gr& (Cold&Cache) &Fields) &Rows0).
destruct Inv as(Lay&Scan&Tabs&Watch).
assert(Old:forall a,Yir pl bo a \/Yh6 frame msg tab a ->memory call a=memory head a).
{ intros a[L|R];apply Watch;[left;now left|now right]. }
pose proof(YitT x head t f args body ls rt r frame written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns tab
M Active Fr Pl Bo Msg Tab Order Own Fee Enter Run(conj Lay(conj Scan(conj Tabs Old))))as After.

pose proof Enter as(vs&_&Look&_);rewrite(proj1 M)in Look.
pose proof(fee_globals f Fee vs body ls rt Look call t r(proj1 M)Run)as Globals.
pose proof(proj1(proj1 Gr))as(hp&os&fs&ws0&Ptr&A&Cap&_&Tx&Fm&Mf&End&_).
pose proof(Yepy x t _ _ _ _ _ _(proj1 M)Fee Enter Run)as G.
assert(Top:Yo t hp)by(unfold Yo;rewrite G by(now left);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(Word:forall a,(forall i,List.In i[64;72;184;192] ->a<>(frame+n2w i)%w) ->memory t a=memory call a).
{ intros a Away;exact(YgR body call a(proj1 M)(YQ5 x _ _ _ _ _ frame a(proj1 M)Active Away Fee Enter)
(_,_) (reached_root _ _)(Qbu.checked_callee _ _ _ _ _ _(proj1 M)Enter)r t Run). }
assert(Low:forall a,w2n a+8<=w2n hp ->memory t a=memory call a).
{ intros a Fit;apply Word;intros i I Eq;apply(f_equal w2n)in Eq.
pose proof Fr as(Lo&Hi&_);change(w2n frame+280<=2965299200)in Hi;change(w2n hp<=scratchStart)in Cap.
destruct I as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }

split.
2:{ intros LogTx Fee0 St.
refine(fee_links_outside_message call t bs tx log msg fence first hp hp owns(proj1(proj1 Gr))Own Ptr Top
(N.le_refl _)_ _ D B(fun a Fit _=>Low a Fit)LogTx _ Fee0 St);now rewrite Globals. }
split;[|exact(YE8 call t tx hp hp Rows0 Ptr Top(N.le_refl _)D B ltac:(lia)Low)].
split.
{ destruct After as(A0&S0&T0&K0);split;[exact A0|split;[exact S0|split;[exact T0|]]].
intros a W;destruct(auth_band_cases start bs pl bo frame msg tab a W)as[Ord|(EndA&_)].
- exact(K0 a Ord).
- rewrite<-(Watch a W);apply Low.
pose proof(proj1(proj1 Gr))as(h0&_&_&_&H0&_&_&B0&B1&B2&B3&B4&_).
unfold Yo in Ptr,H0;rewrite Ptr in H0;injection H0 as<-;lia. }
split;[exact(proj1(proj2 After))|].
split.
- refine(packet_cache_message_write start call t hp hp bs pl rows n bo arr tx log buf msg fence first packet 48
Ptr Top A(conj(N.le_refl _)Cap)ltac:(lia)ltac:(lia)ltac:(lia)_ _ D B _ Cold Cache).
+now rewrite Globals.
+intros;now rewrite Globals.
+intros;now apply Low.
- refine(Yu1 call t bs tx msg fence first addresses hp hp 48 frame owns(proj1(proj1 Gr))Own
Ptr Top(N.le_refl _)ltac:(lia)ltac:(lia)ltac:(lia)D B _ _ _ Fields).
+now rewrite Globals.
+intros;now apply Low.
+apply Word;exact(YXE frame Fr).
Qed.

End ClearArea.
End Qcx7.

Module Qcx8.
Import Qcwe Qcwf QNU QOj QF1 Q6c QUE Qtm QbQ Qjd Qbq Qc0 Qac Qd0 Qan Qcjd QgE QaR QaM Qai Qh4 QQE QLw QtT QXC Qks QbJt Qcvm Qbh QzG QK0 Qcvf QEp QDn Qcvh Qgj QdA Qcvi QxU Qcvj QaA Qar Qaz Qcvd Qcvk Qyh Qe3 QiW Qau Qcf QZ QcR Qcvg Qrq Qqv QyC Qce Qam Qah Qao Qcvc QnK QeH QfH QnP QJ Qbw QbZ Qjs QvT Qf8 QP8 QqP Qcvb QcvW Qcva QdC.

Import Qb7 QdD QSO QbR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qgd QY QT QbZ Qa3 Qks QU Qts Qau QbG Qbh QiC QaF Qaj QfH QQ QaL Qdk Qe3 Qv7 Qab Qai Qbn Qjs QBD Qg7 QFF QQJ Qeh QJ QaV Qac Qag QSa QzT QvV QI7 QcJ QiI QIp QnK QeH Qh4 Qcf Qfc Qaa QaR QMV QN QG QdQ Qad Qbp Qbi Qct.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import QcvY QcvT Q3X Qn7.
Import HostMemory.
Import Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QUd QVO QaU QdG Qcvl Qaq Qap.
Section Tail.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Data frame:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).


Definition cache_authorization_loop(after:S) (frame:word 64):=
forall call tab written second upper head last te ben auths count r,
reached QG.entry_call start Ycs call ->Yy call=Yy after ->
(exists depth,reached Yax after YaY depth/\Yy depth=Yy after/\reached YaY depth Ycs call) ->
YF call frame ->Yyn after msg tab ->Yj after frame 168=Word tab ->
~(exists env,Yj after msg 8=Word env/\Yj after env 152=Word(n2w 0)) ->
Yo call written ->sourceBase<=w2n written ->w2n written+88<=w2n second ->
YAr head Ymd written 20 24 second ->YxE head second upper 20 24 ->Data frame head ->YRe call head written ->
reached Ycs call Ygg head ->evaluate(Ygg,head)=(r,last) ->YaW r ->lower<=clock last ->
Yj call msg 8=Word te ->Yj call msg 0=Word ben ->Yj head te 144=Word auths ->Yj head te 152=Word count ->
Ya head(strlit "written")written ->Ya head(strlit "set_for")second ->Ya head(strlit "msg")msg ->
Ya head(strlit "te")te ->Ya head(strlit "benv")ben ->Ya head(strlit "auths")auths ->
Ya head(strlit "n")count ->Ya head(strlit "i")(n2w 0) ->
Data frame last/\forall a,Yh6 frame msg tab a ->memory last a=memory head a.

Theorem dispatch_from_cache_loop(after:S)frame:
mapped start ->reached QG.entry_call start Yax after ->
YH frame ->YrF after msg bs ->
YM8 after msg stop ->Ydc after frame msg ->
owns fence(w2n first-w2n fence) ->owns packet(w2n stop-w2n packet) ->
w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->
cache_authorization_loop after frame ->
initial_dispatch_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame.
Proof.
intros M Root Rec Recipient(tab&Target&Floor&MsgB&TabB) (w&Ev&Slot&Handle)
Region Pack Pl Bo Loop depth To Eq Non site args x body ls rt o y Here Visit Enter call Eval Flow Time Active Live.
pose proof(proj1 Target)as T0;rewrite Handle in T0;injection T0 as ->.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M Root)To)as Md.
pose proof(eq_trans(Yfpi depth x site args(proj1 Md)Visit Here)Eq)as Copy.
assert(Same:Yy call=Yy after)by exact Copy.
assert(Fn:FLOOKUP Yi(strlit "set_delegation")=Some([],(Ycs,One)))by(vm_compute;reflexivity).
pose proof(YbK YaY depth site x _ args body ls rt Visit Here Enter)as Inside.
pose proof(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ To Inside))as Global.
pose proof(path_mapped _ _ _ _ M Global)as Mc.
destruct Enter as(vs&Args&Look&Tick).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1(path_mapped _ _ _ _ Md Visit))Fn Look)as Shape;subst body.
assert(Rd:eval call Y6C=Some(ValWord msg)).
{ apply(YeI call frame 112 msg Active(Ycf call frame 112 Mc Rec ltac:(lia)eq_refl)).
exact(proj1(proj2(proj2(proj2 Live)))). }
assert(Rc:YrF call msg bs).
{ destruct Recipient as(ptr&L&H&A&B);exists ptr;unfold Yj in*;rewrite(f_equal fst Same:memory call=memory after);auto. }
assert(Kind:exists raised ret,o=Ydt raised ret).
{ destruct o as[[| | | |v|tag v|event]|];try contradiction;[exists false,v;reflexivity|cbn[Yaf]in Flow;subst tag;exists true,v;reflexivity]. }
destruct Kind as(raised&ret& ->).
destruct(Yfky call y raised ret bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns
Mc(proj1 Live)Region Rd Rc Eval)as(written&second&upper&head&last&te&ben&auths&count&r&H&Base&Order&St&New&Sg&Fg&Site&Run&Good&Clock&End&Tv&Bv&A&Nn&Wr&Sf&Msg&Tenv&Benv&Auths&Count&I).
pose proof(authorization_cache_at_loop start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns call head written Mc Rec Region Site H Fg Live Sg)as DataHead.
assert(Nonempty:~exists env,Yj after msg 8=Word env/\Yj after env 152=Word(n2w 0)).
{ unfold Yj in Non;rewrite(f_equal fst Eq:memory depth=memory after)in Non;exact Non. }
destruct(Loop call tab written second upper head last te ben auths count r Global Same(ex_intro _ depth(conj To(conj Eq Inside)))Active Target Slot Nonempty H Base Order St New DataHead Fg Site Run Good ltac:(lia)Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I)as(Final&Words).
split.
- refine(depth_data_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns last y Rec Region
(YQ _ head _ _ Run(path_mapped _ _ _ _ Mc Site)) (f_equal(@globals _ _)End)
(f_equal(@memaddrs _ _)End)(f_equal(@be _ _)End)_ Final).
intros a _ _;exact(f_equal(fun m=>m a)(f_equal(@memory _ _)End:memory y=memory last)).
- intros other _ Ot _ _ a Hit.
pose proof(proj1 Ot)as T;rewrite Handle in T;injection T as<-.
destruct Fg as(_&_&_&_&Before).
destruct(proj1(proj1(proj1 Live)))as(hp&os&fs&wm&Ptr&Al&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Blk&Tx&Warm&Gr&ND&Bounds).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof(Bounds _ _ Pack)as Bound.
rewrite(f_equal(@memory _ _)End:memory y=memory last),(Words a Hit).
apply Before;exact(Y2p frame msg tab written pl bo a Rec ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia) (or_intror Hit)).
Qed.
End Tail.

End ClearArea.
End Qcx8.

Module Qcx9.
Import Qcwr QSt Qcwh QkU Qcjq Q1L QcCt QQL Qcjo QY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QXx Qbw QdP Qag Qab QQ QG Qaf QJ Qao Qaa.
Open Scope N_scope.

Import QNR QgI Qbg QcD QN QT QaV Qbq QaU QcR Qbh Qam.
Local Opaque evaluate Yi guestAst.


Import Qtm QOj.

Import SourceSemantics Parameters.
Import QBw Q8S QbIV QbIU QeH QnK QfH Qjd QF1 QbQ QZ Qad Qae Qbh.

Import QpP Qa2 QMo Q6y.

Import QbKC Qcvc Qchz QcvX Qap QbZ.
Import HostMemory.
Import Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qcwl QbIu QcCe QcCE Q0L QdZ QiD.
Local Example accepted_calls:
allcalls(strlit "recover_authority")Yiv=[] /\
allcalls(strlit "validate_authorization_checks")Yiv=[].
Proof. vm_compute;split;reflexivity. Qed.

Section Accepted.
Context(start head:S) (lower:N)(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet packet_end:word 64)(msg fence first:word 64)(owns:word 64->N->Prop)
(written second:word 64)(watch:word 64->Prop)(ev:word 64)(addresses Ex:word 64->N->Prop).
Local Abbreviation Data:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet packet_end owns ev addresses).
Local Abbreviation bytes:=(w2n packet_end-w2n packet).
Local Definition Inv(s:S):=YkT written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns s Ex/\
(registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns/\Yby s msg) /\
Yig s written second/\forall a,watch a ->memory s a=memory head a.

Local Abbreviation live:=(fun u=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns written second watch ev addresses Ex u/\YcU u tx).
Hypothesis owned:owns fence(w2n first-w2n fence).
Hypothesis ordered:w2n written+88<=w2n second.
Hypothesis rec:YH ev.
Hypothesis outside:forall a,watch a ->w2n a+8<=w2n written \/w2n Yz<=w2n a.

Local Abbreviation Track:=(loop_rollback bs tx log fence).
Theorem accepted_body_run(m last:S)r:
mapped start ->reached QG.entry_call start Ygg head ->
lreach Ygg head Yiv m ->
evaluate(Yiv,m)=(r,last) ->YaW r ->lower<=clock last ->
(forall q f xs u b ls rt o t,YIZ f=true ->
f<>strlit "recover_authority" ->f<>strlit "validate_authorization_checks" ->
lreach Yiv m q u ->
YN q f xs ->QJ.entry_call u f xs b ls rt ->let call:=set_locals ls(dec_clock u)in
evaluate(b,call)=(o,t) ->Yaf o ->lower<=clock t ->live call ->live t/\(Track call ->Track t)) ->
live m ->live last/\(Track m ->Track last).
Proof.
intros M Global Path E Flow Time Writer Init.
pose proof(path_mapped _ _ _ _ M Global)as Mh.
pose proof(path_mapped _ _ _ _ Mh(Yac _ _ _ _ Path))as Mbody.
pose proof(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns written second watch ev addresses Ex owned ordered rec)as Same0.
set(Joint:=fun x=>live x/\(Track m ->Track x)).
assert(Same:forall s t,mapped s ->Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->Joint s ->Joint t).
{ intros s t Ms Eq D B((Ls&Rs) &J0);split.
2:{ intros First;destruct(J0 First)as(A&C&L&Fee&St).
refine(conj A(conj C(conj L _))).
exact(same_journal bs msg tx log fence first owns L s t(proj1(proj1(proj1(proj2 Ls))))owned Eq D B Fee St). }
exact(conj(Same0 s t Ms Eq D B Ls)(YA7 s t tx Rs(f_equal fst Eq)(f_equal snd Eq)D B)). }
assert(Step:forall q f xs u b ls rt o t,YIZ f=true ->
lreach Yiv m q u ->
YN q f xs ->QJ.entry_call u f xs b ls rt ->let call:=set_locals ls(dec_clock u)in
evaluate(b,call)=(o,t) ->Yaf o ->lower<=clock t ->Joint call ->Joint t).
{ intros q f xs u b ls rt o t W L Here.
pose proof(YfB _ _ _ _ _ _ L Here)as Seen.
intros En Entry Eval Good Cut(Old&J0).
assert(Nr:f<>strlit "recover_authority")by(intros ->;rewrite(proj1 accepted_calls)in Seen;contradiction).
assert(Nv:f<>strlit "validate_authorization_checks")by(intros ->;rewrite(proj2 accepted_calls)in Seen;contradiction).
destruct(Writer q f xs u b ls rt o t W Nr Nv L Here En Eval Good Cut Old)as(Post&J1).
exact(conj Post(fun Start=>J1(J0 Start))). }
assert(Buffer:forall q s o t,Ybok q=true ->lreach Yiv m q s ->evaluate(q,s)=(o,t) ->
YaW o ->lower<=clock t ->Joint s ->Joint t).
{ intros q s o t Mark Lex Run Good Cut((((Layout&Tables&Pair&Words) &_& (Cold&Cache) &Fields) &Rows0) &J0);pose proof(Yac _ _ _ _ Lex)as Visit.
pose proof(Yfl1 start s q(proj1 M)(Yn _ _ _ _ _ _ Global(Yn _ _ _ _ _ _(Yac _ _ _ _ Path)Visit))Mark)as ->.
pose proof(path_mapped _ _ _ _ Mbody Visit)as Ms.
destruct(Yfkw s t o bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns Ms Tables owned Run Good)
as(hp&mid&fin&H&Site&Dst&Pub&End&Live&Top&Size&Cells&Names).
pose proof(Yac _ _ _ _ Site)as PubReached;pose proof(path_mapped _ _ _ _ Ms PubReached)as Mm;pose proof(Yun s written second hp Pair H)as Floor.
assert(D:memaddrs mid=memaddrs s)by(rewrite(proj2 Mm),(proj2 Ms);reflexivity).
assert(I:Inv mid).
{ split;[|split;[exact Live|split]].
- refine(YOZ written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns s mid hp _ _ Layout(proj2 Tables)Ms H Top(Ylo _ _)ltac:(lia)_ D(reached_byte_order _ _ _ _ PubReached)_).
+intros k[<-|[<-|[<-|[<-|[]]]]];apply Names;discriminate.
+intros c Fit;apply Cells;now left.
- apply(YuD s mid written second hp _ Pair H Top(Ylo _ _)ltac:(lia)D(reached_byte_order _ _ _ _ PubReached));[intros;apply Cells;left;lia|lia].
- intros a W;rewrite<- (Words a W);apply Cells;destruct(outside a W);[left|right];lia. }
assert(Pm:Joint mid).
{ split.
2:{ intros First;destruct(J0 First)as(A0&B0&L0&Fee&St).
refine(conj A0(conj B0(conj L0 _))).
exact(fee_links_outside_message s mid bs tx log msg fence first hp _ owns
(proj1(proj1 Tables))owned H Top ltac:(lia) (Names(strlit "bs")ltac:(discriminate)) (Names(strlit "ts")ltac:(discriminate))
D(reached_byte_order _ _ _ _ PubReached) (fun a Bound _=>Cells a(or_introl Bound))L0
(Names journal_key ltac:(discriminate))Fee St). }
split.
2:{ pose proof(proj1(proj1 Tables))as(h0&_&_&_&H0&_&_&_&Tx&Fm&Mf&Lim&_).
pose proof(YlE s h0 hp H0 H)as Eq0;subst h0.
refine(YE8 s mid tx hp _ Rows0 H Top ltac:(lia)D(reached_byte_order _ _ _ _ PubReached)ltac:(lia)_).
intros a Low;apply Cells;now left. }
split;[exact I|];split;[exact Live|];split.
- refine(packet_cache_message_write start s mid hp _ bs pl rows n bo arr tx log buf msg fence first packet 48
H Top(Ylo _ _)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia) (Names(strlit "ws")ltac:(discriminate))_
D(reached_byte_order _ _ _ _ PubReached)_ Cold Cache).
+intros k[->| ->];apply Names;discriminate.
+intros a Low _;apply Cells;now left.
- refine(Yu1 s mid bs tx msg fence first addresses hp _ 48 ev owns(proj1(proj1 Tables))owned
H Top ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)D(reached_byte_order _ _ _ _ PubReached)
(Names(strlit "ts")ltac:(discriminate))_ _ Fields).
+intros a Low _;apply Cells;now left.
+unfold Yj;apply Cells;right.
destruct rec as(Low&High&_);change(w2n ev+280<=2965299200)in High.
assert(Range:w2n ev+280<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct Size as(Sz&Cap);change(w2n(Yab hp(n2w 24))<=scratchStart)in Cap.
rewrite Yq by lia;change(w2n hp+23<=w2n ev+112);lia. }
assert(At:lreach Yiv m YTv mid)by(exact(YpL _ _ _ _ _ _ Lex Site)).
assert(Fin:Joint fin).
{ refine(YEc YTv mid Joint(fun _=>false)Yit4 Mm Same _ _ _ o fin Pm Pub Good).
- intros p Bad;discriminate Bad.
- intros p f args Write Here x body loc sh z final V P En Body Out.
pose proof(YpL _ _ _ _ _ _ At V)as Caller.
pose proof(Yac _ _ _ _ Caller)as VC.
pose proof(YbK _ _ _ _ _ _ _ _ _ VC Here En)as Whole.
pose proof(YaO _ _ _ _ Whole)as Later;rewrite E,Body in Later;cbn[snd]in Later.
destruct(Yit5 f Write)as(W&Ne).
exact(Step p f args x body loc sh z final W Caller Here En Body Out ltac:(lia)
(Same x(set_locals loc(dec_clock x)) (path_mapped _ _ _ _ Mbody VC)eq_refl eq_refl eq_refl P)).
- vm_compute;reflexivity. }
exact(Same fin t(YQ _ _ _ _ Pub Mm) (f_equal(@Yy _)End)
(f_equal(@memaddrs _ _)End)(f_equal(@be _ _)End)Fin). }
exact(YhjU m last r Joint lower Mbody E Flow Time Same Buffer Step(conj Init(fun J=>J))).
Qed.
End Accepted.

End ClearArea.
End Qcx9.

Module QcxA.
Import QaC Qcwg Qcjt Qcwh QcwV QgG Qcwq Qci0 Qcjj Qcjq Qcwx Q1L Qcwz QdC QdW Qcx0 QcCj QcCV Qcwk QqP Qcwj Qcx1 Qau QckM QcCo Qcwl QckL Qci QiD QcCE Q0L Qcx4 Qcwp Qah Qa9 Qcx5 QxU Qcwr Qcx6 Qby QDn QaA Qar QhQ Qcx2.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaU Q91 Qv7 QnP QyC Qqv QPY Qao QcR Qce QbX QI7 QOD Qts QbZ Qbn Qau QoA QnK QeH QfH QBD QaI QiC QcJ QiI QaR QIp QbJh Qh4 QaA QbG Qar QgE QfP Qaq Qe3 QdQ Qks Qbp Qad QY QZ Qae QWn QDQ Qg7 Qjs Qabt Qeh QaF Qb7 QaN Qdk Qaa Qac Qag QaV QJ Qaf QG QQ QN QT Qab QaL Qfc QU Qaj Qai Qbh Qbi Qcf ProtectedGlobal Qah Qa3.
Import QzG Qb3E QbJp QE7 QEp.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QbJo QbJr Qb3O QgZ Qcw QS7 QaF QbJs QacD QGY QAN QI3 QI9 QbK9 QbHx QbK0 QbK2 QbJy QacN QQv QbJv QbJu QbJx Qb3F QbG Qap.

Import QbKC QBw Q8S QCk QbKl QbIa QbIb Qas Qaq Q1B QbKA Qa2 QMo QbKB QLv QGO Qcx7 Qcwm Qcx8 Qcwe Qcwf QNU QOj QF1 Q6c QUE Qtm QbQ Qjd Qbq Qc0 Qac Qd0 Qan Qcjd QgE QaR QaM Qai Qh4 QQE QLw QtT QXC Qks QbJt Qcvm Qbh QzG QK0 Qcvf QEp QDn Qcvh Qgj QdA Qcvi QxU Qcvj QaA Qar Qaz Qcvd Qcvk Qyh Qe3 QiW Qau Qcf QZ QcR Qcvg Qrq Qqv QyC Qce Qam Qah Qao Qcvc QnK QeH QfH QnP QJ Qbw QbZ Qjs QvT Qf8 QP8 QqP Qcvb QcvW Qcva QdC.

Import Qb7 QdD QSO QbR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qgd QY QT QbZ Qa3 Qks QU Qts Qau QbG Qbh QiC QaF Qaj QfH QQ QaL Qdk Qe3 Qv7 Qab Qai Qbn Qjs QBD Qg7 QFF QQJ Qeh QJ QaV Qac Qag QSa QzT QvV QI7 QcJ QiI QIp QnK QeH Qh4 Qcf Qfc Qaa QaR QMV QN QG QdQ Qad Qbp Qbi Qct.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import QcvY QcvT Q3X Qn7.
Import HostMemory.
Import Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QUd QVO QaU QdG Qcvl Qaq Qap QckV QRc QbIY QdA Qm6 QcCG QbJ0 QeH QckW QckY Qcx9 QbIu QcCi QdZ Qa2 QBw QOj QpP.
Section Tail.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Data frame:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).


Definition joint_authorization_loop(after:S) (frame:word 64):=
forall call tab written second upper head last te ben auths count r,
reached QG.entry_call start Ycs call ->Yy call=Yy after ->
(exists depth,reached Yax after YaY depth/\Yy depth=Yy after/\reached YaY depth Ycs call) ->
YF call frame ->Yyn after msg tab ->Yj after frame 168=Word tab ->
~(exists env,Yj after msg 8=Word env/\Yj after env 152=Word(n2w 0)) ->
Yo call written ->sourceBase<=w2n written ->w2n written+88<=w2n second ->
YAr head Ymd written 20 24 second ->YxE head second upper 20 24 ->Data frame head ->YRe call head written ->
reached Ycs call Ygg head ->evaluate(Ygg,head)=(r,last) ->YaW r ->lower<=clock last ->
Yj call msg 8=Word te ->Yj call msg 0=Word ben ->Yj head te 144=Word auths ->Yj head te 152=Word count ->
Ya head(strlit "written")written ->Ya head(strlit "set_for")second ->Ya head(strlit "msg")msg ->
Ya head(strlit "te")te ->Ya head(strlit "benv")ben ->Ya head(strlit "auths")auths ->
Ya head(strlit "n")count ->Ya head(strlit "i")(n2w 0) ->
Data frame last/\(loop_rollback bs tx log fence head ->loop_rollback bs tx log fence last) /\forall a,Yh6 frame msg tab a ->memory last a=memory head a.

Theorem dispatch_loop_from_writers input ctxt s0 k(after:S)frame:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ybc start pl ->YhA start pl ->w2n YG<=w2n pl ->
owns(n2w 88)(w2n bs+80-88) ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->
w2n(YE bs)+52<=w2n bo ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
wrapper_packet_origin start lower Yax after msg packet ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
mapped start ->reached QG.entry_call start Yax after ->
opened_child_layout after frame ->YrF after msg bs ->
YM8 after msg stop ->
owns fence(w2n first-w2n fence) ->owns packet(w2n stop-w2n packet) ->
w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->
(registered_scan_tables after bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\
Yby after msg) ->
process_cache_exit start after bs arr tx msg fence first packet ->
YbM bs tx log bo arr floor ->w2n msg+176<=w2n packet ->
(forall p x,reached Yax after p x ->Ybt x log) ->
YcU after tx ->
joint_authorization_loop after frame.
Proof.
intros D E U Pa Npl Dig Sp Prefix BsBo BoArr ArrFloor KeyBo KeyArr ArrTx Origin Sub M Root Layout Recipient FreeHead Own Pack PlBs BoTx Scan Current Geo Room JournalAt Rows0.
pose proof(proj1 Layout)as Rec.
intros call tab written second upper head last te ben auths count r Global Same(depth&ToDepth&EqDepth&ToCall)Active Target Slot Nonempty H Base Order St New DataHead Fg Site Ev Good Clock Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I.
set(watch:=fun a=>(Yir pl bo a \/auth_band start bs a) \/Yh6 frame msg tab a).
pose proof(path_mapped _ _ _ _ M Root)as Mafter.
pose proof(path_mapped _ _ _ _ M Global)as Mcall.
assert(Dom:memaddrs call=memaddrs after)by(rewrite(proj2 Mcall),(proj2 Mafter);reflexivity).
assert(Byte:be call=be after)by(rewrite(Qbh.reached_byte_order _ _ _ _ Global),(Qbh.reached_byte_order _ _ _ _ Root);reflexivity).
pose proof(Yx6 after call _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mafter
(f_equal fst Same)(f_equal snd Same)Dom Byte Own Scan)as(CallScan&CallIndex).
assert(BsFloor:88<=w2n bs)by(destruct Recipient as(ptr&Low&High&_);unfold sourceBase in Low;lia).
destruct(YfqS call head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first written upper owns
Mcall CallScan CallIndex BsFloor H Fg(proj1 New)(proj1(proj2 New))(proj2(proj1(proj2(proj2 New)))))as(Directory&_&Lookup&IndexCover).
pose proof(YfqX written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns head upper Base
(Y8W head written second upper Base Order St New)(proj1 New)Directory Lookup IndexCover)as InitialLayout.

pose proof(proj1(proj1 Scan))as(hp&os&fs&ws0&Ptr&Al&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Blk&Tx&Warm&Gr&ND&Bounds).
unfold Yo in Ptr,H;rewrite(f_equal snd Same:globals call=globals after),Ptr in H;injection H as<-.
destruct FreeHead as(w& (Field&Head) &BeforeTab&MsgB&TabB);pose proof(proj1 Target)as T0;rewrite T0 in Field;injection Field as<-.
pose proof(Bounds _ _ Pack)as Bound;change(w2n hp<=scratchStart)in Max.
assert(Outside:forall a,watch a ->w2n a+8<=w2n hp \/w2n Yz<=w2n a).
{ intros a At;destruct(auth_band_cases start bs pl bo frame msg tab a At)as[Old|(EndA&_)];[|left;lia].
exact(Y2p frame msg tab hp pl bo a Rec ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Old). }
assert(Key:FLOOKUP(globals call)sk_key=Some(ValWord(YE bs))).
{ rewrite(f_equal snd Same:globals call=globals after).
rewrite E in Origin.
destruct(wrapper_path_key input ctxt s0 k lower Yax after msg packet Yax after D Origin(reached_root _ _))as(bs0&Bs0&Key0).
rewrite Bs in Bs0;injection Bs0 as<-;exact Key0. }
assert(Link:Yj head msg 152=Word tab).
{ destruct Fg as(_&_&_&_&Kept).
unfold Yj;rewrite Kept by(left;rewrite Yq by(pose proof(w2n_lt hp);lia);lia).
rewrite(f_equal fst Same:memory call=memory after);exact T0. }
assert(Free:Yj head tab 72=Word(n2w 0)).
{ destruct Fg as(_&_&_&_&Kept).
unfold Yj;rewrite Kept by(left;rewrite Yq by(pose proof(w2n_lt hp);lia);lia).
rewrite(f_equal fst Same:memory call=memory after);exact(proj2 Target). }
assert(TabHead:Yj head frame 168=Word tab).
{ destruct Fg as(_&_&_&_&Kept).
unfold Yj;rewrite Kept.
- rewrite(f_equal fst Same:memory call=memory after);exact Slot.
- right;destruct Rec as(Lo&Hi&_);change(2952790016<=w2n frame)in Lo;change(w2n frame+280<=2965299200)in Hi.
change(w2n Yz)with 2952790016;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
set(Track:=loop_rollback bs tx log fence).
set(P0:=fun x=>cache_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns hp second watch frame x/\YcU x tx).
set(Extra:=fun(key p:word 64)(len:N)=>p=key/\len=24).
set(E0:=fun key x=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first(YjX owns key)hp second watch frame owns(Extra key)x/\YcU x tx).
set(P:=fun x=>P0 x/\(Track head ->Track x)).
set(Ext:=fun key x=>E0 key x/\(Track head ->Track x)).
assert(Carry:forall key x y,mapped x ->Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->Ext key x ->Ext key y).
{ intros key x y Mx Eq Dm Bm((Old&Ry) &J0);split.
2:{ intros First;destruct(J0 First)as(A0&B0&L0&Fee&Store0).
refine(conj A0(conj B0(conj L0 _))).
exact(same_journal bs msg tx log fence first(YjX owns key)L0 x y
(proj1(proj1(proj1(proj2 Old)))) (or_introl Own)Eq Dm Bm Fee Store0). }
split;[|exact(YA7 x y tx Ry(f_equal fst Eq)(f_equal snd Eq)Dm Bm)].
exact(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first(YjX owns key)hp second watch frame owns(Extra key) (or_introl Own)Order Rec x y Mx Eq Dm Bm Old). }
assert(Captured:forall sc ls1 body1 rt1 rv z b ls rt o' t',
lreach Ygg head YlH sc ->
QJ.entry_call sc(strlit "recover_authority")[Ysk]body1 ls1 rt1 ->
evaluate(body1,set_locals ls1(dec_clock sc))=(Some(panSem.Return rv),z) ->rv<>ValWord(n2w 0) ->
let u:=set_var(strlit "rec")rv(set_locals(locals sc)z)in
(exists q,lreach YlH sc q u) ->QJ.entry_call u(strlit "warm_address")[Var Local(strlit "rec")]b ls rt ->
evaluate(b,set_locals ls(dec_clock u))=(o',t') ->Yaf o' ->
let live:=cache_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns hp second watch frame in
P sc ->exists key,rv=ValWord key/\
Ext key t' /\Yb5 20(YjX owns key)key).
{ intros sc ls1 body1 rt1 rv z b ls rt o' t' Lex Enr Er Nz u(q&Path)En Run Fin live(Old&J0).
pose proof(Yn _ _ _ _ _ _ Site(Yac _ _ _ _ Lex))as Rc.
pose proof(Yn _ _ _ _ _ _ Rc(Yac _ _ _ _ Path))as Ru.
assert(Cur:YF u frame).
{ unfold YF;rewrite(proj2(Yak _ _(proj1 active_writer_table)_ call _ _(proj1 Mcall)delegation_keeps_active Ru));exact Active. }
pose proof(cache_warm_capture input ctxt s0 k head sc z t' frame body1 ls1 rt1 rv b ls rt o' hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns tab D)as WarmStep.
rewrite<-E in WarmStep.
destruct(WarmStep(Yn _ _ _ _ _ _ Global Rc)Enr Er Nz Rec Prefix ltac:(lia)ArrFloor ltac:(lia)ltac:(lia)Dig Sp PlBs BsBo BoTx BeforeTab ltac:(lia)
Sub Order Link Free TabHead Cur En Run Fin Old)as(k0&V0&Live0&RowsK&Query0&J1).
exists k0;exact(conj V0(conj(conj(conj Live0 RowsK)(fun F0=>J1(J0 F0)))Query0)). }

pose proof(path_mapped _ _ _ _ Mcall Site)as Mh.
pose proof(loop_live_same start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns hp second watch frame Own Order Rec)as Same0.
assert(SameP:forall x y,mapped x ->Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Mx Eq Dm Bm((Old&Ry) &J0);split.
2:{ intros First;destruct(J0 First)as(A0&B0&L0&Fee&Store0).
refine(conj A0(conj B0(conj L0 _))).
exact(same_journal bs msg tx log fence first owns L0 x y
(proj1(proj1(proj1(proj2 Old))))Own Eq Dm Bm Fee Store0). }
exact(conj(Same0 x y Mx Eq Dm Bm Old)(YA7 x y tx Ry(f_equal fst Eq)(f_equal snd Eq)Dm Bm)). }
assert(Init:P head).
{ split;[|exact(fun j=>j)].
split;[|exact(Yit1 after call head tx hp Rows0 Same Dom Byte ltac:(unfold Yo;rewrite(f_equal snd Same:globals call=globals after);exact Ptr)ltac:(lia)Fg)].
split;[|exact DataHead];exact(conj InitialLayout(conj(proj1 DataHead)(conj(Y8W head hp second upper Base Order St New)(fun _ _=>eq_refl)))). }
assert(Drop:forall key y,Ext key y ->P y).
{ intros key y((Result&Ry) &J0);split;[|exact J0].
split;[|exact Ry].
assert(Small:Y7 y bs tx msg fence first owns).
{ exact(Yd0 y bs tx msg fence first(YjX owns key)owns(fun _ _ H0=>or_introl H0)(proj1(proj1(proj1(proj2 Result))))). }
exact(reserve_forget start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns hp second watch frame owns(Extra key)y
(reserve_loop start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first(YjX owns key)hp second watch frame owns(Extra key)y owns Result Small)). }
assert(Sites:forall selected b entry(R:word 64->N->Prop),
(forall b0 len,owns b0 len ->R b0 len) ->
reached Ycs call b entry ->mapped entry ->
(forall field x,reached b entry(Yku field)x ->field<>transaction_code ->
exists key,Ya x(strlit "addr")key/\Yb5 20 R key) ->
loop_read_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame head hp second watch owns(Extra selected)b entry).
{ intros selected b entry R Inc At Mu Keys.
assert(SubR:forall b0 len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b0 len ->R b0 len)
by(intros b0 len B0;apply Inc,Sub;exact B0).
refine(loop_key_sites start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame head hp second tab owns(Extra selected)
lower call b entry Mcall Key At Mu Rec SubR KeyArr ArrTx ArrFloor ltac:(lia)ltac:(lia)PlBs BoTx KeyBo BeforeTab ltac:(lia)_).
split.
2:{ intros dst args x p loc sh r0 t0 Visit0 Here0 Enter0 sub Eval0 Flow0 Time0 Live0.
destruct Here0 as(_& <-).
pose proof(Yn _ _ _ _ _ _ At Visit0)as Inside.
destruct initialized_tail_checked as(_&_&_&_&_&Stable&_).
assert(Sk:FLOOKUP(globals x)sk_key=Some(ValWord(YE bs))).
{ rewrite(proj2(Yak _ _ Stable _ _ _ _(proj1 Mcall)
(eq_refl:keeps_key sk_key Ydj Ycs=true)Inside));exact Key. }
assert(Child:YF x frame).
{ unfold YF;rewrite(proj2(Yak _ _(proj1 active_writer_table)_ call _ _(proj1 Mcall)delegation_keeps_active Inside));exact Active. }
assert(Hint:match dst with
|transaction_code=>True
|_=>exists key Kx,Ya x(strlit "addr")key/\Y7 sub bs tx msg fence first Kx/\Yb5 20 Kx key
end).
2:{ split.
- exact(loop_mark_site start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns head hp second tab(Extra selected)
x t0 dst p loc sh r0 SubR Rec PlBs BoTx Link Free TabHead Child M(Yn _ _ _ _ _ _ Global Inside)
Sk Enter0 Eval0 Flow0 Live0 Hint).
- intros(BsK&KL&LT&F0&St0).
refine(conj BsK(conj KL(conj LT _))).
exact(proj2(journal_loop_mark_site start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns head hp second tab(Extra selected)
x t0 dst p loc sh r0 SubR Rec PlBs BoTx Link Free TabHead Child M(Yn _ _ _ _ _ _ Global Inside)
Sk Enter0 Eval0 Flow0 Live0 F0 St0 Hint)). }
destruct dst;[| |constructor|];
match type of Visit0 with
|reached _ _(Yku ?field)_=>
destruct(Keys field x Visit0 ltac:(discriminate))as(key&Name&Query);
exists key,R;exact(conj Name(conj(proj1(proj1(proj1(proj2(proj1 Live0)))))Query))
end. }
intros s outcome t SiteW RunW FlowW TimeW Prior.
pose proof(loop_witness input ctxt s0 k lower head after depth s t frame outcome hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R tab owns(Extra selected)D)as StepW.
rewrite<-E in StepW.
destruct(StepW U Pa Origin Root Layout ToDepth EqDepth
(Yn _ _ _ _ _ _ ToCall(Yn _ _ _ _ _ _ At SiteW))RunW FlowW TimeW(Inc _ _ Prefix)
ltac:(lia)ArrFloor ltac:(lia)ltac:(lia)Npl Sp PlBs BsBo BoTx BeforeTab ltac:(lia)Prior)as(PostW&NextW).
split;[exact PostW|].
intros(BsK&KL&LT&F0&St0).
refine(conj BsK(conj KL(conj LT(NextW _ BsK KL LT F0 St0)))).
apply SubR;left;left;apply active_key_region. }

assert(ReadStep:forall q f xs u b ls rt o y selected,
let R:=YjX owns selected in YIZ f=true ->List.In f loop_readers ->
lreach Ygg head q u ->YN q f xs ->QJ.entry_call u f xs b ls rt ->
let entry:=set_locals ls(dec_clock u)in
evaluate(b,entry)=(o,y) ->Yaf o ->lower<=clock y ->
(f=strlit "get_code" \/exists key,Ya entry(YitQ f)key/\Yb5 20 R key) ->
E0 selected entry ->E0 selected y/\(loop_rollback bs tx log fence entry ->loop_rollback bs tx log fence y)).
{ intros q f xs u b ls rt o y selected R Write Read Visit Here Enter entry Eval Out Time Addr Raised.
assert(Inc:forall b0 len,owns b0 len ->R b0 len)by(intros;left;assumption).
pose proof(Yn _ _ _ _ _ _ Site(Yac _ _ _ _ Visit))as Local.
pose proof(path_mapped _ _ _ _ Mcall Local)as Mu.
pose proof(YbK _ _ _ _ _ _ _ _ _ Local Here Enter)as At.
assert(Keys:forall field x,reached b entry(Yku field)x ->field<>transaction_code ->
exists key,Ya x(strlit "addr")key/\Yb5 20 R key).
{ intros field x Vis Ne.
rewrite(Qci.entry_body _ _ _ _ _ _(proj1 Mu)Enter)in Vis.
destruct(YitR entry x f field Write Read(proj1 Mu)Vis Ne)as(Nc&Keep).
destruct Addr as[Bad|(key&Nm&Q)];[contradiction|exists key;exact(conj(Keep key Nm)Q)]. }
refine(loop_read_calls start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame head hp second watch owns(Extra selected)
input ctxt s0 k u y q f xs b ls rt o D E Mu Read Order Outside Here Enter Eval Out Time
(Yn _ _ _ _ _ _ Global At)Rec(Inc _ _ Own)Raised _).
exact(Sites selected b entry R Inc At Mu Keys). }

assert(Validate:forall sc q u xs b ls rt o y,
lreach Ygg head YlH sc ->P sc ->
lreach YlH sc q u ->YN q(strlit "validate_authorization_checks")xs ->
QJ.entry_call u(strlit "validate_authorization_checks")xs b ls rt ->
evaluate(b,set_locals ls(dec_clock u))=(o,y) ->Yaf o ->lower<=clock y ->
exists key,Ya u(strlit "rec")key/\Ext key y/\Yb5 20(YjX owns key)key).
{ intros sc q u xs b ls rt o y Lex Old Path Here Enter Eval Fin Time.
pose proof(YpL _ _ _ _ _ _ Lex Path)as Lq.
pose proof(path_mapped _ _ _ _ Mh(Yac _ _ _ _ Lq))as Mu.
destruct(YitY sc u q xs b ls rt owns Ext Mu Path Here Enter Carry
(fun p ls0 rt0 rv z b0 loc sh v t Enr Er Nz Path0 En Run=>
Captured sc ls0 p rt0 rv z b0 loc sh(Some(panSem.Return v))t Lex Enr Er Nz
(ex_intro _ YPD Path0)En Run Logic.I Old))
as(key&Name&Arg&Live&Q).
exists key;split;[exact Name|split;[|exact Q]].
destruct(ReadStep q(strlit "validate_authorization_checks")xs u b ls rt o y key
ltac:(vm_compute;reflexivity)ltac:(right;left;reflexivity)
Lq Here Enter Eval Fin Time(or_intror(ex_intro _ key(conj Arg Q))) (proj1 Live))as(Ok&J1).
exact(conj Ok(fun F0=>J1(proj2 Live F0))). }
enough(Final:P last).
{ destruct Final as((((_&_&_&Words) &DataLast) &_) &J1);exact(conj DataLast(conj J1(fun a W=>Words a(or_intror W)))). }
refine(Yitb head last r P lower owns Ext Mh Ev Good Clock SameP _ _ _ _ Init).
- intros sc o y Lex Run Fin Time Old.
refine(YitX head sc y o lower P(path_mapped _ _ _ _ Mh(Yac _ _ _ _ Lex))Lex Run Fin Time SameP _ _ Old).
+intros q f xs u b ls rt out z Which Lq Path Here Enter entry Eval Flow Cut Live.
destruct Which as[->| ->].
*pose proof(Yn _ _ _ _ _ _ Site(Yac _ _ _ _ Lq))as Local.
pose proof(cache_recovery_step input ctxt s0 k head u z q frame xs b ls rt out hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns tab D)as StepR.
rewrite<-E in StepR.
split.
1:exact(StepR(Yn _ _ _ _ _ _ Global Local)Here Enter Eval Flow Rec Prefix
ltac:(lia)ArrFloor ltac:(lia)ltac:(lia)Dig Sp PlBs BsBo BoTx BeforeTab ltac:(lia) (proj1 Live)).
intros First.
pose proof(proj1(proj1 Live))as Lx.
pose proof(recovery_rollback input ctxt s0 k u z q xs b ls rt out bs pl tx log msg fence first hp second owns D)as Ret.
rewrite<-E in Ret.
exact(Ret(Yn _ _ _ _ _ _ Global Local)Here Enter Eval Flow Prefix
ltac:(apply Sub;left;left;apply active_key_region)Dig Sp PlBs
(proj1(proj1(proj1(proj2 Lx)))) (proj1(proj2(proj2(proj1 Lx)))) (proj2 Live First)).
*destruct(Validate sc q u xs b ls rt out z Lex Old Path Here Enter Eval Flow Cut)as(key&_&Result&_).
exact(Drop key z Result).
+intros ls1 body1 rt1 rv z b ls rt o' t' Enr Er Nz w Path En RunW FinW _ _.
destruct(Captured sc ls1 body1 rt1 rv z b ls rt o' t' Lex Enr Er Nz Path En RunW FinW Old)as(key&_&Res&_);exact(Drop key t' Res).
- intros sc check fn ll shape ok y key Lex Old Path En Name Nz Eval Time.
destruct(Validate sc Y4K check[Ysk;Var Local(strlit "rec")]fn ll shape(Some(panSem.Return ok))y
Lex Old Path(conj eq_refl eq_refl)En Eval Logic.I Time)as(key' &Name' &Result&Q).
unfold Ya in Name,Name';rewrite Name in Name';injection Name' as<-.
exact(conj Result Q).
- intros key x y Eq Dom0 Byte0 Mx;exact(Carry key x y Mx Eq Dom0 Byte0).
- intros m key o y Lex Auth Nz Seed Q Eval Flow Cut Live.
set(R:=YjX owns key).
assert(Inc:forall base len,owns base len ->R base len)by(intros;left;assumption).
apply(Drop key).
enough(Bdy:E0 key y/\(Track m ->Track y))by exact(conj(proj1 Bdy)(fun F0=>proj2 Bdy(proj2 Seed F0))).
refine(accepted_body_run start head lower bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R hp second watch frame owns(Extra key)
(Inc _ _ Own)Order Rec Outside m y o M(Yn _ _ _ _ _ _ Global Site)Lex Eval Flow Cut _(proj1 Seed)).
intros q f xs u b ls rt out z Write Nr Nv Path Here Enter entry Run Fin Time Prior.
pose proof(YpL _ _ _ _ _ _ Lex Path)as Lq.
pose proof(Yn _ _ _ _ _ _ Site(Yac _ _ _ _ Lq))as Local.
pose proof(path_mapped _ _ _ _ Mcall Local)as Mu.
pose proof(proj2(Yak _ _(proj1 active_writer_table)_ call _ _(proj1 Mcall)delegation_keeps_active Local))as G.
assert(CurEv:YF u frame)by(unfold YF;rewrite G;exact Active).
destruct(YoY f)eqn:Fee.
+destruct(cache_loop_fee u head z f xs b ls rt out frame hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R tab start owns(Extra key)
Mu CurEv Rec ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia) (Inc _ _ Own)Fee Enter Run Prior)as(PostF&KeepF).
split;[exact PostF|].
intros(A0&B0&L0&F0&S0).
exact(conj A0(conj B0(conj L0(KeepF L0 F0 S0)))).
+destruct(classic(f=strlit "get_code"))as[->|Ncode].
*exact(ReadStep q _ xs u b ls rt out z key Write ltac:(do 4 right;left;reflexivity)Lq Here Enter Run Fin Time(or_introl eq_refl)Prior).
*destruct(classic(f=strlit "account_exists" \/f=strlit "get_pre_state_account"))as[Getter|Mut].
-- assert(Name:Ya u(strlit "authority")key).
{ unfold Ya;rewrite(YiH _ _ _ _ _ valid_body_authority_kept Path);exact Auth. }
pose proof(YitW head u q f xs b ls rt key Getter Mu Lq Here Enter Name)as Arg.
refine(ReadStep q f xs u b ls rt out z key Write _ Lq Here Enter Run Fin Time(or_intror(ex_intro _ key(conj Arg Q)))Prior).
destruct Getter as[->| ->];unfold loop_readers;cbn[map List.In];tauto.
-- assert(Kind:f=strlit "htab_set" \/f=strlit "set_code" \/f=strlit "increment_nonce").
{ destruct(Yhje f Write)as[Hf|[Hf|[Hf|[Hf|[Hf|[Hf|[Hf|[Hf|[Hf|Hf]]]]]]]]];
try contradiction;subst f;try discriminate Fee;tauto. }
destruct(classic(f=strlit "htab_set"))as[->|Other].
2:{ assert(RunStep:forall(R0:word 64->N->Prop)p x y0 v,
(forall a len,R a len ->R0 a len) ->
(p=Yh guestFn_get_account \/p=Yh guestFn_modify_state_commit) ->
reached Ycs call p x ->Ya x(strlit "addr")key ->Yb5 20 R0 key ->
evaluate(p,x)=(Some(panSem.Return v),y0) ->lower<=clock y0 ->
let live:=reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R0 hp second watch frame owns(Extra key)in
live x ->YcU x tx ->(live y0/\YcU y0 tx) /\(loop_rollback bs tx log fence x ->loop_rollback bs tx log fence y0)).
{ intros R0 p x nextstate rv ExtendsR Cases VisX Addr Q0 EvalX ClockX live Px Rx.
assert(Inc0:forall a len,owns a len ->R0 a len)by(intros;apply ExtendsR,Inc;assumption).
pose proof(path_mapped _ _ _ _ Mcall VisX)as Mx.
destruct Cases as[->| ->].
- refine(loop_read_body start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R0 frame head hp second watch owns(Extra key)
input ctxt s0 k x nextstate _ _ D E Mx getter_plan Order Outside EvalX Logic.I ClockX
(Yn _ _ _ _ _ _ Global VisX)Rec(Inc0 _ _ Own) (conj Px Rx) (Sites key _ _ R0 Inc0 VisX Mx _)).
intros field x0 Hit _;exists key;split;[|exact Q0].
exact(YitO _ x x0 field key(or_intror(or_introl eq_refl)) (proj1 Mx)Addr Hit).
- destruct(loop_commit start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R0 frame owns head hp second tab(Extra key)
input ctxt s0 k lower x nextstate key rv D E U Pa(Yn _ _ _ _ _ _ Global VisX)ClockX
(JournalAt _ x(Yn _ _ _ _ _ _ ToDepth(Yn _ _ _ _ _ _ ToCall VisX)))
Mx Addr Q0(fun a len O=>Inc0 _ _(Sub a len O))Room Rec Geo PlBs BeforeTab ltac:(lia)ltac:(lia)Link EvalX Px)as(FinalX&KeepX&TrackX).
exact(conj(conj FinalX(KeepX Rx))TrackX). }
destruct Kind as[Bad|[->| ->]];[contradiction| |].
{ assert(Base0:base_addr start=n2w sourceBase)by(rewrite E;exact(Qau.Yae _ _ _ D)).
exact(authorization_code_site start head call m u z lower frame hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R owns(Extra key)tab key q xs b ls rt out
M Base0 Global(Yn _ _ _ _ _ _ Site(Yac _ _ _ _ Lex))Auth Q Path Here Enter Run Fin Time Rec
(fun a len O=>Inc _ _(Sub a len O))Geo ltac:(lia)Order Sp PlBs BeforeTab ltac:(lia)Link
(fun x AtX=>JournalAt _ x(Yn _ _ _ _ _ _ ToDepth(Yn _ _ _ _ _ _ ToCall AtX)))RunStep(proj1 Prior)(proj2 Prior)). }
pose proof(Yhja m u q _ xs b ls rt key(proj1 Mu)(or_intror eq_refl)Path Here Enter Auth)as Addr.
pose proof(Qci.entry_body _ _ _ _ _ _(proj1 Mu)Enter)as Id;change(b=Yh guestFn_increment_nonce)in Id;subst b.
pose proof(YbK _ _ _ _ _ _ _ _ _ Local Here Enter)as AtNonce.
destruct(YcF u z(strlit "increment_nonce")xs _ ls rt out(proj1 Mu)ltac:(vm_compute;reflexivity)Enter Run Fin)as[v ->].
refine(loop_nonce start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame head hp second watch owns(Extra key)entry z v Mu Order Outside Rec(Inc _ _ Own)Run Prior _).
intros fn Cases x nextstate rv AtX Bind Px EvalX.
pose proof(YaO _ _ _ _ AtX)as ClockX;rewrite Run,EvalX in ClockX;cbn[snd]in ClockX.
pose proof(Yn _ _ _ _ _ _ AtNonce AtX)as VisX.
refine(RunStep R _ x nextstate rv(fun _ _ H0=>H0)_ VisX(Bind key Addr)Q EvalX ltac:(lia) (proj1 Px)(proj2 Px)).
destruct Cases as[->| ->];auto. }
assert(Below:cache_below entry hp).
{ refine(authorization_cache_bound start after call head u q ls bs arr tx msg fence first packet hp Mcall Same ltac:(unfold Yo;rewrite(f_equal snd Same:globals call=globals after);exact Ptr)Fg
ltac:(lia)Local Current _).
intros a Band;apply(proj2(proj2(proj2(proj1(proj1 Prior)))));left;now right. }
assert(Name:Ya u(strlit "authority")key).
{ unfold Ya;rewrite(YiH _ _ _ _ _ valid_body_authority_kept Path);exact Auth. }
assert(Base0:base_addr start=n2w sourceBase)by(rewrite E;exact(Qau.Yae _ _ _ D)).
assert(Dist:hp<>second)by(intros Eq;rewrite Eq in Order;lia).
pose proof New as(Ptr0&_&_&_).
pose proof New as(_&_& (_&Hi) &_).
destruct(cache_authorization_setter start head u z ls hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R
q xs b rt out upper key watch frame owns M Base0(Yn _ _ _ _ _ _ Global Site)Wr Sf Dist Lq Here Enter Run Fin Ptr0 Hi Name
ltac:(lia)Outside Rec Prior Below)as(PostT&_&KeepT).
exact(conj PostT KeepT).
Qed.

Theorem split_authorization_loop after frame:
w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->
joint_authorization_loop after frame ->
cache_authorization_loop start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame/\
journal_authorization_loop start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame.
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

End ClearArea.
End QcxA.

Module QcxB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qnp QjL Qhl Qga Qn2 Qdg QY QaX Qbe QaF Qaj QcO QbB Qa4 QQ QaL Qcm Qai QaE QJ Qiv Qov QcPS QN QG Qat Q6r Qav QT Qau QcYs QaM Qcz Qaa Qab.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import Qcw6 QcwU QcvW QcPS Qba.
Import HostMemory.
Import Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qlq QuV Qae QaI.
Definition ordinary_range_debits(start:state 64 HostMemory.HostMemory)lower:=
forall head x y,reached QG.entry_call start driver head ->
QbB.driver_prefix head x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->
lower<clock y ->YqX head(clock y) ->YbR start x ->Y8 x ->
forall base credit,YCE x base credit ->credit<=30000002 ->
forall j,source_work YI YV(dec_clock x)=Some j ->
YgFw(dec_clock x)y j ->YBs y base/\YEx x y credit.

Definition ordinary_range_roots(start:state 64 HostMemory.HostMemory)lower:=
forall head,reached QG.entry_call start driver head ->lower<clock head ->
YlJ(Qcm.Yc4 head).


 
Import Qckc QrH Qaf.

 
Lemma ordinary_prefix_meter s(G:S->Prop)x cut:
live_history G s x ->cut<clock x ->Ykb s cut G ->
forall Inv,Ykb s(clock x-1)Inv.
Proof.
intros Hist T Fuel Inv z P On Time _.
exact(Fuel z P On ltac:(lia) (Yibn G s x Hist z P ltac:(lia))).
Qed.

Section Driver.
Variables(lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Variables(s0:S) (k:N).
Local Abbreviation start:=(set_clock k s0).
Local Abbreviation G:=(QcvW.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Entry s x:=(ordinary_storage_entry start s x bs pl rows n bo arr tx log buf dir msg fence first owns G).

Definition ordinary_entries(s:S) :=
forall x,live_history G s x ->Yao Yar x=true ->lower+1<clock x ->
(forall Inv,Ykb s(clock x-1)Inv) ->Entry s x.

Theorem ordinary_meter_heads input ctxt s finish out:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
mapped start ->reached QG.entry_call start driver s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(driver,s)=(Some(panSem.Return out),finish) ->lower<=clock finish ->
G s ->ordinary_entries s ->ordinary_range_roots start(lower+1) ->ordinary_range_debits start(lower+1) ->
ordinary_head_inputs start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s.
Proof.
intros D M Root U P RunDriver EndDriver Live Build Roots Due.
assert(Block:forall x:S,G x ->YgDA x).
{ intros x(((hp&old&fresh&warm&Hp&Al&Hi&BT&TF&FM&MF&FH&Bs&_) &_) &_).
exists bs;split;[exact Bs|change(w2n Yz)with scratchStart in Hi;lia]. }
assert(Move:YieZ start s(lower+1)G(YbR start)).
{ intros x y Pfx On Run Next Time Hist A B Prev.
exact(Due s x y Root Pfx On Run Next Time Prev). }
enough(Fuel:Ykb s(lower+1)G).
{ split;[|exact Fuel].
intros x Hist Guard Time.
pose proof(Yitf s finish x out(YP _ _(proj1 M)_ _ Root)
RunDriver(YS6 G s x Hist)Guard)as Tick.
exact(Build x Hist Guard ltac:(lia) (ordinary_prefix_meter s G x(lower+1)Hist ltac:(lia)Fuel)). }
intros last Past On End History.
pose proof(YaE _ _ _ _(Yck s last Past))as Limit.
pose proof(Roots s Root ltac:(lia))as Seed.
assert(Prev:YqX s(clock last-1)).
{ refine(Yiea input ctxt s0 k s(lower+1)G(clock last-1)D M Root _ _ Seed ltac:(lia)_ _ Move).
- intros p w f args b ls sh C0 S0 A E B;exact(U p w f args b ls sh C0 S0 A E ltac:(lia)).
- intros tag w sp fp S0 B;exact(P tag w sp fp S0 ltac:(lia)).
- intros x Prefix Guard Time.
pose proof(Yibn G s last History x Prefix ltac:(lia))as H.
split;[exact H|].
inversion H as[|a b A B C E L Succ];subst x.
+destruct(Block s Live)as(w&WordAt&Small);exists w;exact(conj WordAt Small).
+exact(Block b(Succ Guard)).
- intros c Le Fuel x H Guard T.
exact(proj1(proj1(proj1(Build x H Guard ltac:(lia) (ordinary_prefix_meter s G x c H T Fuel))))). }
exact(YV3 s _ G Prev last Past On ltac:(lia)History).
Qed.
End Driver.

End ClearArea.
End QcxB.

Module QcxC.
Import Qgd QcfO.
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
Import SourceSemantics Parameters.
Import panLang.
Import Qb2 QY QaF Qcm QdA QcPj Qj1 QkC QkK Qcy QN Qaq Qba.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qckb Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Lemma ordinary_target_seed {F}(s:state 64 F)bs msg(owns:word 64->N->Prop):
(forall ev,YF s ev ->Yj s ev 112=Word msg) ->
((exists ptr,sourceBase<=w2n ptr/\w2n ptr+20<=w2n bs/\Yj s msg 32=Word ptr) \/
(exists key,Yj s msg 32=Word key/\aligned 3 key=true/\w2n msg+176<=w2n key/\Yb5 20 owns key)) ->
w2n msg+40<=scratchStart ->
owns(n2w 88:word 64)(w2n bs+80-88) ->
Yi4 s msg owns/\
(Yne(Yc4 s) ->YoI s bs msg(Yc4 s)) /\
Ym5 owns s.
Proof.
intros Ptr[(key&Low&High&Name)|(key&Name&A&Beyond&Query)]Fit Area.
2:{ split;[intros dst Eq;rewrite Name in Eq;injection Eq as<-;exact Query|].
split.
- intro Root;exact(YiGl(Yc4 s)bs msg Root Ptr(ex_intro _ key(conj Name(conj A Beyond)))).
- intros ev Act;exists msg,key;exact(conj Fit(conj(Ptr ev Act)(conj Name Query))). }
assert(Query:Yb5 20 owns key).
{ assert(Size:w2n key+20<=dimword 64)by(pose proof(w2n_lt bs);lia).
split;[exact Size|intros a(j&J& ->)].
exists(n2w 88:word 64),(w2n bs+80-88);split;[exact Area|].
unfold YB;rewrite(Yns key 20 j Size J).
change(w2n(n2w 88:word 64))with 88;unfold sourceBase in Low;lia. }
split;[intros dst Eq;rewrite Name in Eq;injection Eq as<-;exact Query|].
split.
- intros(e&r&E&R&Tag)ev rec tail(X&Y&Ch).
rewrite E in X;injection X as<-;rewrite R in Y;injection Y as<-.
pose proof(Yls _ e r _ Ch _(spill_root(Yc4 s)e r Tag))as Eq.
injection Eq as ->.
apply YiGi;split.
+left;exists msg,key;refine(conj(Ptr e E)(conj Name(conj(or_introl eq_refl)(or_introl _)))).
left;lia.
+intros[|i pre]p q rest Bad;discriminate Bad.
- intros ev Act;exists msg,key;exact(conj Fit(conj(Ptr ev Act)(conj Name Query))).
Qed.
Import Qcvm QbG QaA QcgV QkO Qe7 Qvd Qr3 QuN QrT Qfn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA QeC QfY QiF Qdg Qar Qb8 QhB Qd1 QU QdC Qh0 Qan QaJ QaX Qbe QaF QoH Qa4 QQ QaL Qcm Qai Qcu Qer Qew QdK QJ Qag QtQ QuG Qra Qov Qmq Qp7 Qjf Qiv Qso Qlg QqW QuQ Qu8 Qtx Qj1 QkC QkK QcJ Qcf Qcy QaR QN QhQ QG Qba Qaz Qct QtO Qe4 Qsv QfA Qq6 QdD Qie QrS Qlq QuV QrB Qae Qaj QjL Qga Qhl QbB Qab QT QaI Qrz QqX Qvj QuK Qvi QpS QuH QrU QaC Qr9 Qvm QcO Qkt.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import QcxB Qcw6 QcvW QkO.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QuI Quv Qur Qut Qwy Qd0 Qcvo QYs QmF QdV Qas Q3X QfT Qcvn QcwU Qb5u Qb5q QlD Qckf QrH QYt QnJ Qcgn.
Section Driver.
Variables(lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Local Abbreviation G start:=(QcvW.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).


Local Abbreviation GW start wide:=(QcvW.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide start).

Definition ordinary_reservation_inputs(start s:S) :=
YyI s dir(w2n tx) /\Ybz s msg/\
Yaw(Yc4 s) /\YJT s dir/\
(forall ev,YF s ev ->Yj s ev 112=Word msg/\Ybg s ev msg/\Ybi s ev 16=0) /\
Yitc s bs tx msg fence first/\
Yrk start bs pl rows n bo arr tx log buf msg fence first(Yc4 s) /\
ordinary_range_roots start(lower+1) /\ordinary_range_debits start(lower+1).

Theorem reserved_active_heads input ctxt s0 k(s t:S)rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start driver s ->Ygm start driver s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Yb1 start lower ->YhA start pl ->w2n(YE bs)+64<=w2n arr+128 ->
Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->
YbM bs tx log bo arr floor ->
(forall x,reached driver s Yca x ->Ybt x log) ->
w2n msg+176<=w2n packet ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
G start s ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
ordinary_reservation_inputs start s ->
exists wide:word 64->N->Prop,(forall b len,owns b len ->wide b len) /\
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->wide b len) /\
GW start wide s/\
ordinary_head_inputs start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide s.
Proof.
intros D start M At Out U P Seeds Digit Bound Nib Sponge Low Bounds Journal Room Protect Live Run Cut Init.
pose proof(path_mapped _ _ _ _ M At)as Map.
destruct Init as(Limit&Warm&Links&Cache&Fields&Dest&Entry&Roots&Due).
destruct(Yibr s bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
(proj1 Live)Limit Warm(proj2(proj2(proj2(proj2 Bounds)))))as(hp&parts&records&zones&index&Hptr&Max&Frozen&Group&Span).
set(base:=fun b len=>owns b len \/ (Yeo s hp dir parts records zones b len \/YZ index b len)).
destruct(Yitd s bs tx msg fence first base Group Dest)as(wide&Wide&Incl&TargetSeed).
assert(Cover:Ye3 dir(w2n arr+128) (w2n tx)wide s).
{ exists hp,parts,records,zones,index;split;[exact Hptr|split;[exact Frozen|]].
intros b len Q;exact(conj(Incl b len(or_intror Q))(Span b len Q)). }
assert(W:GW start wide s)by exact(conj(conj Wide(proj2(proj1 Live)))(proj2 Live)).
assert(Base:forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->wide b len)
by(intros b len R;apply Incl;left;exact(Protect b len R)).
pose proof Wide as(h&_&_&_&_&_&Hi&BT&_&_&MF&FH&_&_&_&_&_&_&_&Bds).
change(w2n Yz)with scratchStart in Hi.
assert(Area:wide(n2w 88:word 64)(w2n bs+80-88)).
{ apply Base;left;left;left;right;right;right;right;right;split;reflexivity. }
destruct(ordinary_target_seed s bs msg wide(fun e E=>proj1(Fields e E))TargetSeed ltac:(lia)Area)
as(QueryW&Initial&Target).
assert(Stack:Ycj(Yc4 s)).
{ destruct(proj1(proj1 Entry))as(ev&rec&tail&root&stack& (Start&_&e&r&Act&C&Fr&Lo&Hi0&_) &_).
pose proof Start as(A' &C' &_).
unfold YF in Act,A';rewrite Act in A';injection A' as<-.
rewrite C in C';injection C' as<-.
exists e,r;exact(conj Fr(conj Lo(conj Hi0 Start))). }
set(sel:=Yibt s(w2n tx)wide).
pose proof(Yibv s dir(w2n arr+128) (w2n tx)wide Cover Cache)as Selected.
assert(Sizes:forall p len,sel p len ->88<=w2n p/\24<=len/\w2n p+len<=w2n tx).
{ intros p len Z;destruct(Bds p len(proj1 Z))as(Lp&Sz&_).
exact(conj Lp(conj Sz(proj1(proj2 Z)))). }
exists wide;refine(conj(fun b len Own=>Incl b len(or_introl Own))(conj Base(conj W _))).
refine(ordinary_meter_heads lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide s0 k input ctxt s t rv
D M At U P Run Cut W _ Roots Due).
intros x H O T Fuel.
pose proof Bounds as(BL&LB&BA&AT&AF).
set(cut:=clock x-1).
assert(Le:lower<=cut)by(unfold cut;lia).
assert(Up:YD QG.entry_call start cut)
by(intros p y f args b ls sh C0 S0 A0 E B0;exact(U p y f args b ls sh C0 S0 A0 E ltac:(lia))).
assert(Sp:YC QG.entry_call start cut)
by(intros tag y sp fp S0 B0;exact(P tag y sp fp S0 ltac:(lia))).
refine(Yitj bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide sel
input ctxt s0 k s cut D Up Sp(fun high Le0=>Seeds high ltac:(lia)) (proj1 M)At Digit Sponge Low ltac:(lia)ltac:(lia)
(fun b len R=>Base b len(or_introl R))Bound Bounds Journal Wide QueryW Initial
(fun e E=>proj1(proj2(Fields e E))) (fun e E=>proj2(proj2(Fields e E)))Map
(Base _ _(or_intror(conj eq_refl eq_refl)))Room Target Entry(Fuel _)Nib Out Base
(conj(conj(proj1 W)(Yce(Yc4 s)s eq_refl Links))
(registered_stack_frame(Yc4 s)s eq_refl Stack))Selected
(Yibu s(w2n tx)wide) (fun b len R=>proj1 R)Sizes
x(YS6 _ _ _ H)O ltac:(unfold cut;lia)_).
Qed.

Theorem ordinary_reserved_return input ctxt s0 k(s t:S)rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start driver s ->Ygm start driver s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Yb1 start lower ->YhA start pl ->w2n(YE bs)+64<=w2n arr+128 ->
Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->
YbM bs tx log bo arr floor ->
(forall x,reached driver s Yca x ->Ybt x log) ->
w2n msg+176<=w2n packet ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
G start s ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
(~YzJ s ->~YAj s ->ordinary_reservation_inputs start s) ->
(forall wide:word 64->N->Prop,
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->wide b len) ->
ordinary_head_inputs start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide s ->
ordinary_cache_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide s) ->
process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros D start M At Out U P Seeds Digit Bound Nib Sponge Low Bounds Journal Room Protect Live Run Cut Init Sites.
pose proof(path_mapped _ _ _ _ M At)as Map.
destruct(classic(~YzJ s/\~YAj s))as[(A&B)|Skip].
2:{ refine(ordinary_cache_return start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
(Protect _ _(or_intror(conj eq_refl eq_refl)))Room s t rv Map Live _ Run Cut).
intros A B;exact(False_rect _(Skip(conj A B))). }
destruct(reserved_active_heads input ctxt s0 k s t rv D M At Out U P Seeds Digit Bound Nib Sponge Low Bounds Journal Room Protect Live Run Cut(Init A B))
as(wide&_&Base&W&Heads).
refine(ordinary_cache_return start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide
(Base _ _(or_intror(conj eq_refl eq_refl)))Room s t rv Map W _ Run Cut).
intros _ _;exact(Sites wide Base Heads).
Qed.
End Driver.

End ClearArea.
End QcxC.

Module QcxD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QhF Qpf Qw7 QoG QZ Qvw Qcd Qac Qb9 Qn6 QN Qaq Qas Qkj QsX Qad Qcj QcL.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst Yi.


Import QcM Ql7 Qjg QeW QaI QaR.

Import Qol Qah Qa3 QU QmW ProtectedGlobal Qaur QQ QY Qd5 Qan.
Import pan_commonProps.


Import Qchj QFF Qauu.
Import list.


Import Qchk Qchl Qbj QJ Qac Qab Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Q3X Qn7 Q7i QZT QaA Qar QcW QbG Qbp Qfy QaC.


Import QwZ QcvY Qao Qag Qae.
Section Cache.
Variables(start:S) (bs arr tx msg fence first packet:word 64).
Local Abbreviation P:=(fun s=>process_cache_exit start s bs arr tx msg fence first packet).
Lemma exit_heap(s:S):P s ->exists h,Yo s h/\alignment.aligned 3 h/\w2n h<=w2n Yz.
Proof.
intros(_&_&_&_&_&_&_&_&_&_&_&_&_&h&_&_&_&H&A&L&_).
exists h;auto.
Qed.

Lemma exit_transfer(s t:S)hp:mapped s ->table_heap_frame s t hp hp ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->P s ->P t.
Proof.
intros _ Frame W(w&q&owns&bytes&Region&MsgGap&Owned&End&Work&Placed&L&Gap&Apart&Tables).
pose proof Tables as(h&_&_&_&Ptr&_&_&BT&TF&FM&MF&FH&_).
pose proof(table_heap_before _ _ _ _ Frame)as H.
unfold Yo in H,Ptr;rewrite H in Ptr;injection Ptr as<-.
destruct(live_placed_at_open s t bs hp hp w q Frame ltac:(lia)W L Placed)as(NewQ&PQ).
exists w,q,owns,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Owned(conj End(conj Work(conj PQ(conj NewQ(conj Gap(conj Apart
(Yti s t bs tx msg fence first _ hp hp Tables Frame)))))))).
Qed.

Lemma exit_move(s t:S):mapped s ->Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t.
Proof.
intros M E D B Live;destruct(exit_heap s Live)as(h&H&A&L).
pose proof(f_equal fst E:memory t=memory s)as Mem;pose proof(f_equal snd E:globals t=globals s)as Gl.
refine(exit_transfer s t h M _ _ Live);[constructor|now rewrite Gl].
all:try assumption;try now rewrite Gl.
- unfold Yo;now rewrite Gl.
- exact(conj(N.le_refl _)L).
- intros;now rewrite Mem.
Qed.

Lemma exit_ev(s:S)val:mapped s ->P s ->P(set_global(strlit "ev")val s).
Proof.
intros M Live;destruct(exit_heap s Live)as(h&H&A&L).
assert(Names:forall k,k<>strlit "ev" ->
FLOOKUP(globals(set_global(strlit "ev")val s))k=FLOOKUP(globals s)k).
{ intros k K;cbn[set_global globals set_globals];rewrite FLOOKUP_UPDATE;destruct(decide(strlit "ev"=k));congruence. }
apply(exit_transfer s _ h M);[|apply Names;discriminate|exact Live].
constructor;[exact H|unfold Yo;rewrite Names by discriminate;exact H|exact A|exact(conj(N.le_refl _)L)|
apply Names;discriminate|apply Names;discriminate|reflexivity|reflexivity|reflexivity].
Qed.
End Cache.

End ClearArea.
End QcxD.

Module QcxE.
Import QY Qjd.
Import Base Classical.
Import words.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QcG1 QsI QbQN QcG0 QB4 QaN QjP QcI Qdn QCW Qfc QaWQ Qdu QNR QdP Qbw Qag Qac Qbg QQ QG Qab Qaa QJ Qaf Qao Qbq QDT QaU Qap QbI Qad Qae Qbp QN QT QU Qam QaV QbD Qo9 QsP Qbv Qaw QaL.
Open Scope N_scope.

Import HostMemory.
Import QcxD QaF QbQQ QbQP Qah Qir QrX QOt QZ Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_create_finish).
Local Opaque evaluate Yi guestAst.
Section Deposit.
Variables(start s:S) (bs arr tx msg fence first packet:word 64).
Local Abbreviation P:=(fun x=>process_cache_exit start x bs arr tx msg fence first packet).
Local Abbreviation ws:=(fun x:S=>FLOOKUP(globals x)(strlit "ws")).

 
















End Deposit.

End ClearArea.
End QcxE.

Module QcxF.
Import QY Qjd.
Import Base Classical.
Import words.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QcG1 QsI QbQN QcG0 QB4 QaN QjP QcI Qdn QCW Qfc QaWQ Qdu QNR QdP Qbw Qag Qac Qbg QQ QG Qab Qaa QJ Qaf Qao Qbq QDT QaU Qap QbI Qad Qae Qbp QN QT QU Qam QaV QbD Qo9 QsP Qbv Qaw QaL.
Open Scope N_scope.
Local Example creation_message_site:prefix_target(Yn0(strlit "process_message"))[strlit "msg"]creation_body=
Some(DecCall(strlit "child")One(strlit "process_message")[Var Local(strlit "msg")]Yjk).
Proof. reflexivity. Qed.

Import HostMemory.
Import SourceSemantics.
Import QcxD Q3X Qckl QcG3 Qai QaF QcR Qaj.

Import Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque guestAst evaluate Yi Yjk YC5.
Section Return.
Variables(start entry:S) (lower:N) (bs arr tx msg fence first packet:word 64).
Local Abbreviation P:=(fun s=>process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation root:=creation_body.

 
Definition returned_creation_site(q:prog 64)(x:S):=
exists s ls rt fr mid,
caller_path(Yn0(strlit "process_message"))Ye1 s root entry/\
reached root entry Ye1 s/\
QJ.entry_call s(strlit "process_message")[Var Local(strlit "msg")]Ych ls rt/\
let call:=set_locals ls(dec_clock s)in
Ya call(strlit "msg")msg/\
evaluate(Ych,call)=(Some(panSem.Return(ValWord fr)),mid) /\
lower<=clock mid/\P mid/\
reached Yjk(set_var(strlit "child")(ValWord fr)(set_locals(locals s)mid))q x.

Definition creation_exit_steps:=
(forall s ls rt fr mid,caller_path(Yn0(strlit "process_message"))Ye1 s root entry ->
reached root entry Ye1 s ->QJ.entry_call s(strlit "process_message")[Var Local(strlit "msg")]Ych ls rt ->
let call:=set_locals ls(dec_clock s)in Ya call(strlit "msg")msg ->
evaluate(Ych,call)=(Some(panSem.Return(ValWord fr)),mid) ->
lower<=clock mid ->P mid) /\
(forall q args s p ls rt r z,YN q(strlit "state_restore")args ->
reached root entry q s ->returned_creation_site q s ->P s ->QJ.entry_call s(strlit "state_restore")args p ls rt ->
evaluate(p,set_locals ls(dec_clock s))=(r,z) ->Yaf r ->lower<=clock z ->P z) /\
(forall q args s p ls rt r z child,Ya(set_locals ls(dec_clock s))(strlit "msg")msg ->
YN q(strlit "create_finish")args ->reached root entry q s ->returned_creation_site q s ->P s ->
YF s child ->YH child ->
QJ.entry_call s(strlit "create_finish")args p ls rt ->
evaluate(p,set_locals ls(dec_clock s))=(r,z) ->Yaf r ->lower<=clock z ->P z).

End Return.
Local Abbreviation root:=creation_body.
Import Parameters.
Theorem creation_packet_exit(start:S)lower entry last v bs arr tx msg fence first packet:
mapped start ->base_addr start=n2w sourceBase ->YhL entry(strlit "evm_empty") ->
YD QG.entry_call start lower ->
YC QG.entry_call start lower ->
reached QG.entry_call start root entry ->
evaluate(root,entry)=(Some(panSem.Return v),last) ->lower<=clock last ->
Ya entry(strlit "msg")msg ->creation_exit_steps start entry lower bs arr tx msg fence first packet ->process_cache_exit start last bs arr tx msg fence first packet.
Proof.
intros Map Base Empty U Saved Root Run Cut Msg(Process&Restore&Finish).
set(P:=fun s=>process_cache_exit start s bs arr tx msg fence first packet).
pose proof(path_mapped _ _ _ _ Map Root)as M.
assert(same:forall s t,Yl t=Yl s ->P s ->P t).
{ intros s t;exact(process_exit_frame start s t bs arr tx msg fence first packet). }
pose proof(exit_move start bs arr tx msg fence first packet)as Move.
assert(Timed:forall p a r z,reached root entry p a ->evaluate(p,a)=(r,z) ->lower<=clock z).
{ intros p a r z V E;pose proof(YaO _ _ _ _ V)as T;rewrite Run,E in T;cbn[snd]in T;lia. }
destruct(YgF _ _ _ _ creation_message_site root entry entry last v(reached_root _ _)Run)as(s&end_&Path&At&Slots&Eval).
destruct(YjO _ _ _ _ _ Path _ _ Eval)as(u&FinalEval&Close);rewrite Run in FinalEval;injection FinalEval as<-.
destruct(YQ1 _ _ _ _ _ root entry s end_ v At Eval)as(vs&p&ls&rt&val&mid&last_&Args&Look&Inside&Child&InTail&Tail&End).
pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof(Yai s _ _ _ _ _ _ _ _(proj1 Ms)process_decl Look)as ->.
destruct(Ye9 val(Yo1 _ _ _ _ _ _ _ _ _ _ _ _ _ Eval Args Look Child))as(fr& ->).
pose proof(YZU _ _ _ _ _ _ _ _ Eval)as Tick.
assert(Enter:QJ.entry_call s(strlit "process_message")[Var Local(strlit "msg")]Ych ls rt)by(exists vs;repeat split;try assumption;lia).
assert(MsgCall:Ya(set_locals ls(dec_clock s))(strlit "msg")msg).
{ assert(Smsg:Ya s(strlit "msg")msg)by(unfold Ya;rewrite(Slots _(or_introl eq_refl));exact Msg).
cbn[extra.OPT_MMAP eval]in Args;rewrite Smsg in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Ms),process_decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look];reflexivity. }
pose proof(Timed _ _ _ _ Inside Child)as Time.
pose proof(Process s ls rt fr mid Path At Enter MsgCall Child Time)as B.
assert(Fr:YH fr).
{ refine(QA4.YcSQ start _ mid _ fr lower Map _
_ _(or_introl eq_refl) (Yn _ _ _ _ _ _ Root Inside)Child Time).
- exact Base.
- intros a x f args b lm sh Ok Hit Here Ent High Arena;exact(U a x f args b lm sh Ok Hit Here Ent ltac:(lia)Arena).
- intros tag x scratch frame Hit High Sx A;exact(Saved tag x scratch frame Hit ltac:(lia)Sx A). }
set(en:=set_var(strlit "child")(ValWord fr)(set_locals(locals s)mid))in*.
assert(Name:Ya en(strlit "child")fr)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Message:Ya en(strlit "msg")msg).
{ unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,(Slots(strlit "msg") (or_introl eq_refl));exact Msg. }
assert(TailSite:forall q x,reached Yjk en q x ->
returned_creation_site start entry lower bs arr tx msg fence first packet q x).
{ intros q x Hit;exists s,ls,rt,fr,mid.
exact(conj Path(conj At(conj Enter(conj MsgCall(conj Child(conj Time(conj B Hit))))))). }
pose proof(path_mapped _ _ _ _ M InTail)as Me.
assert(RestoreAt:forall q args,YN q(strlit "state_restore")args ->
YcE Yjk en P q(strlit "state_restore")args).
{ intros q args Here x p0 ls0 rt0 r z Hit Ps Ent E Flow.
pose proof(Yn _ _ _ _ _ _ InTail Hit)as V.
exact(Restore q args x p0 ls0 rt0 r z Here V(TailSite q x Hit)Ps Ent E Flow
(Timed _ _ _ _(YbK _ _ _ _ _ _ _ _ _ V Here Ent)E)). }
assert(Discard:YdW Yjk en P YhpJ).
{ unfold YhpJ.
refine(YZr Yjk en P(fun _=>false)(fun g=>bool_decide(g=strlit "state_restore"))_ Me Move _ _ _).
- intros q Bad;discriminate Bad.
- intros q g es H Here;apply bool_decide_spec in H;subst g;exact(RestoreAt q es Here).
- cbn[Yts YeR local_destination];apply bool_decide_spec;reflexivity. }
assert(Catch:forall x r out,reached Yjk en YC5 x ->
P x/\QaF.YF x fr ->Ya x(strlit "msg")msg ->
evaluate(YC5,x)=(r,out) ->YaW r ->P out/\QaF.YF out fr).
{ apply Yito;[exact Me|exact Fr|exact(YqJ _ _ _ _ _ InTail Empty)|exact same|exact Move|
exact(exit_heap start bs arr tx msg fence first packet)|exact(exit_transfer start bs arr tx msg fence first packet)|].
intros q f es[->| ->]Here u p ls0 rt0 r outstate Visit Previous Active Origin Enter0 Exec Flow.
- pose proof(Yn _ _ _ _ _ _ InTail Visit)as V.
destruct(Origin eq_refl)as(-> &Bound).
exact(Finish q _ u p ls0 rt0 r outstate fr(YhpT u p ls0 rt0 msg(YP _ _(proj1 M)_ _ V)Bound Enter0)
Here V(TailSite q u Visit)Previous Active Fr Enter0 Exec Flow(Timed _ _ _ _(YbK _ _ _ _ _ _ _ _ _ V Here Enter0)Exec)).
- exact(RestoreAt q es Here u p ls0 rt0 r outstate Visit Previous Enter0 Exec Flow). }
pose proof(YhpN Yjk en P fr msg Me same(exit_ev start bs arr tx msg fence first packet)Catch
Discard
en _ last_(reached_root _ _) (conj(same mid en eq_refl B)(conj Name Message))Tail I)as L.
apply(same last_ last);[rewrite Close,End;reflexivity|exact L].
Qed.

End ClearArea.
End QcxF.

Module QcxG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA Qgd Qar QT QbG QGX QaU QQ QcI Qab QdW Qao QJ Qckn QcJ QiI QN Qam QadN Qct.
Open Scope N_scope.

Import alignment.

Import HostMemory.
Import Qcvp Qxs QdC Qac Qaa Qbw Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation undo:=(Yh guestFn_state_restore).
Local Opaque evaluate Yi guestAst.

Definition creation_undo_rows(s:S)bs arr tx msg fence first:=
Yaw s/\exists log0,cache_journal_clear s bs arr tx log0/\
exists pl rows n bo buf address floor,YbM bs tx log0 bo arr floor/\
YjT s bs pl rows n bo arr tx first log0(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n tx).

Theorem creation_undo_cache(start s z:S)bs arr tx msg fence first packet args body ls rt r:
mapped s ->QJ.entry_call s(strlit "state_restore")args body ls rt ->
let call:=set_locals ls(dec_clock s)in
evaluate(body,call)=(r,z) ->Yaf r ->
process_cache_exit start s bs arr tx msg fence first packet ->
(forall rv,body=undo ->evaluate(undo,call)=(Some(panSem.Return rv),z) ->
FLOOKUP(locals call)(strlit "snap")<>FLOOKUP(globals call)(strlit "journal_n") ->
creation_undo_rows call bs arr tx msg fence first) ->
process_cache_exit start z bs arr tx msg fence first packet.
Proof.
intros Ms Enter call Ev Flow Cache Rows.
pose proof(process_exit_frame start s call bs arr tx msg fence first packet eq_refl Cache)as Live.
assert(Fn:FLOOKUP Yi(strlit "state_restore")=Some([(strlit "snap",One)],(undo,One)))by(vm_compute;reflexivity).
destruct(YcF s z _ _ _ _ _ _(proj1 Ms)restore_quiet Enter Ev Flow)as(rv& ->).
pose proof Enter as(vs&Args&Lookup&Tick).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Lookup)as ->.
destruct(classical_dec(FLOOKUP(locals call)(strlit "snap")=FLOOKUP(globals call)(strlit "journal_n")))as[Eq|Ne].
- pose proof(YdE7 call z rv Eq Ev)as ->.
exact(process_exit_frame start call(empty_locals call)bs arr tx msg fence first packet eq_refl Live).
- destruct(Rows rv eq_refl Ev Ne)as(Links&log0&Clear&pl&rows&n&bo&buf&address&floor&Bounds&prior&Roll&Low).
exact(restore_process_cache start call z bs pl rows n bo arr tx log0 buf address msg fence first floor packet rv prior
Ms Links Bounds Roll Low Clear Ev Live).
Qed.

End ClearArea.
End QcxG.

Module QcxH.
Import QY Qjd.
Import Base Classical.
Import words.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QcG1 QsI QbQN QcG0 QB4 QaN QjP QcI Qdn QCW Qfc QaWQ Qdu QNR QdP Qbw Qag Qac Qbg QQ QG Qab Qaa QJ Qaf Qao Qbq QDT QaU Qap QbI Qad Qae Qbp QN QT QU Qam QaV QbD Qo9 QsP Qbv Qaw QaL.
Open Scope N_scope.

Import HostMemory.
Import QcxD QcxE QcxF QcxG QaF QcR Qb8W QOt Qah Qir QcvY QaR QwZ Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate Yi guestAst.
Local Example finish_body:Ynw(strlit "create_finish")=Yh guestFn_create_finish.
Proof. vm_compute;reflexivity. Qed.

Section Writers.
Variables(start entry:S) (lower:N) (bs arr tx msg fence first packet:word 64).
Local Abbreviation P:=(fun s=>process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation root:=creation_body.









End Writers.

End ClearArea.
End QcxH.

Module QcxI.
Import QY Qjd.
Import Base Classical.
Import words.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QcG1 QsI QbQN QcG0 QB4 QaN QjP QcI Qdn QCW Qfc QaWQ Qdu QNR QdP Qbw Qag Qac Qbg QQ QG Qab Qaa QJ Qaf Qao Qbq QDT QaU Qap QbI Qad Qae Qbp QN QT QU Qam QaV QbD Qo9 QsP Qbv Qaw QaL.
Open Scope N_scope.

Import HostMemory.
Import QcxD QcxE QcxF QcxG QaF QcR Qb8W QOt Qah Qir QcvY QaR QwZ Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate Yi guestAst.
Import SourceSemantics.
Import QbG QcxH QcwN QMf Qn7 QcJ QaA Qar Qct QdC Qd0 Qwy Qh4 Qaz Qan Qai Qaj Qckq QIR Qgd.
Definition creation_restore_input bs pl rows n bo arr tx log buf msg fence first(s:S):=
Yaw s/\YpD s bs pl rows n bo arr tx log buf msg fence first.
Section Inputs.
Variables(start entry:S) (lower:N) (bs arr tx msg fence first packet:word 64).
Local Abbreviation P:=(fun s=>process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation root:=creation_body.



End Inputs.

 






End ClearArea.
End QcxI.

Module QcxJ.
Import QCo Qct.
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
Import Qb2 QbiR QbiQ QbiS QbQQ QY QT QU QZ Qap Qbh QaF QaU QQ Qu1 Qab QdA QJ QaV Qag QCo QcJ Qaa QaR Qaq QmE Qad Qbp Qct Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst.

Import QciI QMf Qcvt QcvW QcvY Qah Qir.
Import HostMemory.
Import Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcvu QcxD Q3X QcxI QIR Qn7 Ql7 Qac Qar QhH Q1S Qcks.
Section Driver.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(QcvW.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).

 
Definition install_key(s:S):=exists key wide,Yj s msg 32=Word key/\
Y7 s bs tx msg fence first wide/\Yb5 20 wide key.

Lemma install_cache(s:S):creation_restore_input bs pl rows n bo arr tx log buf msg fence first s ->
Ym6 s bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros(_&w&kb&X&_&item&addr&inner& (Place&Prefix) &Gap&Sep&_).
exists w,item;exact(conj Gap(conj Place(conj(proj1 Prefix)(conj Sep
(YEF s w item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Prefix))))).
Qed.

Theorem root_deposit(entry last:S)child r:
mapped entry ->owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->
YF entry child ->YH child ->
Ya entry(strlit "child")child ->Ya entry(strlit "msg")msg ->
install_key entry ->Yaw entry ->ordinary_publications start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns entry ->
evaluate(Yh guestFn_create_finish,entry)=(r,last) ->
Yaf r ->lower<=clock last ->G entry ->G last.
Proof.
intros M Owned Room Active ChildPlaced Ch Ms(key&wide&Cell&Tables&Query)Links Publish Run Flow Time(Reg&Cold&Cache).
pose proof(proj1 Reg)as(hp&os&fs&warm&H&Al&Cap&_).
destruct r as[[| | | |ret|tag err|event]|];try contradiction.
- destruct(YgrK entry last child msg ret M Active Ch Ms Run)
as(len&c&done_&Visit&Narg&Small&_&Msg&_&Fee&Install&Back).
pose proof(path_mapped _ _ _ _ M Visit)as Mc.
assert(Hc:Yo c hp)by(unfold Yo;rewrite(proj1 Fee);exact H).
destruct(YgrM c done_ hp len ret Mc Hc Cap Narg Small Install)
as(x&y&rv&Site&Code&Len&Limit&Fr&Gl&Body&Close& (m&addr&LocalMsg&Addr&Read) &High).
unfold Ya in Msg,LocalMsg;rewrite Msg in LocalMsg;injection LocalMsg as<-.
pose proof(YYY entry c x child _ _ ChildPlaced Fee Fr)as Step.
assert(E:addr=key).
{ destruct Step as[Ptr Top Align Size BG TG Dom Byte Older].
pose proof Tables as(h&_&_&_&Ph&_&_&_&_&_&Gap&Fits&_).
unfold Yo in Ptr,Ph;rewrite Ptr in Ph;injection Ph as<-.
unfold Yj in Read,Cell;rewrite Older in Read.
- rewrite Cell in Read;now injection Read.
- rewrite Yq by(pose proof(w2n_lt packet);lia);lia. }
subst addr.
assert(OwnedKey:YXQ bs tx msg fence first x).
{
exists key,wide;split;[exact Addr|split;[|exact Query]].
destruct Step as[Ptr Top Align Size BG TG Dom Byte Older].
exact(YFz entry x bs tx msg fence first _ _ wide Tables Ptr Top Align Size BG TG Dom Byte Older). }
pose proof(Yn _ _ _ _ _ _ Visit Site)as Hit.
pose proof(YaO _ _ _ _ Hit)as T;rewrite Run,Body in T;cbn[snd]in T.
assert(Rx:Ybs x bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)).
{ refine(YgG entry x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M Reg Owned Room Step _ _);
rewrite Gl,(proj1 Fee),FLOOKUP_UPDATE;reflexivity. }
assert(Ws:FLOOKUP(globals x)(strlit "ws")=FLOOKUP(globals entry)(strlit "ws"))by(rewrite Gl,(proj1 Fee),FLOOKUP_UPDATE;reflexivity).
pose proof(Publish x y hp len rv Hit OwnedKey Code Len Small Limit Body ltac:(lia)
(Yty entry x bs tx msg fence first owns _ _(proj1 Reg)Step Links)
(conj Rx(packet_cache_open start entry x _ _ bs pl rows n bo arr tx log buf msg fence first packet Step Ws Cold Cache)))as Py.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
destruct(evaluate_invariants _ _ _ _ Install)as(Di&_&Bi&_).
assert(Eq:Yy last=Yy y)by(rewrite<-Back;exact(f_equal(@Yy _)Close)).
injection Eq as Mem Globals.
pose proof(proj1(proj1 Py))as(top&_&_&_&Top&_).
refine(ordinary_keep start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
Owned Room y last top(YQ _ _ _ _ Body(path_mapped _ _ _ _ M Hit))Top _ _ _ _ Py).
+rewrite D,<-(f_equal(@memaddrs _ _)Close:memaddrs done_=memaddrs y),Di,(proj2 Mc),(proj2 M);reflexivity.
+rewrite B,<-(f_equal(@be _ _)Close:be done_=be y),Bi,(Qbh.reached_byte_order _ _ _ _ Visit);reflexivity.
+now rewrite Globals.
+split;intros;[now rewrite Globals|now rewrite Mem].
- change(tag=strlit "EvmErr")in Flow;subst tag.
destruct(Yirz entry last child hp err M Active ChildPlaced H Al Cap Run)as(Step&A&I&W).
split.
+exact(YgG entry last _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp M Reg Owned Room Step A I).
+exact(packet_cache_open start entry last hp hp bs pl rows n bo arr tx log buf msg fence first packet Step W Cold Cache).
Qed.
End Driver.

End ClearArea.
End QcxJ.

Module QcxK.
Import QY Qjd.
Import Base Classical.
Import words.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QcG1 QsI QbQN QcG0 QB4 QaN QjP QcI Qdn QCW Qfc QaWQ Qdu QNR QdP Qbw Qag Qac Qbg QQ QG Qab Qaa QJ Qaf Qao Qbq QDT QaU Qap QbI Qad Qae Qbp QN QT QU Qam QaV QbD Qo9 QsP Qbv Qaw QaL.
Open Scope N_scope.

Import HostMemory.
Import QcxD QcxE QcxF QcxG QaF QcR Qb8W QOt Qah Qir QcvY QaR QwZ Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate Yi guestAst.
Import SourceSemantics Parameters.
Import QbG QcxH QcwN QMf Qn7 QcJ QaA Qar Qct QdC Qd0 Qwy Qh4 Qaz Qan Qai Qaj Qckq QIR Qgd.
Definition creation_restore_input bs pl rows n bo arr tx log buf msg fence first(s:S):=
Yaw s/\YpD s bs pl rows n bo arr tx log buf msg fence first.
Import QcxI Qckt Qcku Qcks Qai Qaj.

Import Qckx Qckv QcxJ Qcvu QcvW Qau.
Local Example root_finish_fn:Ynw(strlit "create_finish")=Yh guestFn_create_finish.
Proof. vm_compute;reflexivity. Qed.
Section Inputs.
Variables(start entry:S) (lower:N) (bs arr tx msg fence first packet:word 64).
Local Abbreviation P:=(fun s=>process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation root:=creation_body.
Variables(pl rows n bo log buf ws dir:word 64)(floor:N)(stop:word 64)(owns:word 64->N->Prop).
Local Abbreviation Data:=(YEV bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns).
Definition root_child_result(process_input:S->word 64->S->Prop):=
(forall s ls rt fr mid,caller_path(Yn0(strlit "process_message"))Ye1 s root entry ->
reached root entry Ye1 s ->QJ.entry_call s(strlit "process_message")[Var Local(strlit "msg")]Ych ls rt ->
let call:=set_locals ls(dec_clock s)in Ya call(strlit "msg")msg ->
evaluate(Ych,call)=(Some(panSem.Return(ValWord fr)),mid) ->
lower<=clock mid ->process_input call fr mid/\Data mid).

Theorem root_exit_steps:
mapped start ->base_addr start=n2w sourceBase ->
YD QG.entry_call start lower ->
YC QG.entry_call start lower ->
reached QG.entry_call start root entry ->
YbM bs tx log bo arr floor ->
owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->
(forall call,reached root entry(Yh guestFn_create_finish)call ->
ordinary_publications start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns call) ->
root_child_result(fun _ _ mid=>P mid) ->
creation_exit_steps start entry lower bs arr tx msg fence first packet.
Proof.
intros M Base U Saved Root Geo Owned Room Publish Proc.
assert(Origin:forall q x,returned_creation_site start entry lower bs arr tx msg fence first packet q x ->
exists mid en fr,mapped mid/\Data mid/\YH fr/\Yl en=Yl mid/\
Ya en(strlit "child")fr/\reached Yjk en q x).
{ intros q x Origin.
destruct Origin as(s&ls&rt&fr&mid&Path&At&Enter&Name&Run&Cut&_&Tail).
pose proof(proj2(Proc s ls rt fr mid Path At Enter Name Run Cut))as Live.
pose proof(YbK root entry Ye1 s _ _ Ych ls rt At
ltac:(split;reflexivity)Enter)as Visit.
pose proof(Yn _ _ _ _ _ _ Root Visit)as Hit.
assert(Fr:YH fr).
{ refine(QA4.YcSQ start _ mid _ fr lower M Base
_ _(or_introl eq_refl)Hit Run Cut).
- intros a y f es b lm sh Ok V Loc Ent High Arena;exact(U a y f es b lm sh Ok V Loc Ent ltac:(lia)Arena).
- intros tag y scratch frame V High Sy A;exact(Saved tag y scratch frame V ltac:(lia)Sy A). }
pose proof(YQ _ _ _ _ Run(path_mapped _ _ _ _ M Hit))as Mm.
set(en:=set_var(strlit "child")(ValWord fr)(set_locals(locals s)mid))in*.
assert(Named:Ya en(strlit "child")fr)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
exists mid,en,fr;exact(conj Mm(conj Live(conj Fr(conj eq_refl(conj Named Tail))))). }
split;[|split].
- intros s ls rt fr mid Path At Enter call Name Run Cut.
exact(proj1(Proc s ls rt fr mid Path At Enter Name Run Cut)).
- intros q args x body ls rt r z Here At Site Cache Enter E Flow Cut.
refine(creation_undo_cache start x z bs arr tx msg fence first packet args body ls rt r
(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root At))Enter E Flow Cache _).
intros rv ->Exec Diff.
destruct(Origin q x Site)as(mid&en&fr&Mm& (Live&_) &Fr&Eq&Named&Tail).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Eq;exact Mm).
assert(Mk:Yitu q=true).
{ destruct q;cbn[YN]in Here;try contradiction;destruct Here as(-> &_);reflexivity. }
pose proof(tail_restores bs pl rows n bo arr tx log buf msg fence first floor Geo en fr Me Named Fr
(Yitq _ _ _ _ _ _ _ _ _ _ _ _ _ Geo mid en Eq Live)q x Tail Mk)as Init.
destruct(Yitq _ _ _ _ _ _ _ _ _ _ _ _ _ Geo x(set_locals ls(dec_clock x))eq_refl Init)as(L&Bag).
exact(Yitp _ bs pl rows n bo arr tx log buf msg fence first floor Geo L Bag).
- intros q args x body ls rt r z child Nm Here At Site Cache Active Fr Enter E Flow Cut.
destruct(Origin q x Site)as(mid&en&fr&Mm&Data0&Frame&Eq&Named&Tail).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Eq;exact Mm).
destruct(finish_tail en fr Me Named q x args Tail Here)as(-> &Ch&Ex).
assert(Act:YF x fr).
{ change(YF(Yl x)fr);rewrite Ex;unfold YF.
change(FLOOKUP(globals(set_global(strlit "ev")(ValWord fr)en))(strlit "ev")=Some(ValWord fr)).
cbn[set_global globals set_globals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(ChildEq:fr=child)by(change(QaF.YF x child)in Active;unfold QaF.YF in Act,Active;rewrite Act in Active;now injection Active);subst child.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root At))as Mx.
assert(Fn:body=Yh guestFn_create_finish).
{ rewrite(YDz _ _ _ _ _ _(proj1 Mx)Enter);exact root_finish_fn. }
subst body;set(call:=set_locals ls(dec_clock x))in*.
assert(Fc:Yl call=Yl(set_global(strlit "ev")(ValWord fr)mid)).
{ unfold call;change(Yl x=Yl(set_global(strlit "ev")(ValWord fr)mid));rewrite Ex.
change(Yl(set_global(strlit "ev")(ValWord fr)(Yl en))=
Yl(set_global(strlit "ev")(ValWord fr)(Yl mid)));now rewrite Eq. }
destruct(Yiu5 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
mid call fr Mm Geo Owned Room Fc Data0)as(Pre&Reg&Key).
pose proof(YbK root entry q x _ _ _ ls rt At Here Enter)as Visit.
exact(proj2(proj2(root_deposit start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
call z fr r Mx Owned Room Act Frame(Yiu4 x _ ls rt fr(proj1 Mx)Ch Enter)Nm Key(proj1 Pre)
(Publish call Visit)E Flow Cut
(conj Reg(conj(install_cache bo arr pl rows n bs msg tx log buf fence first call Pre)
(process_exit_frame start x call _ _ _ _ _ _ _ eq_refl Cache)))))).
Qed.
End Inputs.

End ClearArea.
End QcxK.

Module QcxL.
Import QcM Qag QT.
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
Import QaA Qar QY QU QdC QbG Qjd QRk Qaj QQ QdN QMD Qmb QSz Qbv Qxr QPQ QSl QQs Qab Qai QJ QQn QGP QXs QRE QIq QgE Qh4 QcW Qa7 QN QG Qaz Qad QiK QE5 QsI.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QWs QiD Qah Qa9 Qgx QeE QFP QaR.

Import alignment.

Import HostMemory.
Import QWJ QeW Qzk QBP Qn7 QSY Qan Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QG Qaf Qaa Qac QU Qbv QeJ Qxr Qb36 QiD Qb38 QaA QaR QcW QbG QdN Qi1 Qar QrN Qtc QiC Qyk QfP Qcr Qbs Qf3 Qcl QaO Qbp Qad QJ Qaz QaC QY Qlz QiK QrW QaL Qcc QgE QZ Qby QaV Qaj Qa7 QQ Qab Qam Qae Qdu Qb39 QiI Qaq QbR.
Open Scope N_scope.


Import Qce1 Q3X Qchl QcT7 QxJ QcvT QT Qh4 Qb3n Qb3o QD9 Qzr Q77 QbI QbF QmW QsP QaF2 QaY Qauq QEg.
Import Ast.
Import SourceSemantics.
Open Scope N_scope.


Import QcvU QcvS Qchj QcxH QcxI Qn7 QJ Qac Qab QIR Qni Qgd Qct QaC QCy Qcl0.
Definition creation_watch(msg log packet:word 64)(owns:word 64->N->Prop)(a:word 64):=
YB msg 176 a \/
(w2n log+YJ<=w2n a/\w2n a+8<=w2n packet/\
exists b len,owns b len/\YB b len a).
Theorem creation_cache_from_calls input ctxt s0 k lower bo arr pl rows n bs ws entry msg tx log buf dir floor fence first(regions:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
forall route last packet stop,
let owns:=Yah regions packet stop in
let registered:=fun s=>Y7 s bs tx msg fence first owns/\
Yl8 s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)in
wrapper_packet_origin start lower YdI route msg packet ->reached QG.entry_call start YdI route ->
evaluate(YdI,route)=(Some(panSem.Return(ValWord packet)),last) ->
lower<=clock last ->Ya route(strlit "msg")msg ->Yj route msg 24=Word(n2w 0) ->
Ya route(strlit "out")packet ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->

table_heap_frame entry route packet stop ->(forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->
FLOOKUP(globals route)key=FLOOKUP(globals entry)key) ->
(forall key,List.In key Yrn ->FLOOKUP(globals route)key=FLOOKUP(globals entry)key) ->
reached Ybf entry YdI route ->registered route ->
Ym6 route bs pl rows n bo arr tx log buf msg fence first ->
process_cache_exit start route bs arr tx msg fence first packet ->
(let cold:=fun s=>Ym6 s bs pl rows n bo arr tx log buf msg fence first in
let exit:=fun s=>process_cache_exit start s bs arr tx msg fence first packet in
(forall ls rt mid val,let en:=set_locals ls(dec_clock route)in
QJ.entry_call route(strlit "account_deployable")YD5(Yh guestFn_account_deployable)ls rt ->
reached create_branch route(Yh guestFn_account_deployable)en ->
evaluate(Yh guestFn_account_deployable,en)=(Some(panSem.Return val),mid) ->
clock last<=clock mid ->registered en ->cold en ->exit en ->
(Yvd tx log fence mid/\YBX mid bs tx log msg fence first owns/\(forall a,creation_watch msg log packet owns a ->memory mid a=memory route a)) /\registered mid/\Yaw mid/\YpD mid bs pl rows n bo arr tx log buf msg fence first/\cold mid/\exit mid/\(forall w q,YaC mid w q ->YaC route w q)) /\
(forall en mid val,reached create_branch route(Yh guestFn_process_create_message)en ->
evaluate(Yh guestFn_process_create_message,en)=(Some(panSem.Return val),mid) ->
clock last<=clock mid ->Ya en(strlit "msg")msg ->
registered en ->cold en ->exit en ->(forall w q,YaC en w q ->YaC route w q) ->(Yvd tx log fence en/\YBX en bs tx log msg fence first owns/\(forall a,creation_watch msg log packet owns a ->memory en a=memory route a)) ->Yaw en ->YpD en bs pl rows n bo arr tx log buf msg fence first ->exit mid)) ->
process_cache_exit start last bs arr tx msg fence first packet.
Proof.
intros D start M BL LX route last packet stop owns registered Origin Visit Run Cut Msg Zero Out Room Span Heap Keys Globals Path Reg Cold Init(Deploy&Create).
set(P:=fun s=>process_cache_exit start s bs arr tx msg fence first packet).
set(Q0:=fun s=>registered s/\Ym6 s bs pl rows n bo arr tx log buf msg fence first).
assert(Fr:forall u v,Yl v=Yl u ->P u ->P v)
by(intros u v;exact(process_exit_frame start u v bs arr tx msg fence first packet)).
assert(F0:forall u v,Yl v=Yl u ->Q0 u ->Q0 v).
{ intros u v E(T&C);split.
- exact(Yf9 u v bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns E T).
- exact(creation_cache_frame u v bs pl rows n bo arr tx log buf msg fence first E C). }
set(Q:=fun s=>(forall w q,YaC s w q ->YaC route w q) /\Q0 s/\(Yvd tx log fence s/\YBX s bs tx log msg fence first owns/\(forall a,creation_watch msg log packet owns a ->memory s a=memory route a)) /\Yaw s/\YpD s bs pl rows n bo arr tx log buf msg fence first).
assert(Fq:forall u v,Yl v=Yl u ->Q u ->Q v).
{ intros u v E(Back&T& (Fees&J&Same) &Ln&w&kb&X&Pack).
split.
{ intros a q Z;exact(Back a q(YqH v u a q Z(f_equal Yy(eq_sym E))
(f_equal memaddrs(eq_sym E))(f_equal be(eq_sym E)))). }
assert(SameV:forall a,creation_watch msg log packet owns a ->memory v a=memory route a).
{ intros a W;rewrite(f_equal(@memory _ _)E:memory v=memory u);exact(Same a W). }
refine(conj(F0 u v E T)(conj(conj(YLD _ _ _ u v E Fees)(conj(Yhr8 u v bs tx log msg fence first owns E J)SameV))(conj(Yce u v E Ln)_))).
exists w,kb,X;exact(YiTK u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LX E Pack). }
pose proof(path_mapped _ _ _ _ M Visit)as Mr.
assert(At:reached YdI route create_branch route).
{ rewrite(proj2 YqO);eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|].
exact(branch_run _ _ _ _ _(Yero route last msg _ Msg Zero Run)). }
assert(Outer:reached QG.entry_call start create_branch route)by(exact(Yn _ _ _ _ _ _ Visit At)).
change(P last).
refine(Yerp route last _ msg packet P Mr Out Msg Zero Run Init _ _).
- intros r mid Ev Good Time.
refine(Yern route packet P Fr Mr Out Q mid r Fq Ev Good Init _ _ _).
+intros ls rt z v en Enter To Ex T Live.
destruct(Deploy ls rt z v Enter To Ex ltac:(lia)
(proj1(F0 route en eq_refl(conj Reg Cold))) (proj2(F0 route en eq_refl(conj Reg Cold)))Live)as(J&R&Ln&Bag&C&L&Back).
refine(conj L(conj(conj Back(conj(conj R C)(conj J(conj Ln Bag))))_)).
refine(Ytf _ en z _(strlit "evm_empty")_ Ex).
exact(YeE input ctxt s0 k _ _ en(strlit "evm_empty")D
(Yn _ _ _ _ _ _ Outer To) (or_introl eq_refl)).
+intros en z v To Ex T Name(Back& (R&C) &J&Ln&Bag)Live.
exact(Create en z v To Ex ltac:(lia) (Name msg Msg)R C Live Back J Ln Bag).
+intros en z v To Output E Ex Live.
exact(packet_cache_writes start en z bs arr tx msg fence first packet _ _
(path_mapped _ _ _ _ Mr To)Output Room(or_intror(conj eq_refl E))Ex Live).
- intros post To Ex Output Live.
exact(packet_cache_writes start post last bs arr tx msg fence first packet _ _
(path_mapped _ _ _ _ Mr To)Output Room(or_introl eq_refl)Ex Live).
Qed.

End ClearArea.
End QcxL.

Module QcxM.
Import QcM QfJ.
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
Import Qiq Qir Qar QT Qah QQg QdC QNS Qau Qax Qan Qaj Qa9 QlK QdE QcT QQ QcB Qbv Qai Qcz QfM Qaf QJ Qcd QcUw QcV8 QRv QcPi QagU QhH Qh4 Qaa Qjb QN QG QjX Qct Qh8 QTm.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QkP QcM QhF QfJ Qar QrP QnZ Qac Qfy QpL Qia QcUs QeN Qad.
Open Scope N_scope.


Import Q6Z Qn7 Qchj Ql7 Qb6 QaR Qas Qaq Qaz QaC QiD.

Import Qcl2 Qk6 Qjg Q1S QaA QIR.

Import Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Theorem root_deploy_cache input ctxt s0 k lower s t ret bs pl rows n bo arr tx log buf msg fence first ws kb packet owns X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
wrapper_packet_origin start lower(Yh guestFn_account_deployable)s msg packet ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(Yh guestFn_account_deployable,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n YG<=w2n bs ->Yaw s ->Ybt s log ->
Y2D s bs tx msg fence first owns ->Yy2 s msg ->
Yi9 s bs pl rows n bo arr tx log buf msg fence first ws kb X ->
forall stop:word 64,
Y7 t bs tx msg fence first owns ->
owns packet(w2n stop-w2n packet) ->w2n packet+96<=w2n stop ->
process_cache_exit start s bs arr tx msg fence first packet ->
Yi9 t bs pl rows n bo arr tx log buf msg fence first ws kb X/\
Ym6 t bs pl rows n bo arr tx log buf msg fence first/\
process_cache_exit start t bs arr tx msg fence first packet/\
(forall v q,YaC t v q ->YaC s v q).
Proof.
intros D start(site&ls&ret0&At&Enter&_&_&_&_&Later)U P Run Time Sponge Links(J&_)
((key&extra&Name&Group&Query) &Cell)Placement Seed.
pose proof Seed as(_&item&address&L&Place&Gaps&JGap&Empty&Rows&Sep).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
assert(Wrapper:reached QG.entry_call start Ybf(set_locals ls(dec_clock site))).
{ eapply reached_child;[exact At|eapply bound_run;exact Enter]. }
destruct(Y8J start _(proj1 M)Wrapper)as(st&Init&From).
pose proof(Yn _ _ _ _ _ _ From Later)as Path.
pose proof(YP _ _(proj1 M)_ _ Init)as C.
assert(Origin:forall p u,reached Yem st p u ->
FLOOKUP(globals u)YaH=FLOOKUP(globals(YcC start))YaH).
{ intros p u Route.
assert(Stable:keeps_key YaH YsP Yem=true)by(vm_compute;reflexivity).
rewrite(proj2(Yak _ _(proj1 nibble_key_checked)_ _ _ _ C Stable Route)).
exact(Y20 input ctxt s0 k st D Init). }
pose proof Place as(_& (hp&_&_&_&_& (Ws&_)) &_).
rewrite(proj2(Yak _ _(proj1 ws_pointer_after_init)_ st _ s C(proj2 ws_pointer_after_init)Path))in Ws.
destruct(Y5l input ctxt s0 k st D Init)
as(h&other&block&row&_&_&_&_&_&Work& (Other&_) &_).
rewrite Ws in Other;injection Other as<-.
pose proof Rows as(_& (_&_&_&_&_&RM&_) &_).
destruct(YiTe input ctxt s0 k st _ s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D Init Path RM J)as(High&Order&_&Before&After&_).
pose proof(YvE s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first RM Links ltac:(lia))as Ix.
destruct(Placement key(Cell key Name))as(Al&Low).
pose proof(Y5H s bs tx msg fence first _ key Group Al Low Query)as Key.
destruct deploy_getter_obs_tables as(T1&T2&T3&T4&T5).
assert(Ob:Yiu8(Yh guestFn_account_deployable)=true)by reflexivity.
pose proof(evaluate_clock _ _ _ _ Run)as Tk.
destruct(YkR Yiu8 start s _ lower T1 T2 T3 T4 T5(fun _=>eq_refl)(fun _ _=>eq_refl)
M(Qau.Yae _ _ _ D)U P Ob(Yn _ _ _ _ _ _ Wrapper Later)ltac:(lia))
as(top&fp&sp& (_&Fp&Sp) & (_&_&B1&B2&_)).
intros stop Tables PacketOwned Span
(world&old&kept&bytes&Guard&MsgGap&Owned&Size&OldWork&_&Prior&Gap&Apart&_).
destruct(YXS bs pl rows n bo arr tx log buf msg fence first ws kb X s Seed)as(stamp&Pin).
pose proof(proj2(Y6r bs pl rows n bo arr tx log buf msg fence first ws kb X stamp s Pin))as AtStart.
destruct(live_cache_unique s ws(fst stamp)world old AtStart Prior)as(Ew&Ei).
subst world old.
pose proof(YiU7 stamp X ws kb Yem st input ctxt s0 k s t sp key ret lower bs pl rows n bo arr tx log buf msg fence first
D Origin Init Path Work Before After U P Run Time Sp ltac:(lia)Sponge Order Name Key Ix Pin)
as Post.
split;[exact(proj1(Y6r bs pl rows n bo arr tx log buf msg fence first ws kb X stamp t Post))|].
destruct Post as(_&newer&ptr&group& (Placed&Prefix) &Loc&JGap' &_&_&_&Eq&_).
subst newer.
pose proof(YEF t ws(fst stamp)kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Prefix)as Current.
split.
- exists ws,(fst stamp);exact(conj Loc(conj Placed(conj(proj1 Prefix)(conj JGap' Current)))).
- split.
2:{ intros v q Z;destruct(live_cache_unique t v q ws(fst stamp)Z(proj1 Prefix))as(<- & <-);exact Prior. }
exists ws,(fst stamp),(fun b len=>owns b len \/Ymo ws(fst stamp)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len),(w2n stop-w2n packet).
refine(conj _(conj MsgGap(conj(or_introl PacketOwned)(conj _(conj Work(conj Placed
(conj(proj1 Prefix)(conj Gap(conj _(Yid t bs tx msg fence first _ _ Tables Current)))))))))).
+right;left;right;auto.
+lia.
+intros b len Seg Late;split;[exact(proj1(Apart _ _ Seg Late))|right;right;right;exact Seg].
Qed.

End ClearArea.
End QcxM.

Module QcxN.
Import QcM QfJ Qwy.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QaA Qar QT QU QNS QbG Qan QiC Qai QdA QJ QIR QWr Qh4 QaR QN QG Qd0 Qct QXh QQ Qaj Qab Qb3O Qb3N Qf7 Qgg Qb3M Qaa Qao Qaf QZ QY Qb3j QcJ Qaq Qad Qcl2 QQg QdC QhH.
Open Scope N_scope.

Import SourceSemantics.
Import panProps.

Local Opaque evaluate Yi guestAst.

Import QcxM Qn7 Qfn Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Theorem deploy_keeps_caches input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first(base:word 64->N->Prop)en mid val packet stop:
let owns:=Yah base packet stop in
let registered:=fun s=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=floor ->w2n pl<=w2n arr+128 ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->
Y2D en bs tx msg fence first owns ->
Ybt en log ->Yy2 en msg ->
wrapper_packet_origin start lower(Yh guestFn_account_deployable)en msg packet ->
reached QG.entry_call start(Yh guestFn_account_deployable)en ->
evaluate(Yh guestFn_account_deployable,en)=(Some(panSem.Return val),mid) ->
lower<=clock mid ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
registered en ->Yaw en ->YpD en bs pl rows n bo arr tx log buf msg fence first ->
process_cache_exit start en bs arr tx msg fence first packet ->
registered mid/\Yaw mid/\YpD mid bs pl rows n bo arr tx log buf msg fence first/\
Ym6 mid bs pl rows n bo arr tx log buf msg fence first/\
process_cache_exit start mid bs arr tx msg fence first packet/\
(forall v q,YaC mid v q ->YaC en v q).
Proof.
intros owns registered D start U P Nib Sponge Pl Floor Arr Included OperandSeed Journal Placement Origin Root Run Time Room Fit Init Links Bag Prior.
pose proof OperandSeed as((key&extra&Addr&Gr&Operand) &_).
set(wide:=fun b len=>owns b len \/extra b len).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
assert(Protect:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->wide b len)
by(intros b len R;left;left;exact(Included _ _ R)).
pose proof Gr as(h0&os0&fs0&ws0&Ptr0&_&_&Bt&Tf&Fm&Mf&_).
set(a:=(msg+n2w 16)%w).
assert(Offset:w2n a=w2n msg+16)by(unfold a;apply Yq;pose proof(w2n_lt packet);lia).
assert(Sub:forall x len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop x len ->wide x len)
by(intros x len[R|R];left;[left;now apply Included|now right]).
assert(Out:Yaw mid/\Ybs mid bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet(w2n stop-w2n packet) /\
forall q,q=a ->memory mid q=memory en q).
{ refine(YiV2 _(or_introl eq_refl)input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide en mid val
(fun q=>q=a)D U P Nib Sponge Pl Floor Arr(wrapper_under_output input ctxt s0 k lower _ _ _ _ D Origin)Root Run Time Room Sub ltac:(intros q ->;lia)_
(Y98 _(or_introl eq_refl)en lower bs tx msg fence first wide key(path_mapped _ _ _ _ M Root)
ltac:(apply Protect;left;left;left;auto)ltac:(apply Protect;left;right;auto)Addr Operand) (conj Gr(proj2 Init))Links).
split.
- refine(Y6R _ en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide
(fun q=>q=a) (or_introl eq_refl) (path_mapped _ _ _ _ M Root)Sub _(ex_intro _ key(conj Addr Operand))).
intros q ->;exists fence,(w2n first-w2n fence);split;[apply Protect;right;auto|unfold YB;lia].
- intros body x z v Kind At Ev Cut Reg.
pose proof(Yn _ _ _ _ _ _ Root At)as To.
destruct(wrapper_path_nibble input ctxt s0 k lower _ en msg packet body x pl D Origin At Nib)as(nib&Bound&Gap).
pose proof(YP _ _(proj1 M)_ _ To)as C.
split.
+exact(account_witness_mode false body input ctxt s0 k x z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ nib v wide
Kind ltac:(left;left;apply Included;left;left;right;right;right;right;right;auto)D To Bound ltac:(lia)ltac:(lia)ltac:(lia)U P Reg Ev Cut).
+destruct(proj1 Reg)as(h&old&fresh&warm&Ptr&Align&Max&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
intros q ->;pose proof(Fits packet(w2n stop-w2n packet)(or_introl(or_intror(conj eq_refl eq_refl)))).
destruct Kind as[->| ->].
*apply(YjQ x z a v C);[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia)Bound);try assumption;lia.
*apply(YDq x z a v C);[|exact Ev].
apply(YDG input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia)Bound);try assumption;lia.
}
destruct Out as(Ln& (Wide&Reg) &_).
pose proof(Yej mid bs tx msg fence first owns wide Wide(fun b len Own=>or_introl Own))as Tables.
split;[exact(conj Tables Reg)|]. split;[exact Ln|].
destruct Bag as(world&kb&X&Old).
destruct(root_deploy_cache input ctxt s0 k lower en mid val bs pl rows n bo arr tx log buf msg fence first world kb packet owns X
D Origin U P Run Time ltac:(lia)Links Journal OperandSeed Placement Old stop Tables
(or_intror(conj eq_refl eq_refl))Fit Prior)as(Bundle&Result).
split;[exists world,kb,X;exact Bundle|exact Result].
Qed.

End ClearArea.
End QcxN.

Module QcxO.
Import QcM QfJ.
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
Import QcQF QbJ Qhh Qbep Qar QY QT QU QIG QdC QNS QcG1 Qb3A Qjd Qan Qaj QaC QaN QQ QcI Qdn Qbv Qab Qai QbQN QjV QJ QcUx QcV9 Qni QRv QcPi QagU QhH Qvu QCy Qh4 Qaa QN QdF QG Qaz Qct QTm.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation after_mark:=(Seq(Yts(strlit "increment_nonce")[Var Local(strlit "target")])Ye1).

Import QmR Qk6.
Theorem pinned_creation_prefix stamp input ctxt initial k lower(entry s:S)msg packet bs pl rows n bo arr tx log buf fence first owns world kb X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
wrapper_packet_origin start lower creation_body entry msg packet ->
Ya entry(strlit "msg")msg ->YBX entry bs tx log msg fence first owns ->
Yaw entry ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
w2n(YE bs)+59<=w2n tx ->w2n YG<=w2n bs ->
caller_path(Yn0(strlit "process_message"))Ye1 s creation_body entry ->
lower<=clock s ->
Ydp stamp entry bs pl rows n bo arr tx log buf msg fence first world kb X ->
Ydp stamp s bs pl rows n bo arr tx log buf msg fence first world kb X.
Proof.
intros D start U P(site&l&v&Seen&Bound&_&_&_&_&Later)Msg
(((Storage&_) &Key) &Names&_&_&Place&_)Links BL LX Gap Sponge Path Cut Seed.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst initial D)(YR _ _ _ D)).
assert(Wrapper:reached QG.entry_call start Ybf(set_locals l(dec_clock site))).
{ eapply reached_child;[exact Seen|eapply bound_run;exact Bound]. }
destruct(Y8J start _(proj1 Map)Wrapper)as(st&Init&From).
pose proof(Yn _ _ _ _ _ _ From Later)as Route.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Map Wrapper)Later)as M.
destruct(YhpR entry s msg tx fence M Msg Storage Path)as(z&AtZ&Rest&Data&Dom&Byte&Named).
destruct(Qjd.YvB creation_body entry _ Ye1 s _ after_mark z AtZ Rest eq_refl)as(marked&Execute&After&AtMark).
destruct(Qjd.YvB creation_body entry _ Ye1 s _ Ye1 marked AtMark After eq_refl)as(charged&Inc&EndPath&_).
pose proof(Qb3A.YUS _ _ _ _ EndPath eq_refl)as SameSite;subst charged.
pose proof(path_mapped _ _ _ _ M AtZ)as Mz.
destruct(YhpC entry z bs tx msg fence first owns Data Dom Byte Key)as(key&extra&Field&Gr&Operand).
assert(Target:Yj entry msg 32=Word key)by(unfold Yj in*;now rewrite(f_equal fst Data:memory z=memory entry)in Field).
pose proof(Named key Target)as LocalKey.
destruct(Place key Target)as(Al&Low).
pose proof(Y5H z bs tx msg fence first _ key Gr Al Low Operand)as Kz.
assert(Bz:Ydp stamp z bs pl rows n bo arr tx log buf msg fence first world kb X).
{ refine(Yyp stamp entry z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LX _ Seed).
exact(conj(f_equal snd Data)(conj Dom(conj Byte(fun a _=>f_equal(fun d=>fst d a)Data)))). }
set(builder:=BuilderKeyBuffer buf).
assert(Tz:Ybu z bs pl rows n bo arr tx log builder msg fence first).
{ pose proof Bz as(_&item&address&L&_&_&_&_& (_& (_&_&_&_&_&RM&_) &_) &_).
pose proof(YG3 entry z Data Dom Byte Links)as W.
pose proof(YvE z bs pl rows n bo arr tx log builder msg fence first RM W Gap)as Ix.
pose proof RM as(_&_&_&_&_&_&_&_&_&_&_&_&B&T&_).
destruct(W bs tx B T)as(Order&Fields&_).
exact(conj RM(conj(proj2(proj2 Ix))(conj Order Fields))). }
destruct(Y5L z marked _ _ Execute)as(pc&ls&sh&rv&fin& (args&Actual&Lookup&Tick) &Body&Shape& ->).
assert(Fn:FLOOKUP Yi(strlit "mark_account_created")=Some([(strlit "addr",One)],(Yh guestFn_mark_account_created,One)))by(vm_compute;reflexivity).
rewrite(proj1 Mz)in Lookup;destruct(Yd1 _ _ _ _ _ _ _ _ Fn Lookup)as(w& -> &Addr& ->).
cbn[extra.OPT_MMAP eval]in Actual;unfold Ya in LocalKey;rewrite LocalKey in Actual;injection Actual as<-.
set(en:=set_locals ls(dec_clock z))in*.
destruct(Ynz z en bs pl rows n bo arr tx log builder msg fence first key eq_refl Tz Kz)as(Te&Ke).
pose proof(YiUA stamp en fin bs pl rows n bo arr tx log buf msg fence first key rv world kb X Mz BL LX Te Addr Ke Body
(pinned_frame stamp z en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LX eq_refl Bz))as Bf.
destruct(YSf en fin bs pl rows n bo arr tx log builder msg fence first key rv Mz Te Addr Ke Body)as(Tf&Keep&_).
pose proof(Yb9 en fin bs tx msg fence first key Keep Ke)as Kf.
set(m:=set_locals(locals z)fin)in*.
pose proof(path_mapped _ _ _ _ M AtMark)as Mm.
destruct(Y5L m s _ _ Inc)as(b&ll&rt&value&last&Enter&Call&_& ->).
pose proof Enter as(vs&Act&Look&_).
assert(Decl:FLOOKUP Yi(strlit "increment_nonce")=Some([(strlit "addr",One)],(Yh guestFn_increment_nonce,One)))by(vm_compute;reflexivity).
rewrite(proj1 Mm)in Look;destruct(Yd1 _ _ _ _ _ _ _ _ Decl Look)as(w& -> &Arg& ->).
cbn[extra.OPT_MMAP eval]in Act;change(FLOOKUP(locals z)(strlit "target"))with(FLOOKUP(locals m)(strlit "target"))in LocalKey.
rewrite LocalKey in Act;injection Act as<-.
set(u:=set_locals ll(dec_clock m))in*.
assert(V:reached creation_body entry(Yh guestFn_increment_nonce)u).
{ eapply reached_child;[exact(reached_child _ _ _ _ _ _ AtMark(seq_left_run _ _ _))|eapply called_run;exact Enter]. }
destruct(Ynz fin u bs pl rows n bo arr tx log builder msg fence first key eq_refl Tf Kf)as(Tu&Ku).
pose proof(proj1(Ymb creation_body entry _ u log(proj1 M)ltac:(split;reflexivity)V Names))as J.
apply(pinned_frame stamp last(set_locals(locals m)last)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LX eq_refl).
exact(YiTf stamp X world kb input ctxt initial k st u last key lower bs pl rows n bo arr tx log buf msg fence first value
D Init(Yn _ _ _ _ _ _ Route V)U P Mm Tu Arg(or_intror Ku)J Sponge Call Cut
(pinned_frame stamp fin u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LX eq_refl Bf)).
Qed.
Import Qac QfJ Q6Z Qn7 Q3X Qchj Ql7 Qb6 QaR Qas Qaq Qaz QaC QiD.

Import Qcl2 Qk6 Qjg Q1S QaA QIR.


 
Theorem creation_prefix_caches input ctxt initial k lower(entry s call:S)msg packet bs pl rows n bo arr tx log buf fence first owns(stop:word 64):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
wrapper_packet_origin start lower creation_body entry msg packet ->
Ya entry(strlit "msg")msg ->YBX entry bs tx log msg fence first owns ->
Yaw entry ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
w2n(YE bs)+59<=w2n tx ->w2n YG<=w2n bs ->
caller_path(Yn0(strlit "process_message"))Ye1 s creation_body entry ->
lower<=clock s ->
Yl call=Yl s ->
YpD entry bs pl rows n bo arr tx log buf msg fence first ->
Y7 call bs tx msg fence first owns ->
owns packet(w2n stop-w2n packet) ->w2n packet+96<=w2n stop ->
process_cache_exit start entry bs arr tx msg fence first packet ->
YpD call bs pl rows n bo arr tx log buf msg fence first/\
Ym6 call bs pl rows n bo arr tx log buf msg fence first/\
process_cache_exit start call bs arr tx msg fence first packet/\
(forall v q,YaC call v q ->YaC entry v q).
Proof.
intros D start U P Origin Name Seed Links BL LX Limit Sponge Path Time E
(ws&kb&X&Old)Tables PacketOwned Span
(world&old&kept&bytes&Guard&MsgGap&Owned&Size&OldWork&_&Prior&Gap&Apart&_).
destruct(YXS bs pl rows n bo arr tx log buf msg fence first ws kb X entry Old)as(stamp&Pin).
pose proof(proj2(Y6r bs pl rows n bo arr tx log buf msg fence first ws kb X stamp entry Pin))as AtStart.
destruct(live_cache_unique entry ws(fst stamp)world old AtStart Prior)as(Ew&Ei).
subst world old.
pose proof(pinned_creation_prefix stamp input ctxt initial k lower entry s msg packet bs pl rows n bo arr tx log buf fence first owns ws kb X
D U P Origin Name Seed Links BL LX Limit Sponge Path Time Pin)as Moved.
pose proof(pinned_frame stamp s call _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LX E Moved)as Post.
split;[exists ws,kb,X;exact(proj1(Y6r bs pl rows n bo arr tx log buf msg fence first ws kb X stamp call Post))|].
destruct Post as(_&newer&ptr&group& (Placed&Prefix) &Loc&JGap' &_&_&_&Eq&_).
subst newer.
pose proof(YEF call ws(fst stamp)kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Prefix)as Current.
split.
- exists ws,(fst stamp);exact(conj Loc(conj Placed(conj(proj1 Prefix)(conj JGap' Current)))).
- split.
2:{ intros v q Z;destruct(live_cache_unique call v q ws(fst stamp)Z(proj1 Prefix))as(<- & <-);exact Prior. }
exists ws,(fst stamp),(fun b len=>owns b len \/Ymo ws(fst stamp)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len),(w2n stop-w2n packet).
refine(conj _(conj MsgGap(conj(or_introl PacketOwned)(conj _(conj OldWork(conj Placed
(conj(proj1 Prefix)(conj Gap(conj _(Yid call bs tx msg fence first _ _ Tables Current)))))))))).
+right;left;right;auto.
+lia.
+intros b len Seg Late;split;[exact(proj1(Apart _ _ Seg Late))|right;right;right;exact Seg].
Qed.

End ClearArea.
End QcxO.

Module QcxP.
Import Qfn.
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
Import Qir Qhh Qar QT Qah QU Qan Qaj Qa9 QaC QlK QdE QQ QcB Qbv Qai Qaf QJ Qcd QRv QclM QagU QhH Qh4 Qaa Qjb QaR QN QG Qaz Qct Qh8.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Q6Z Qn7 Qchj Ql7 Qb6 QaR Qas Qaq Qaz QaC QiD.

Import Qcl2 Qk6 Qjg Q1S QaA QIR.

Import QfJ QcM Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Theorem creation_pre_cache input ctxt s0 k lower s t ret bs pl rows n bo arr tx log buf msg fence first key packet(stop:word 64)owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
wrapper_packet_origin start lower(Yh guestFn_get_pre_state_account)s msg packet ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(Yh guestFn_get_pre_state_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n YG<=w2n bs ->
w2n(YE bs)+59<=w2n tx ->Yaw s ->
Ycb s bs tx msg fence first key ->Ya s(strlit "addr")key ->
Y7 t bs tx msg fence first owns ->
owns packet(w2n stop-w2n packet) ->w2n packet+96<=w2n stop ->
YpD s bs pl rows n bo arr tx log buf msg fence first ->
process_cache_exit start s bs arr tx msg fence first packet ->
Ym6 t bs pl rows n bo arr tx log buf msg fence first/\
process_cache_exit start t bs arr tx msg fence first packet/\
YpD t bs pl rows n bo arr tx log buf msg fence first/\
(forall w q,YaC t w q ->YaC s w q).
Proof.
intros D start(site&ls&ret0&At&Enter&_&_&_&_&Later)U P Run Time Before After Sponge KeyGap Links Key Name Tables PacketOwned Span
(ws&kb&X&_&item&address&L&Place&Loc&JGap' &Empty&Rows&Sep)
(world&old&kept&bytes&Guard&MsgGap&Owned&Size&OldWork&_&Prior&Gap&Apart&_).
destruct(live_cache_unique s ws item world old(proj1(proj2 Place))Prior)as(Ew&Ei).
subst world old.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
assert(Wrapper:reached QG.entry_call start Ybf(set_locals ls(dec_clock site))).
{ eapply reached_child;[exact At|eapply bound_run;exact Enter]. }
destruct(Y8J start _(proj1 M)Wrapper)as(st&Init&From).
pose proof(Yn _ _ _ _ _ _ From Later)as Path.
pose proof(YP _ _(proj1 M)_ _ Init)as C.
assert(Origin:forall p u,reached Yem st p u ->
FLOOKUP(globals u)YaH=FLOOKUP(globals(YcC start))YaH).
{ intros p u Route.
assert(Stable:keeps_key YaH YsP Yem=true)by(vm_compute;reflexivity).
rewrite(proj2(Yak _ _(proj1 nibble_key_checked)_ _ _ _ C Stable Route)).
exact(Y20 input ctxt s0 k st D Init). }
pose proof Place as(_& (hp&_&_&_&_& (Ws&_)) &_).
rewrite(proj2(Yak _ _(proj1 ws_pointer_after_init)_ st _ s C(proj2 ws_pointer_after_init)Path))in Ws.
destruct(Y5l input ctxt s0 k st D Init)
as(h&other&block&row&_&_&_&_&_&Work& (Other&_) &_).
rewrite Ws in Other;injection Other as<-.
pose proof Rows as(_& (_&_&_&_&_&RM&_) &_).
pose proof(YvE s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first RM Links KeyGap)as Ix.
destruct(Yk3 s bs tx msg fence first key Key(proj2(proj2 Ix)))as(Tx&Bl).
destruct(Yiuj input ctxt s0 k lower Yem st s t bs pl rows n bo arr tx first log
(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n tx)L key ret ws item kb D Origin M Init Path U P
(conj Place Rows)Before After Sponge Work Tx Bl Name Run Time)as(PlaceT&RowsT).
assert(Bag:YpD t bs pl rows n bo arr tx log buf msg fence first).
{ exists ws,kb,(fun _ _=>False);split.
- exact(Yej t bs tx msg fence first _ owns Tables(fun _ _ bad=>False_rect _ bad)).
- exists item,address,L;refine(conj PlaceT(conj Loc(conj JGap'(conj _(conj RowsT _))))).
+intros b len Bad;contradiction.
+intros q I b len c width[Bad|Zone]Seg;[contradiction|exact(Sep q I b len c width(or_intror Zone)Seg)]. }
destruct PlaceT as(Placed&Prefix).
pose proof(YEF t ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Prefix)as Current.
split.
- exists ws,item;exact(conj Loc(conj Placed(conj(proj1 Prefix)(conj JGap' Current)))).
- split.
2:{ split;[exact Bag|];intros w q Q.
destruct(live_cache_unique t w q ws item Q(proj1 Prefix))as(-> & ->);exact Prior. }
exists ws,item,(fun b len=>owns b len \/Ymo ws item bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len),(w2n stop-w2n packet).
refine(conj _(conj MsgGap(conj(or_introl PacketOwned)(conj _(conj OldWork(conj Placed
(conj(proj1 Prefix)(conj Gap(conj _(Yid t bs tx msg fence first _ _ Tables Current)))))))))).
+right;left;right;auto.
+lia.
+intros b len Seg Late;split;[exact(proj1(Apart _ _ Seg Late))|right;right;right;exact Seg].
Qed.

End ClearArea.
End QcxP.

Module QcxQ.
Import QclB QaC QCo QIR QTm Qgd QhH QkU Qcvb QcvW Qcva QdC.

Import Qb7 QdD QSO QbR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qgd QY QT QbZ Qa3 Qks QU Qts Qau QbG Qbh QiC QaF Qaj QfH QQ QaL Qdk Qe3 Qv7 Qab Qai Qbn Qjs QBD Qg7 QFF QQJ Qeh QJ QaV Qac Qag QSa QzT QvV QI7 QcJ QiI QIp QnK QeH Qh4 Qcf Qfc Qaa QaR QMV QN QG QdQ Qad Qbp Qbi Qct.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import QcvY QcvT Q3X Qn7.
Import HostMemory.
Import Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QUd QVO QaU QdG Qcvl Qaq Qap Qcvm QclO QcGh QcGi Q9B QbQQ QZ QY QxJ Qah Qcl0.

Section Creation.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Done s:= (process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation live_child_cache:= (QcvW.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).

Local Example after_read_keys:
forallb(fun k=>call_global_check k(preserves_key k 5)Y0t)Yrn=true.
Proof. vm_compute;reflexivity. Qed.


 
Import QcM QfJ.
Lemma creation_read_suffix raised(s t:S)child ret:
YH child ->mapped s ->YF s child ->
evaluate(Y0t,s)=(Ydt raised ret,t) ->
owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->
owns(n2w 88)(w2n bs+80-88) ->
live_child_cache s ->transfer_fields s msg tx fence child owns ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
owns fence(w2n first-w2n fence) ->Yvd tx log fence s ->
Yaw s ->YpD s bs pl rows n bo arr tx log buf msg fence first ->
(forall v q,YaC t v q ->YaC s v q) /\
(live_child_cache t/\transfer_fields t msg tx fence child owns) /\
Yvd tx log fence t/\Yaw t/\YpD t bs pl rows n bo arr tx log buf msg fence first/\
(forall i,i+8<=176 ->Yj t msg i=Yj s msg i) /\
forall a,Y6P tx log owns a ->memory t a=memory s a.
Proof.
intros Fr M Ev Run Owned Room Prefix((Group&Cat) &Cold&Cache) (Rows&Link&Src&Dst)BL LX Fence Fees Links(w&kb&X&Bundle).
pose proof Group as(hp&os&fs&warm&H&A&Max&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
set(Q:=fun x:S=>Yo x hp/\memaddrs x=memaddrs s/\be x=be s/\
Yj x child 112=Word msg/\forall a,w2n a+8<=w2n hp ->memory x a=memory s a).
assert(End:Q t).
{ refine(Yhr0 Q child Fr _ _ _ raised s t ret M(conj _ Ev)Run).
- intros x y _ E D B(P&Dom&Byte&Child&K).
unfold Q,Yo,Yj;rewrite(f_equal snd E:globals y=globals x),(f_equal fst E:memory y=memory x),D,B.
exact(conj P(conj Dom(conj Byte(conj Child K)))).
- intros x(P&_);exists hp;auto.
- intros x y h _[P S0 Al Span Bs Ts D B L]_ _ Cells(P' &Dom&Byte&Child&K).
unfold Yo in P,P';rewrite P in P';injection P' as ->.
refine(conj S0(conj(eq_trans D Dom)(conj(eq_trans B Byte)(conj _ _)))).
+unfold Yj;rewrite(Cells _(YXE child Fr));exact Child.
+intros a I;exact(eq_trans(L a I)(K a I)).
- exact(conj H(conj eq_refl(conj eq_refl(conj Link(fun a _=>eq_refl))))). }
destruct End as(P&D&B&L&Keep).
assert(Keys:forall k,List.In k Yrn ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;exact(YbG k _(Ybx k 5)Y0t
(proj1(forallb_forall _ _)after_read_keys k I)s t _(proj1 M)Run). }
assert(F:table_heap_frame s t hp hp).
{ constructor;try assumption;[exact(conj(N.le_refl _)Max)|apply Keys;cbn;tauto|apply Keys;cbn;tauto]. }
split.
{ intros v q Q0.
destruct Cold as(world&item&_&Place&Before&_).
pose proof(Fits _ _ Prefix)as(_&_&Size);change(w2n(n2w 88:word 64))with 88 in Size.
destruct(live_placed_at_open s t bs hp hp world item F ltac:(lia)
(Keys(strlit "ws")ltac:(cbn;tauto))Before Place)as(Z&_).
destruct(live_cache_unique t v q world item Q0 Z)as(-> & ->);exact Before. }
split.
2:{ split;[exact(QclS.fee_rows_growth s t bs tx log msg fence first owns hp hp Group Fence F LX(Keys _(or_introl eq_refl))Fees)|].
split;[exact(Yty s t bs tx msg fence first owns hp hp Group F Links)|].
split.
- exists w,kb,X;exact(YiUB s t hp hp bs pl rows n bo arr tx log buf msg fence first w kb X
H P A(conj(N.le_refl _)Max)D B Keys BL LX(fun a _=>Keep a)Bundle).
- split.
+intros i Fit;pose proof(Fits _ _ Owned);unfold Yj;apply Keep;rewrite Yq by(pose proof(w2n_lt packet);lia);lia.
+intros a(_&Hi&_);apply Keep;destruct Group as(_&_&_&_&_&_&_&_&BT&FM&_);pose proof(Fits _ _ Owned);lia. }
split.
- split.
+refine(YgG s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp M(conj Group Cat)Owned Room F _ _).
all:exact(YbG _ _(Ybx _ 5)Y0t
ltac:(vm_compute;reflexivity)s t _(proj1 M)Run).
+exact(packet_cache_open start s t hp hp bs pl rows n bo arr tx log buf msg fence first packet F
(Keys(strlit "ws")ltac:(cbn;tauto))Cold Cache).
- refine(conj(YOb s t bs tx msg fence first owns hp hp Group Prefix F Rows)(conj L _)).
pose proof(Fits _ _ Owned).
destruct Src as(a&Sa&Qa);destruct Dst as(b&Db&Qb).
split;[exists a;split;[|exact Qa]|exists b;split;[|exact Qb]];unfold Yj;rewrite Keep;
[exact Sa|rewrite Yq by(pose proof(w2n_lt packet);lia);lia|exact Db|rewrite Yq by(pose proof(w2n_lt packet);lia);lia].
Qed.
End Creation.

End ClearArea.
End QcxQ.

Module QcxR.
Import QclB Qwy QkC QjZ Qcm Qcy QQg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qgd QY QT QbZ Qa3 Qks QU Qts Qau Qbh QaF Qaj QaN QQ QcI QaL Qdn Qdk Qe3 Qab Qai Qbn Qjs QBD Qg7 QFF QQJ Qeh QJ QaV Qac Qag QclE QSa QCo QI7 QcJ QiI QIp Qh4 Qcf Qfc Qaa QMV QN QG QdQ Qad Qbp Qbi Qct QcVZ QvT QcGi QWr QXh Qd0 Qan QaA QbG Qar QaH QcGA QaR Qaq Qj1 QclI QclJ Qb8 QbJh QclH QZ QcGk Qjt QcGM QaF3 Qda QYg Q9B QclG QdC QcxP QcPi Qcvb QcvW QIR QaC Qap QdA Qf8 Qaz.
Import alignment.
Import HostMemory.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation pre:=(Yh guestFn_get_pre_state_account).
Import QcM.
Theorem creation_pre_live input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop) (depth x fin:S)value key frame cap:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let live:=live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in
mapped start ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n(YE bs)+59<=w2n tx ->
wrapper_packet_origin start lower pre x msg packet ->
reached QG.entry_call start YaY depth ->
reached YaY depth pre x ->Yd7 cap(globals depth) ->
cap<=w2n(frame+n2w 112)%w ->YH frame ->
evaluate(pre,x)=(Some(panSem.Return value),fin) ->lower<=clock fin ->
w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
Ya x(strlit "addr")key ->Yb5 20 owns key ->aligned 3 key ->w2n msg+176<=w2n key ->
Yaw x ->YpD x bs pl rows n bo arr tx log buf msg fence first ->
live x ->transfer_fields x msg tx fence frame owns ->
(forall w q,YaC fin w q ->YaC x w q) /\
(live fin/\transfer_fields fin msg tx fence frame owns) /\
Yaw fin/\YpD fin bs pl rows n bo arr tx log buf msg fence first/\
(forall i,i+8<=176 ->Yj fin msg i=Yj x msg i) /\
forall a,Y6P tx log owns a ->memory fin a=memory x a.
Proof.
intros D start live M U P Nib Sponge Bl Arr Floor BL LX KeyEnd O RootDepth At Order Cap Rec Read Cut Room Span Sub
Name Query Al Low W Bag(R&Cold&Cache) (Q&Link&Src&Dst).
pose proof(Yn _ _ _ _ _ _ RootDepth At)as ToRead.
pose proof(proj1 R)as(h&os&fs&ws0&Ptr&A&Max&BT&TF&FM&MF&_).
set(watch:=fun a=>Qaq.YB msg 176 a \/Y6P tx log owns a).
assert(Range:forall a,watch a ->w2n pl<=w2n a/\w2n a+8<=w2n packet).
{ intros a[[Lo Hi]|(Lo&Hi&_)];lia. }
assert(Inside:forall a,YB msg 176 a ->YB fence(w2n first-w2n fence)a).
{ intros a[Lo Hi];unfold YB;lia. }
assert(Slab:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
assert(Save:forall a,watch a ->exists b len,owns b len/\YB b len a).
{ intros a[A0|(_&_&SeenWord)];[exists fence,(w2n first-w2n fence);exact(conj Slab(Inside a A0))|exact SeenWord]. }
pose proof(registered_account_read_updates _(or_intror eq_refl)input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch x fin value key
D U P Nib Sponge Bl Arr Floor O ToRead Read ltac:(lia)Room Range Sub
Save Name Query)as Updates.
destruct(YiV2 _(or_intror(or_intror eq_refl))input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns x fin value watch
D U P Nib Sponge Bl Floor Arr(wrapper_under_output input ctxt s0 k lower _ _ _ _ D O)ToRead Read ltac:(lia)Room Sub(fun a A=>proj2(Range a A))Updates
(Y98 _(or_intror(or_intror eq_refl))x lower bs tx msg fence first owns key(path_mapped _ _ _ _ M ToRead)
ltac:(apply Sub;left;left;left;left;auto)ltac:(apply Sub;left;left;right;auto)Name Query)R W)as(Wf&Rf&Kf).

destruct(creation_pre_cache input ctxt s0 k lower x fin value bs pl rows n bo arr tx log buf msg fence first key packet stop owns
D O U P Read Cut BL LX ltac:(lia)KeyEnd W
(Y5H x bs tx msg fence first owns key(proj1 R)Al Low Query)Name
(proj1 Rf) (Sub _ _(or_intror(conj eq_refl eq_refl)))Span Bag Cache)as(Cf&Pf&BagF&Back).
split;[exact Back|].
assert(MsgKeep:forall i,i+8<=176 ->Yj fin msg i=Yj x msg i).
{ intros i Fit;unfold Yj;apply Kf;left;unfold YB.
rewrite Yq by(pose proof(w2n_lt packet);lia);lia. }
split;[|exact(conj Wf(conj BagF(conj MsgKeep(fun a W0=>Kf a(or_intror W0)))))].
split;[exact(conj Rf(conj Cf Pf))|].
split.
{ exact(proj1(regular_account_read _ input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch x fin value
(or_intror(or_intror eq_refl))ProofBatch0118.QcGA.pre_getter_checked D U P Nib Sponge Bl O ToRead Read ltac:(lia)Room
(fun a A=>proj2(Range a A))Sub(ex_intro _ key(conj Name Query))Updates R Q)). }

split.
- assert(Hi:scratchStart<=w2n(frame+n2w 112)%w).
{ destruct Rec as(F&Top&_);change(w2n frame+280<=2965299200)in Top.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold Yj;rewrite(creation_pre_read_high input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns depth x fin value key(frame+n2w 112)%w cap
D U P Nib Sponge Bl Arr Floor O RootDepth At Order Cap Hi Read Cut Room Sub Name Query R);exact Link.
- destruct Src as(a&Sa&Qa);destruct Dst as(b&Db&Qb);split.
+exists a;split;[rewrite MsgKeep by lia;exact Sa|exact Qa].
+exists b;split;[rewrite MsgKeep by lia;exact Db|exact Qb].
Qed.

End ClearArea.
End QcxR.

Module QcxS.
Import QclB Qwy QkC QjZ Qcm Qcy QQg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qgd QY QT QbZ Qa3 Qks QU Qts Qau Qbh QaF Qaj QaN QQ QcI QaL Qdn Qdk Qe3 Qab Qai Qbn Qjs QBD Qg7 QFF QQJ Qeh QJ QaV Qac Qag QclE QSa QCo QI7 QcJ QiI QIp Qh4 Qcf Qfc Qaa QMV QN QG QdQ Qad Qbp Qbi Qct QcVZ QvT QcGi QWr QXh Qd0 Qan QaA QbG Qar QaH QcGA QaR Qaq Qj1 QclI QclJ Qb8 QbJh QclH QZ QcGk Qjt QcGM QaF3 Qda QYg Q9B QclG QdC QcxP QcPi Qcvb QcvW QIR QaC Qap QdA Qf8 Qaz.
Import alignment.
Import HostMemory.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation pre:=(Yh guestFn_get_pre_state_account).
Import Qcvm QcxQ QcxR Qni QcGh QP8 Qah QaL Q3X QclO.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Local Example pre_keeps_active:call_global_check(strlit "ev")(enabled(YFd(strlit "ev")))(Yh guestFn_get_pre_state_account)=true.
Proof. vm_compute;reflexivity. Qed.

 
Section Split.
Variable P:T->Prop.
Variable child:word 64.
Hypothesis Frame:forall u v:T,mapped u ->Yl v=Yl u ->P u ->P v.
Hypothesis Suffix:forall raised u v rv,mapped u ->P u ->YF u child ->
evaluate(Y0t,u)=(Ydt raised rv,v) ->P v.

Theorem creation_dispatch_entry raised(s t:T)msg key ret:
mapped s ->YF s child ->Yan s child 112 msg ->
Yj s msg 24=Word(n2w 0) ->Yj s msg 32=Word key ->
evaluate(YaI,s)=(Ydt raised ret,t) ->P s ->
(forall en fin v,reached YaI s(Yh guestFn_get_pre_state_account)en ->
Yl en=Yl s ->Ya en(strlit "addr")key ->evaluate(Yh guestFn_get_pre_state_account,en)=(Some(panSem.Return v),fin) ->P en ->P fin) ->P t.
Proof.
intros M Ev Link Zero Key Run Ps Read.
destruct(Yhqx raised _ _ s t child msg ret(reached_root _ _)Ev Link Zero Run)
as(arm&end1&To&Name&Fa&Fend&Body).
pose proof(path_mapped _ _ _ _ M To)as Ma.
assert(Ka:Yj arm msg 32=Word key)by(exact(eq_trans(f_equal(fun x=>Yj x msg 32)Fa)Key)).
destruct(Yhqy raised _ _ arm end1 msg key ret To(proj1 Ma)Name Ka Body)
as(en&fin&v&post&last&At&Addr&EnFrame&Ex&Post&Pf&Tail&Last).
pose proof(path_mapped _ _ _ _ M At)as Me;pose proof(YQ _ _ _ _ Ex Me)as Mf.
pose proof(path_mapped _ _ _ _ M Post)as Mp;pose proof(YQ _ _ _ _ Tail Mp)as Ml.
assert(Active:YF post child).
{ unfold YF in*.
etransitivity;[exact(f_equal(fun x=>FLOOKUP(globals x)(strlit "ev"))Pf)|].
etransitivity;[exact(YbG _ _(@YmP HostMemory.HostMemory _)_ pre_keeps_active en fin _(proj1 Me)Ex)|].
exact(eq_trans(f_equal(fun x=>FLOOKUP(globals x)(strlit "ev"))(eq_trans EnFrame Fa))Ev). }
assert(Ppost:P post)by(exact(Frame fin post Mf Pf(Read en fin v At(eq_trans EnFrame Fa)Addr Ex(Frame s en M(eq_trans EnFrame Fa)Ps)))).
exact(Frame last t Ml(eq_trans Fend Last)(Suffix raised post last ret Mp Ppost Active Tail)).
Qed.
End Split.
Import Qcl0 QclV.

Import QcM.
Theorem creation_depth_live input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop) (depth finish:S)raised v frame cap:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let live:=live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in
mapped start ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n(YE bs)+59<=w2n tx ->
wrapper_packet_origin start lower YaY depth msg packet ->
reached QG.entry_call start YaY depth ->Yd7 cap(globals depth) ->
cap<=w2n(frame+n2w 112)%w ->YH frame ->
evaluate(YaY,depth)=(Ydt raised v,finish) ->lower<=clock finish ->
w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
YF depth frame ->Yj depth msg 8=Word fence ->Yj depth fence 152=Word(n2w 0) ->
Yj depth msg 24=Word(n2w 0) ->Yy2 depth msg ->
w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n log ->Yvd tx log fence depth ->
Yaw depth ->YpD depth bs pl rows n bo arr tx log buf msg fence first ->
live depth ->transfer_fields depth msg tx fence frame owns ->
(forall w q,YaC finish w q ->YaC depth w q) /\
(live finish/\transfer_fields finish msg tx fence frame owns) /\
Yvd tx log fence finish/\Yaw finish/\YpD finish bs pl rows n bo arr tx log buf msg fence first/\
(forall i,i+8<=176 ->Yj finish msg i=Yj depth msg i) /\
forall a,Y6P tx log owns a ->memory finish a=memory depth a.
Proof.
intros D start live M U P Nib Sponge Bl Arr Floor BL LX KeyEnd Origin Root Order Cap Rec Body Time Room Span Sub
Active Env Empty Zero Place BK KL Fees Links Bag Live Fields.
pose proof Fields as(_&Link&_&key&Addr&Query).
destruct(Place key Addr)as(Al&Low).
pose proof(path_mapped _ _ _ _ M Root)as Md.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Sub;right;auto).
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;left;left;right;right;right;right;right;auto).
set(G:=fun s=>(forall w q,YaC s w q ->YaC depth w q) /\
(live s/\transfer_fields s msg tx fence frame owns) /\
Yvd tx log fence s/\Yaw s/\YpD s bs pl rows n bo arr tx log buf msg fence first/\
(forall i,i+8<=176 ->Yj s msg i=Yj depth msg i) /\
forall a,Y6P tx log owns a ->memory s a=memory depth a).
assert(Exit:forall a b,Yl b=Yl a ->G a ->G b).
{ intros a b E(Back& (L&F) &Fee&C& (w&kb&X&Bundle) &Keep&Band);split.
{ intros vv q Z;apply Back;exact(YqH b a vv q Z
(f_equal Yy(eq_sym E))(f_equal memaddrs(eq_sym E))(f_equal be(eq_sym E))). }
split.
2:{ split;[exact(YLD _ _ _ a b E Fee)|].
split;[exact(Yce a b E C)|split].
- exists w,kb,X;exact(YiTK a b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LX E Bundle).
- split;intros i Fit;unfold Yj;rewrite(f_equal(@memory _ _)E:memory b=memory a);[exact(Keep i Fit)|exact(Band i Fit)]. }
split.
- exact(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns a b E L).
- exact(Yiri a b bs tx msg fence first frame owns owns(proj1(proj1 L))Prefix
(f_equal(@Yy HostMemory.HostMemory)E) (f_equal(@memaddrs 64 HostMemory.HostMemory)E)
(f_equal(@be 64 HostMemory.HostMemory)E)F). }
destruct(YPf raised depth finish frame msg fence v(proj1 Md)Active
(Ycf depth frame 112 Md Rec ltac:(lia)eq_refl)Link Env Empty Body)
as(dispatch&ended&rv&ToBody&Frame&Eval&End).
pose proof(path_mapped _ _ _ _ Md ToBody)as Ms.
apply(Exit ended finish End).
refine(creation_dispatch_entry G frame(fun u t _=>Exit u t)_ raised dispatch ended msg key rv Ms _ _ _ _ Eval
(Exit depth dispatch Frame(conj(fun _ _ Z=>Z)(conj(conj Live Fields)(conj Fees(conj Links(conj Bag(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl))))))))_).
- intros flag fa fb result MapA(Back& (L&F) &Fee&C&B&Words&Band)Act RunA.
destruct(creation_read_suffix start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
flag fa fb frame result Rec MapA Act RunA Owned Room Prefix L F BL LX ltac:(apply Sub;left;right;auto)Fee C B)as(Rev&Next&Ft&Ct&Bt&Kept&ReadBand).
split;[exact(fun w q Z=>Back w q(Rev w q Z))|].
exact(conj Next(conj Ft(conj Ct(conj Bt(conj(fun i Hi=>eq_trans(Kept i Hi) (Words i Hi))(fun i Hi=>eq_trans(ReadBand i Hi) (Band i Hi))))))).
- exact(eq_trans(f_equal(fun x=>FLOOKUP(globals x)(strlit "ev"))Frame)Active).
- exact(conj(Ycf dispatch frame 112 Ms Rec ltac:(lia)eq_refl)
(eq_trans(f_equal(fun x=>Yj x frame 112)Frame)Link)).
- exact(eq_trans(f_equal(fun x=>Yj x msg 24)Frame)Zero).
- exact(eq_trans(f_equal(fun x=>Yj x msg 32)Frame)Addr).
- intros x fin value Earlier Same Name Read(Back& (L&F) &Fee&C&B&Words&Band).
pose proof(Yn _ _ _ _ _ _ ToBody Earlier)as At.
pose proof(YaO _ _ _ _ At)as Cut;rewrite Body,Read in Cut;cbn[snd]in Cut.
assert(Source:wrapper_packet_origin start lower pre x msg packet).
{ destruct Origin as(o&l&ret&V&E&Ex&C0&N&Hp&Earlier0);exists o,l,ret.
exact(conj V(conj E(conj Ex(conj C0(conj N(conj Hp(Yn _ _ _ _ _ _ Earlier0 At))))))). }
pose proof(creation_read_fee pre(or_intror(or_intror eq_refl))input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns x fin value key
D U P Nib Sponge Bl Arr Floor(Qwy.wrapper_under_output input ctxt s0 k lower pre x msg packet D Source)
(Yn _ _ _ _ _ _ Root At)Room Sub BK KL LX Name Query(proj1 L)Read ltac:(lia)Fee)as Ft.
destruct(creation_pre_live input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns depth x fin value key frame cap
D M U P Nib Sponge Bl Arr Floor BL LX KeyEnd Source Root At Order Cap Rec Read ltac:(lia)Room Span Sub Name Query Al Low
C B L F)as(Rev&Next&Ct&Bt&Kept&ReadBand).
split;[exact(fun w q Z=>Back w q(Rev w q Z))|].
exact(conj Next(conj Ft(conj Ct(conj Bt(conj(fun i Hi=>eq_trans(Kept i Hi) (Words i Hi))(fun i Hi=>eq_trans(ReadBand i Hi) (Band i Hi))))))).
Qed.

End ClearArea.
End QcxS.

Module QcxT.
Import Base.
Import words.
Import finite_map.
Import panSem panProps.
Import ListNotations.

Import string.
Import mlstring.
Import Parameters.
Import pan_commonProps.
Import QaA QY QdC Qts Qawv QcN QLH QrP QaC Qw2 Qth QED QaH Qbb Qb4C QaI QaxV Qas QaQ Qbt QaW QsI.
Import Ast HostMemory.
Import SourceSemantics.
Import QcVA Qie QIR QdK Qer Qew QeC Qai Qbz QJ QaL QG Qaa Qcm QdA QaR QQg QmF QHL Qgd Qaq.

Open Scope N_scope.
Import Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import QclX QcxC Qchn QclY QdD QQ Qaf Qcf Qcvb QcvW QcxB QfT QnJ QMP Qn7 QaF Qb8 Qba Qaz QHL Qct QgZ Qae QcVi QxV.

Theorem creation_reservation input ctxt s0 k cut(entry after head finish:S)rv bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns child:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start driver head ->
YD QG.entry_call start cut ->YC QG.entry_call start cut ->
Yb1 start cut ->evaluate(driver,head)=(Some(panSem.Return rv),finish) ->cut<=clock finish ->
w2n msg+176<=w2n packet ->
sourceBase<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Ybt head log ->
Ybz entry msg ->
(forall a,YB msg 176 a ->memory after a=memory entry a) ->
Yy2 after msg ->transfer_fields after msg tx fence child owns ->
live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start head ->
ordinary_range_roots start(cut+1) ->ordinary_range_debits start(cut+1) ->
Yeg tx log head ->Yo3 head tx fence ->
(forall i,List.In i[24;32;152;160] ->Yj head msg i=Yj after msg i) ->
YyI head dir(w2n tx) ->YJT head dir ->
YF head child ->Yj head child 112=Word msg ->Ybg head child msg ->
Yj head child 16=Word(n2w 0) ->
ordinary_reservation_inputs cut bo arr pl rows n bs msg tx log buf dir fence first start head.
Proof.
intros D start At U P Seeds Run Paid End Base BL LX Names Warm Keep Placement Fields
((Tables&_) &Cold&_)Roots Debits(Links&Journal)Storage Words Limit Cache Active Handle Child Height.
destruct(Seeds cut(N.le_refl _))as(Setters&Auth&Transfers&_).
destruct(Ycu _ _ _ U P)as(Up&Sp).
pose proof(Yiup head finish rv(YP QG.entry_call start(evaluate_decls_functions _ guestAst s0 D)_ _ At)Run)as Ticks.
destruct(Yiuo entry after head bs tx msg fence first owns
ltac:(pose proof(w2n_lt packet);lia)Warm Keep Words Placement(proj2(proj2(proj2 Fields)))Tables)
as(Order&Place&key&Name&Query&Owned).
assert(Low:w2n bs<=w2n Yz).
{ destruct Tables as(hp&_&_&_&_&_&Bound&Before&After&Fm&Mf&Top&_);lia. }
pose proof(YirN head bs pl rows n bo arr tx log buf msg fence first Base
(YlF bs Low)LX Names Storage Journal Cold)as Bag.
refine(conj Limit(conj Order(conj(Yce head(Yc4 head)eq_refl Links)
(conj Cache(conj _(conj _(conj _(conj Roots Debits)))))))).
- intros ev E;unfold YF in E,Active;rewrite Active in E;injection E as<-.
split;[exact Handle|split;[exact Child|unfold Ybi;rewrite Height;reflexivity]].
- right;split;[exact Place|exists key,owns;exact(conj Name(conj Owned Query))].
- destruct Bag as(world&kb&X&Bundle).
refine(YiVl input ctxt s0 k head cut bs pl rows n bo arr tx log buf msg fence first
D At Up Sp(Qik.YiT _ _ Setters)Auth(Y4f start cut(cut+1)ltac:(lia)Transfers)ltac:(lia)_).
intros Root Fields2;exact(YiUF head bs pl rows n bo arr tx log buf msg fence first world kb X BL LX Root Fields2 Bundle).
Qed.

End ClearArea.
End QcxT.

Module QcxU.
Import QclB.
Import Base.
Import words.
Import finite_map.
Import panSem panProps.
Import ListNotations.

Import string.
Import mlstring.
Import Parameters.
Import pan_commonProps.
Import QaA QY QdC Qts Qawv QcN QLH QrP QaC Qw2 Qth QED QaH Qbb Qb4C QaI QaxV Qas QaQ Qbt QaW QsI.
Import Ast HostMemory.
Import SourceSemantics.
Import QcVA Qie QIR QdK Qer Qew QeC Qai Qbz QJ QaL QG Qaa Qcm QdA QaR QQg QmF QHL Qgd Qaq.
Open Scope N_scope.
Import Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import QclX QcxC Qchn QclY QdD QQ Qaf Qcf Qcvb QcvW QcxB QfT QnJ QMP Qn7 QaF Qb8 Qba Qaz QHL Qct QgZ Qae.


Import QcxT Qfc Qb5q Qb5u QIp QI7 Qjs Qdk Qcvm.
Import lemmas.
Local Opaque evaluate guestAst.
Import Qcl0 QcM.
Definition creation_prepared(after:S)msg tx log fence frame wide(post:S):=
Yvd tx log fence post/\transfer_fields post msg tx fence frame wide/\
(forall i,i+8<=176 ->Yj post msg i=Yj after msg i) /\
(forall w q,YaC post w q ->YaC after w q) /\
forall a,Y6P tx log wide a ->memory post a=memory after a.
Section Sites.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws:word 64).
 
Definition replay_sites_for(ready:S->Prop)msg tx log buf dir floor fence first packet stop owns(after last:S) (frame:word 64):=
let live:=QcvW.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in
(forall post,reached Yax after prepared post ->
evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->
YF post frame ->live post ->ready post ->
forall head finish out,reached prepared post driver head ->
evaluate(driver,head)=(Some(panSem.Return out),finish) ->
lower<=clock finish ->live head ->~YzJ head ->~YAj head ->
ordinary_reservation_inputs lower bo arr pl rows n bs msg tx log buf dir fence first start head).

Definition child_replay_sites:=replay_sites_for(fun _=>True).
End Sites.
Section Replay.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (wide:word 64->N->Prop) (after last:S) (frame:word 64).
Local Abbreviation live:=(QcvW.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide start).
Definition creation_launch_facts:=
forall post,reached Yax after prepared post ->
evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->
YF post frame ->live post ->creation_prepared after msg tx log fence frame wide post ->
forall head finish out,reached prepared post driver head ->
evaluate(driver,head)=(Some(panSem.Return out),finish) ->
lower<=clock finish ->live head ->
Yeg tx log head/\Yo3 head tx fence/\
(forall i,List.In i[24;32;152;160] ->Yj head msg i=Yj after msg i) /\
(~YzJ head ->~YAj head ->
YyI head dir(w2n tx) /\YJT head dir/\
YF head frame/\Yj head frame 112=Word msg/\Ybg head frame msg/\
Yj head frame 16=Word(n2w 0)).

Theorem creation_replay_from_heads input ctxt s0 k(entry:S):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
reached QG.entry_call start Yax after ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Yb1 start lower ->ordinary_range_roots start(lower+1) ->ordinary_range_debits start(lower+1) ->
w2n msg+176<=w2n packet ->sourceBase<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
(forall p s,reached Yax after p s ->Ybt s log) ->
Ybz entry msg ->
(forall a,YB msg 176 a ->memory after a=memory entry a) ->
Yy2 after msg ->transfer_fields after msg tx fence frame wide ->
creation_launch_facts ->
replay_sites_for start lower bo arr pl rows n bs ws(creation_prepared after msg tx log fence frame wide)msg tx log buf dir floor fence first packet stop wide after last frame/\
(forall post,reached Yax after prepared post ->
evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->
YF post frame ->live post ->creation_prepared after msg tx log fence frame wide post ->
forall head finish out,reached prepared post driver head ->
evaluate(driver,head)=(Some(panSem.Return out),finish) ->
lower<=clock finish ->live head ->
YzJ head \/YAj head ->
Yeg tx log head/\Yo3 head tx fence/\Yj head msg 32=Yj after msg 32).
Proof.
intros D Init Root U P Seeds Roots Debits Room Base BL LX Names Order Keep Place Fields Facts.
split;intros post ToPost Body Active Lp Ready head finish out Visit Run Cut Live.
all:destruct(Facts post ToPost Body Active Lp Ready head finish out Visit Run Cut Live)as(Fee&Untouched&Words&More).
2:{ intro Short;exact(conj Fee(conj Untouched(Words 32 ltac:(cbn;auto)))). }
intros NS NM;destruct(More NS NM)as(Limit&Cache&Ev&Handle&Link&Height).
pose proof(Yn _ _ _ _ _ _ ToPost Visit)as ToHead.
pose proof(creation_reservation input ctxt s0 k lower entry after head finish out bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide frame D)as Step.
rewrite<-Init in Step.
exact(Step(Yn _ _ _ _ _ _ Root ToHead)U P Seeds Run Cut Room Base BL LX(Names _ _ ToHead)
Order Keep Place Fields Live Roots Debits Fee Untouched Words Limit Cache Ev Handle Link Height).
Qed.
End Replay.

End ClearArea.
End QcxU.

Module QcxV.
Import QclB QclD QLw QtT QzG QK0 Qcvf QEp QDn Qcvh Qgj QdA Qcvi QxU Qcvj QaA Qar Qaz Qcvd Qcvk Qyh Qe3 QiW Qau Qcf QZ QcR Qcvg Qrq Qqv QyC Qce Qam Qah Qao Qcvc QnK QeH QfH QnP QJ Qbw QbZ Qjs QvT Qf8 QP8 QqP Qcvb QcvW Qcva QdC.

Import Qb7 QdD QSO QbR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qgd QY QT QbZ Qa3 Qks QU Qts Qau QbG Qbh QiC QaF Qaj QfH QQ QaL Qdk Qe3 Qv7 Qab Qai Qbn Qjs QBD Qg7 QFF QQJ Qeh QJ QaV Qac Qag QSa QzT QvV QI7 QcJ QiI QIp QnK QeH Qh4 Qcf Qfc Qaa QaR QMV QN QG QdQ Qad Qbp Qbi Qct.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import QcvY QcvT Q3X Qn7.
Import HostMemory.
Import Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QUd QVO QaU QdG Qcvl Qaq Qap Qcvm QcxS Qvu QIR QQg QaF3 Qda QcQF Qan Qd0 QcxU Qcl0 Qcwh.
Section Tail.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Done s:= (process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation live_child_cache:= (QcvW.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).

Import QcM.
Theorem creation_child_return(Post:S->Prop)input ctxt s0 k(after last:S)frame:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Yb1 start lower ->YbM bs tx log bo arr floor ->
wrapper_packet_origin start lower Yax after msg packet ->
(forall z,reached Yax after(Yh guestFn_modify_state_commit)z ->Ybt z log) ->
reached QG.entry_call start Yax after ->opened_child_layout after frame ->Yj after frame 112=Word msg ->
mapped after ->Ya after(strlit "msg")msg ->YF after frame ->
evaluate(Yax,after)=(Some(panSem.Return(ValWord frame)),last) ->
lower<=clock last ->owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->
live_child_cache after ->transfer_fields after msg tx fence frame owns ->
w2n packet+96<=w2n stop ->Ybc start pl ->w2n YG<=w2n pl ->
w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->w2n(YE bs)+59<=w2n tx ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
Yj after msg 8=Word fence ->Yj after fence 152=Word(n2w 0) ->
Yj after msg 24=Word(n2w 0) ->Yy2 after msg ->
Yaw after ->YpD after bs pl rows n bo arr tx log buf msg fence first ->
w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n log ->Yvd tx log fence after ->
(forall post,reached Yax after prepared post ->
evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->
YF post frame ->live_child_cache post ->creation_prepared after msg tx log fence frame owns post ->
forall head finish out,reached prepared post driver head ->
evaluate(driver,head)=(Some(panSem.Return out),finish) ->
lower<=clock finish ->live_child_cache head ->Post finish) ->
(forall x y,Yl y=Yl x ->Post x ->Post y) ->
(forall x h t hp,live_child_cache x ->transfer_fields x msg tx fence frame owns ->
Yaw x ->YpD x bs pl rows n bo arr tx log buf msg fence first ->
mapped h ->Yl h=Yl x ->table_heap_frame h t hp hp ->
(forall k,List.In k YiuG ->FLOOKUP(globals t)k=FLOOKUP(globals h)k) ->
Done t ->Post t) ->
Post last.
Proof.
intros D Init U P Seeds Geo Origin JournalAt Root Layout0 Link Ma Named Active Run Cut Owned Room Initial Fields
Span Nib Sponge Bl Arr Floor KeyEnd Cover EnvA EmptyA ZeroA Placement Links Bag BK KL FeeA PreparedSites PostFrame Matched.
pose proof(proj1 Layout0)as Rec.
assert(Prepared:forall post,reached Yax after prepared post ->
evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->
YF post frame ->live_child_cache post ->creation_prepared after msg tx log fence frame owns post ->Post last).
{ intros post To Ev Ac Live Ready.
assert(O:wrapper_packet_origin start lower prepared post msg packet).
{ destruct Origin as(o&ls&ret0&V&E&Ex0&C&N&Hp&Earlier).
exists o,ls,ret0;exact(conj V(conj E(conj Ex0(conj C(conj N(conj Hp(Yn _ _ _ _ _ _ Earlier To))))))). }
exact(prepared_post_return start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Post input ctxt s0 k post last frame D Init U P Seeds Geo O(fun z R=>JournalAt z(Yn _ _ _ _ _ _ To R)) (Yn _ _ _ _ _ _ Root To)
Cut Ac Owned Room Ev Live(proj1(proj2 Ready))PostFrame(PreparedSites post To Ev Ac Live Ready)). }
pose proof Geo as(BL&LB&BA&AX&AF).
assert(Fence:owns fence(w2n first-w2n fence))by(apply Cover;left;right;auto).
assert(KeepFee:forall x y,live_child_cache x ->Yy y=Yy x ->
memaddrs y=memaddrs x ->be y=be x ->Yvd tx log fence x ->Yvd tx log fence y).
{ intros x y L Eq Dm B(F&St);exact(same_journal bs msg tx log fence first owns ltac:(lia)x y
(proj1(proj1 L))Fence Eq Dm B F St). }
destruct(Yfp5 after last(ValWord frame)msg(proj1 Ma)Named Run)as[Skip|(raised&depth&finish&v&Prep&To&Eq&Body&Result)].
- destruct Skip as(post&At&Same&Normal).
apply(Prepared post At Normal).
+unfold YF;rewrite(f_equal snd Same:globals post=globals after);exact Active.
+exact(child_cache_same start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after post Owned Room Ma Same(YbD _ _ _ _ At)
(Qbh.reached_byte_order _ _ _ _ At)Initial).
+split;[exact(KeepFee after post Initial Same(YbD _ _ _ _ At)
(Qbh.reached_byte_order _ _ _ _ At)FeeA)|].
split.
2:{ split;[intros i _;unfold Yj;now rewrite(f_equal fst Same:memory post=memory after)|].
split;[|intros a _;now rewrite(f_equal fst Same:memory post=memory after)].
intros w q Z;exact(YqH post after w q Z(eq_sym Same)
(eq_sym(YbD _ _ _ _ At))(eq_sym(Qbh.reached_byte_order _ _ _ _ At))). }
exact(fields_same start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after post frame Initial Same(YbD _ _ _ _ At)
(Qbh.reached_byte_order _ _ _ _ At)Fields).
- pose proof(Yn _ _ _ _ _ _ Prep To)as Depth.
pose proof(path_mapped _ _ _ _ Ma Depth)as Md.
pose proof(YbD _ _ _ _ Depth)as Dom;pose proof(Qbh.reached_byte_order _ _ _ _ Depth)as Byte.
pose proof(YaO _ _ _ _ Depth)as T;rewrite Run,Body in T;cbn[snd]in T.
pose proof(Yn _ _ _ _ _ _ Root Depth)as RootDepth.
assert(M0:mapped start)by(rewrite Init;exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D))).
destruct Layout0 as(_&_&rec&NameRec&Gap).
destruct(YES start depth(proj1 M0)RootDepth)as(_&current&NameCur&Bound).
pose proof(f_equal fst Eq:memory depth=memory after)as Mem0.
pose proof(f_equal snd Eq:globals depth=globals after)as Gl0.
rewrite Gl0,NameRec in NameCur;injection NameCur as<-.
assert(AtDepth:wrapper_packet_origin start lower YaY depth msg packet).
{ destruct Origin as(o&ls&ret0&V&E&Ex0&C&N&Hp&Earlier).
exists o,ls,ret0;exact(conj V(conj E(conj Ex0(conj C(conj N(conj Hp(Yn _ _ _ _ _ _ Earlier Depth))))))). }
assert(BagD:YpD depth bs pl rows n bo arr tx log buf msg fence first).
{ destruct Bag as(w&kb&X&Old);exists w,kb,X.
exact(YDm after depth bs pl rows n bo arr tx log buf msg fence first w kb X BL ltac:(lia)
(conj Gl0(conj Dom(conj Byte(fun a _=>f_equal(fun d=>fst d a)Eq))))Old). }
assert(Gf0:(forall w q,YaC finish w q ->YaC depth w q) /\
(live_child_cache finish/\transfer_fields finish msg tx fence frame owns) /\
Yvd tx log fence finish/\Yaw finish/\YpD finish bs pl rows n bo arr tx log buf msg fence first/\
(forall i,i+8<=176 ->Yj finish msg i=Yj depth msg i) /\
forall a,Y6P tx log owns a ->memory finish a=memory depth a).
{ pose proof(creation_depth_live input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
depth finish raised v frame(w2n rec)D)as Step.
rewrite<-Init in Step.
refine(Step M0 U P Nib Sponge Bl Arr Floor BL ltac:(lia)KeyEnd AtDepth RootDepth Bound _ Rec Body ltac:(lia)Room Span Cover
_ _ _ _ _ BK KL(KeepFee after depth Initial Eq Dom Byte FeeA) (YG3 after depth Eq Dom Byte Links)BagD
(child_cache_same start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after depth Owned Room Ma Eq Dom Byte Initial)
(fields_same start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after depth frame Initial Eq Dom Byte Fields)).
- destruct Rec as(_&High&_);change(w2n frame+280<=2965299200)in High.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- unfold YF;now rewrite Gl0.
- unfold Yj;now rewrite Mem0.
- unfold Yj;now rewrite Mem0.
- unfold Yj;now rewrite Mem0.
- exact(YIn after depth msg ltac:(unfold Yj;now rewrite Mem0)Placement). }
destruct Gf0 as(Back& (Gf&Ff) &FeeF&LinksF&BagF&BankF&BandF).
assert(Live:YF finish frame).
{ unfold YF;rewrite(YbG _ _(@YmP _ _)_(proj1 depth_frame_keys)depth finish _(proj1 Md)Body).
rewrite(f_equal snd Eq:globals depth=globals after);exact Active. }
destruct raised.
+destruct Result as(handler&done&Entry&Same&Handler&End&Msg&SavedBank&Snap).
pose proof(YaO _ _ _ _ Entry)as A;rewrite Run,Handler in A;cbn[snd]in A.
apply(PostFrame done last End).
assert(N:Ya handler(strlit "msg")msg)by(unfold Ya;rewrite Msg;exact Named).
assert(L:YF handler frame)by(unfold YF;rewrite(f_equal(@globals _ _)Same:globals handler=globals finish);exact Live).
pose proof(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns finish handler Same Gf)as Current.
destruct(classic(Yz0 handler))as[Yes|No].
*destruct(Ycu _ _ _ U P)as(Up&Sp).
assert(M:mapped start)by(rewrite Init;exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D))).
pose proof(Yn _ _ _ _ _ _ Root Entry)as AtHandler.
assert(TimeH:lower<=clock handler)by(pose proof(evaluate_clock _ _ _ _ Handler);lia).
assert(Base:base_addr start=n2w sourceBase)by(rewrite Init;exact(Yae _ _ _ D)).
assert(Saved:Yfp4 handler handler msg).
{ destruct SavedBank as(bank&Local&Cell);exists bank;split;[exact Local|].
change(Yj(Yl handler)msg 48=Word bank);rewrite Same.
change(Yj finish msg 48=Word bank);rewrite(BankF 48 ltac:(lia)).
unfold Yj;rewrite Mem0;exact Cell. }
pose proof(proj1(proj1 Current))as(hp&os&fs&ws0&Ptr&Al&Max&_).
destruct(YiuI start handler done lower frame msg _ hp
M Base Up Sp AtHandler TimeH Rec L N Yes Handler Saved Ptr Al Max)as(Framed&Keeps).
exact(Matched finish handler done hp Gf Ff LinksF BagF(path_mapped _ _ _ _ M AtHandler)Same Framed Keeps
(matched_cache_return start handler done lower frame msg _ bs arr tx fence first packet
M Base Up Sp AtHandler TimeH Rec L N Yes Handler(proj2(proj2 Current)))).
*assert(Auth:~(exists te,Yj after msg 8=Word te/\Yj after te 152=Word(n2w 0))).
{ intros(te&Env&Zero);apply No,Snap.
pose proof(f_equal fst Eq:memory depth=memory after)as Mem.
pose proof(f_equal snd Eq:globals depth=globals after)as Gl.

assert(Cells:YdS frame)by(apply YkJ;rewrite<-(proj2 Md);apply(Ycf depth frame _ Md Rec);[lia|reflexivity|lia|reflexivity]).
pose proof(proj1(proj1 Initial))as(h&os&fs&ws0&Ptr&Al&Max&_&_&_&Fit&EndHeap&_).
change(w2n h<=scratchStart)in Max.
rewrite<-Gl;refine(Yd9U depth finish frame msg te _ Md _ Rec Cells _ ltac:(lia)_ _ Body _);
[rewrite Gl;exact Active|unfold Yj;now rewrite Mem|unfold Yj;now rewrite Mem|unfold Yj;now rewrite Mem|reflexivity]. }
exfalso;apply Auth;exists fence;exact(conj EnvA EmptyA).
+destruct Result as(post&At&Same&Normal).
apply(Prepared post At Normal).
*unfold YF;rewrite(f_equal snd Same:globals post=globals finish);exact Live.
*destruct(evaluate_invariants _ _ _ _ Body)as(Df&_&Bf&_).
apply(child_cache_same start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns finish post Owned Room(YQ _ _ _ _ Body Md)Same);[rewrite Df,Dom;exact(YbD _ _ _ _ At)|
rewrite Bf,Byte;exact(Qbh.reached_byte_order _ _ _ _ At)|exact Gf].
*destruct(evaluate_invariants _ _ _ _ Body)as(Df&_&Bf&_).
split.
{ refine(KeepFee finish post Gf Same _ _ FeeF).
- rewrite Df,Dom;exact(YbD _ _ _ _ At).
- rewrite Bf,Byte;exact(Qbh.reached_byte_order _ _ _ _ At). }
split.
2:{ split.
2:{ split;[|intros a W;rewrite(f_equal fst Same:memory post=memory finish),(BandF a W);now rewrite Mem0].
intros w q Z;refine(YqH depth after w q(Back w q _) (eq_sym Eq) (eq_sym Dom) (eq_sym Byte)).
refine(YqH post finish w q Z(eq_sym Same)_ _).
- rewrite Df,Dom;exact(eq_sym(YbD _ _ _ _ At)).
- rewrite Bf,Byte;exact(eq_sym(Qbh.reached_byte_order _ _ _ _ At)). }
intros i Fit;transitivity(Yj finish msg i);[unfold Yj;now rewrite(f_equal fst Same:memory post=memory finish)|].
rewrite(BankF i Fit);unfold Yj;now rewrite Mem0. }
refine(fields_same start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns finish post frame Gf Same _ _ Ff).
-- rewrite Df,Dom;exact(YbD _ _ _ _ At).
-- rewrite Bf,Byte;exact(Qbh.reached_byte_order _ _ _ _ At).
Qed.
End Tail.

End ClearArea.
End QcxV.

Module QcxW.
Import QciA QcUt Qxh QU QN QaJ QaX QJ Qab Qf4.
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
Import Qb5P QbB Qcm Qa4 Qbe Qps Qb4 Qjo QaD Qcg Qaa Qaf Qac Qae Qap Qat QaE Qiv.
Import HostMemory.
Import Qcvm QcvW Qir QcvY Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcvn.

Import Qclc Qcvo QcH Qc4 Qd1 QhB QwA QbpB Q5R Qdh.
Lemma child_guard_unchanged {F}(x a ep b:state 64 F):

evaluate(YfU,Ya5(dec_clock x))=(None,a) ->
evaluate(Qd1.epilogue_call,a)=(None,ep) ->
evaluate(YfL,ep)=(None,b) ->
eval(YcQ(dec_clock x)b(strlit "done"))Yar=eval x Yar.
Proof.
intros Sel Epi Arm.
pose proof(YeG(strlit "go") (YfU,Ya5(dec_clock x))ltac:(vm_compute;reflexivity)_ _ Sel(or_introl eq_refl))as K1.
pose proof(YeG(strlit "go") (Qd1.epilogue_call,a)ltac:(vm_compute;reflexivity)_ _ Epi(or_introl eq_refl))as K2.
pose proof(YeG(strlit "go") (YfL,ep)ltac:(vm_compute;reflexivity)_ _ Arm(or_introl eq_refl))as K3.
set(y:=YcQ(dec_clock x)b(strlit "done")).
assert(G:FLOOKUP(locals y)(strlit "go")=FLOOKUP(locals x)(strlit "go")).
{ unfold y,YcQ;cbn[set_locals locals];rewrite YcLP;destruct(decide(strlit "done"=strlit "go"));[discriminate|].
cbn[snd]in K1,K2,K3;rewrite K3,K2,K1.
exact(Ygt(dec_clock x)(strlit "done")(ValWord(n2w 0))(strlit "go")ltac:(discriminate)). }
assert(Guard:eval y Yar=eval x Yar)by(unfold Yar;cbn[eval];now rewrite G).
exact Guard.
Qed.
Section Driver.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(QcvW.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Done s:=(process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.



 
Definition terminal_sites(s:S)(Result:S->Prop):=
forall pre a b ep,QbB.driver_prefix s pre ->live_history G s pre ->
Yao Yar pre=true ->lower+1<=clock pre ->G pre ->
reached driver s Ybv a ->Ya a(strlit "done")(n2w 1) ->
Yl a=Yl pre ->G a ->evaluate(Ybv,a)=(None,b) ->
lower<=clock b ->evaluate(Qd1.epilogue_call,a)=(None,ep) ->
evaluate(Ypc,ep)=(None,b) ->Result b.

Theorem ordinary_terminal(s t:S)rv(Result:S->Prop):
mapped s ->G s ->ordinary_cache_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s ->
(forall x y,Yl y=Yl x ->Result x ->Result y) ->
terminal_sites s Result ->
evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Result t.
Proof.
intros M Init(Finish&Other)Gf Last Run Time.
pose proof(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns)as Lf.
apply(Yiuq G Result s t rv lower Lf Gf Init);[|exact Run|exact Time].
intros x y j(pre&Prefix&History&On0& ->)At Iter Work Cut Before.
assert(Above:lower+1<=clock pre).
{ pose proof(evaluate_clock _ _ _ _ Iter)as ClockBound;change(clock y<=clock pre-1)in ClockBound.
destruct(YeQ _ On0)as(w&_&_&Pos);lia. }
destruct(YiTN driver s(dec_clock pre)y(YP _ _(proj1 M)_ _ At)At Iter)as[(mid&fin&Site&Sel&Done0&Frame&End& ->)|(pc&out&Site&Body& -> &Pc&NC)].
- assert(Origin:YdD G s mid lower)by(exists pre;exact(conj Prefix(conj On0(conj Above(conj Frame History))))).
split.
+intro Off.
destruct(Yevo mid fin Done0 End)as(ep&_&Epi& [(_&Root)|(_&_&Arm)]).
*eapply(Gf fin);[reflexivity|].
exact(Last pre mid fin ep Prefix History On0 Above(Lf(dec_clock pre)pre eq_refl Before)Site Done0 Frame(Lf _ _ Frame Before)End Cut Epi Root).
*rewrite(child_guard_unchanged pre mid ep fin Sel Epi Arm)in Off.
destruct(YeQ _ On0)as(w&Test&NZ&_);rewrite Off in Test;injection Test as<-;contradiction NZ;reflexivity.
+destruct(Finish _ _ Site Done0 End Cut Origin(Lf _ _ Frame Before))as[(Stop&Z)|Next].
*intro On;destruct(YeQ _ On)as(w&Guard&Pos&_).
pose proof(YcJ(dec_clock pre)fin(strlit "done")(strlit "go")(n2w 0)ltac:(discriminate)Stop)as Go.
cbn[Yar eval]in Guard;rewrite Go in Guard;injection Guard as<-;contradiction Pos;reflexivity.
*intros _;eapply(Lf fin);[reflexivity|exact Next].
- set(a:=Ybm(Ya5(dec_clock pre))pc)in*.
pose proof(Lf(dec_clock pre)a eq_refl Before)as La;destruct(YRK a out Body)as(op&Fetch).
assert(Origin:YdD G s a lower)by(exists pre;exact(conj Prefix(conj On0(conj Above(conj eq_refl History))))).
pose proof(Yirv s pre out t pc rv lower G Run Time Prefix History On0 Iter Body Pc NC)as Edge.
assert(Next:G out).
{ destruct(classic(YeJ a op/\Ycj a))as[(Test&ev&rec&Fr&Low&Gap&St)|No];[|exact(Other a out op Site Fetch No Body Cut Edge Origin La)].
destruct La as(Reg&Cold&Cache).
pose proof(proj1 Reg)as(hp&os&fs&ws0&Ptr&Al&Max&_).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
destruct(YFu a out ev rec hp op Test Fetch Ma Fr Low Gap St Ptr Max Body)as(S&K&W).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
assert(F:table_heap_frame a out hp hp).
{ constructor;[exact Ptr|unfold Yo;rewrite K by(cbn;tauto);exact Ptr|exact Al|exact(conj(N.le_refl _)Max)|
apply K;cbn;tauto|apply K;cbn;tauto|exact Dom|exact Byte|exact W]. }
split.
- refine(YgG a out _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp Ma Reg Owned Room F _ _);apply K;cbn;tauto.
- exact(packet_cache_open start a out hp hp bs pl rows n bo arr tx log buf msg fence first packet F
(Yap _ _(proj1 ws_pointer_after_init) (YA,a) (proj1 Ma)eq_refl _ _ Body)Cold Cache). }
split;[|intros _;eapply(Lf out);[reflexivity|exact Next]].
intro Off.
set(z:=YjJ(dec_clock pre)out pc)in*.
assert(Go:FLOOKUP(locals z)(strlit "go")=FLOOKUP(locals pre)(strlit "go")).
{ unfold z,YjJ.
do 3(rewrite Yh4L by discriminate).
rewrite(YfRw(strlit "go")YA eq_refl _ _ _ Body Logic.I).
unfold a;cbn[Ybm Ya5 set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Guard:eval z Yar=eval pre Yar)by(unfold Yar;cbn[eval];now rewrite Go).

destruct(YeQ _ On0)as(w&Test&NZ&_);rewrite Guard,Test in Off;injection Off as ->;contradiction NZ;reflexivity.
Qed.
End Driver.

End ClearArea.
End QcxW.

Module QcxX.
Import QciA QcUt Qxh QU QN QaJ QaX QJ Qab Qf4.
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
Import Qb5P QbB Qcm Qa4 Qbe Qps Qb4 Qjo QaD Qcg Qaa Qaf Qac Qae Qap Qat QaE Qiv.
Import HostMemory.
Import Qcvm QcvW Qir QcvY Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcvn.

Import Qclc Qcvo QcH Qc4 Qd1 QhB QwA QbpB Q5R Qdh.

Import QcxW Qclf Qckx QcxJ Qcks QcwU QvL QlD Qia Qj1 Qjf Qie Qcw6 QKw Qar QaA QbG QdC Qaz QY Qb3 QbY.
Section Driver.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(QcvW.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Done s:=(process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.




Local Abbreviation Data:=(YEV bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns).
Hypothesis Geo:YbM bs tx log bo arr floor.

Lemma root_return_frame(s t:S):Yl t=Yl s ->Data s ->Data t.
Proof.
intros Frame(Pre&R&key&wide&Cell&T&Query).
split;[exact(Yitq _ _ _ _ _ _ _ _ _ _ _ _ _ Geo s t Frame Pre)|split].
- exact(Yf9 s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame R).
- exists key,wide;split;[unfold Yj;now rewrite(f_equal(@memory _ _)Frame:memory t=memory s)|].
exact(conj(YuN s t bs tx msg fence first wide Frame T)Query).
Qed.

Definition last_target(s:S):=
forall pre a b ep,QbB.driver_prefix s pre ->live_history G s pre ->
Yao Yar pre=true ->lower+1<=clock pre ->G pre ->
reached driver s Ybv a ->Ya a(strlit "done")(n2w 1) ->
Yl a=Yl pre ->evaluate(Ybv,a)=(None,b) ->
lower<=clock b ->evaluate(Qd1.epilogue_call,a)=(None,ep) ->
evaluate(Ypc,ep)=(None,b) ->
exists key,Yj s msg 32=panSem.Word key/\Yj pre msg 32=panSem.Word key.

Lemma terminal_from_heads(s:S):
mapped s ->w2n bs<=w2n(YE bs) ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
ordinary_head_inputs start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s ->
last_target s ->
terminal_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s Data.
Proof.
intros M Low Base(Heads&_)Key pre a b ep Prefix Hist On Tick Pre At Done0 Eq Ga E Cut Epi Root.
destruct(Key pre a b ep Prefix Hist On Tick Pre At Done0 Eq E Cut Epi Root)as(key&HeadWord&Now).
destruct(Heads pre Hist On Tick)as(Active&Storage&Query&sel&Cover&Clear&Incl).
pose proof Active as(((ev&rec&tail&root&stack&X&Nest&Spill&_) &_) &_&_&Journal).
destruct(Journal Prefix Pre pre eq_refl)as(_&_&_&_&_&_&Caller&_).
pose proof(proj1 X)as(EvHead&Cur&_).
assert(Chain:YaK pre ev rec tail)by exact(conj EvHead(conj Cur Spill)).
pose proof(path_mapped _ _ _ _ M At)as Ma.
refine(Yiut bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Geo
ep b(YQ _ _ _ _ Epi Ma)Owned Room Root _).
refine(Yiuv bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Geo
a ep((ev,rec)::tail)Ma Low(Yce pre a Eq Caller)
(Yh2 bs pl rows n bo arr tx log buf msg fence first pre a _ Eq(Storage ev rec tail Chain))
Epi Base Room(YAg pre a dir(w2n tx)Eq(Y4S _ _ _ _ _ Cover)) (proj1 Ga)_).
exists key,owns;split;[unfold Yj;now rewrite(f_equal(@memory _ _)Eq:memory a=memory pre)|].
exact(conj(proj1(proj1 Ga))(Query key HeadWord)).
Qed.

Theorem active_root_data(s t:S)rv:
mapped s ->w2n bs<=w2n(YE bs) ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
G s ->ordinary_cache_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s ->
ordinary_head_inputs start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s ->
last_target s ->
evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Data t.
Proof.
intros M Low Base Live Sites Heads Key Run Cut.
exact(ordinary_terminal start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room
s t rv Data M Live Sites root_return_frame(terminal_from_heads s M Low Base Heads Key)Run Cut).
Qed.
End Driver.

End ClearArea.
End QcxX.

Module QcxY.
Import QgZ Qgd QcfO.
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
Import SourceSemantics Parameters.
Import panLang.
Import Qb2 QY QaF Qcm QdA QcPj Qj1 QkC QkK Qcy QN Qaq Qba.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qckb Qcvm QbG QaA QcgV QkO Qe7 Qvd Qr3 QuN QrT Qfn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA QeC QfY QiF Qdg Qar Qb8 QhB Qd1 QU QdC Qh0 Qan QaJ QaX Qbe QaF QoH Qa4 QQ QaL Qcm Qai Qcu Qer Qew QdK QJ Qag QtQ QuG Qra Qov Qmq Qp7 Qjf Qiv Qso Qlg QqW QuQ Qu8 Qtx Qj1 QkC QkK QcJ Qcf Qcy QaR QN QhQ QG Qba Qaz Qct QtO Qe4 Qsv QfA Qq6 QdD Qie QrS Qlq QuV QrB Qae Qaj QjL Qga Qhl QbB Qab QT QaI Qrz QqX Qvj QuK Qvi QpS QuH QrU QaC Qr9 Qvm QcO Qkt.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import QcxB Qcw6 QcvW QkO Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QuI Quv Qur Qut Qwy Qd0 Qcvo QYs QmF QdV Qas Q3X QfT Qcvn QcwU Qb5u Qb5q QlD Qckf QrH QYt QnJ Qcgn QcxC Qclh QcxX Qckx Qfn.
Section Driver.
Variables(lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Local Abbreviation G start:=(QcvW.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).


Local Abbreviation GW start wide:=(QcvW.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide start).

Local Abbreviation Data:=(YEV bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns).
Theorem reserved_root_data input ctxt s0 k(s t:S)rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start driver s ->Ygm start driver s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Yb1 start lower ->YhA start pl ->w2n(YE bs)+64<=w2n arr+128 ->
Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->
YbM bs tx log bo arr floor ->
(forall x,reached driver s Yca x ->Ybt x log) ->
w2n msg+176<=w2n packet ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
G start s ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
(~YzJ s ->~YAj s ->ordinary_reservation_inputs lower bo arr pl rows n bs msg tx log buf dir fence first start s) ->
(forall wide:word 64->N->Prop,
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->wide b len) ->
ordinary_head_inputs start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide s ->
ordinary_cache_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide s) ->
(YzJ s \/YAj s ->Data s) ->
Data t.
Proof.
intros D start M At Out U P Seeds Digit Bound Nib Sponge Low Bounds Journal Room Protect Live Run Cut Init Sites Before.
pose proof(path_mapped _ _ _ _ M At)as Map.
destruct(classic(YzJ s \/YAj s))as[Early|Later].
{ refine(Yiuw bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
(Protect _ _(or_intror(conj eq_refl eq_refl)))Room Bounds s t rv Map(Before Early)_ Run).
intros A B;exfalso;tauto. }
assert(A:~YzJ s)by tauto.
assert(B:~YAj s)by tauto.
assert(BKey:w2n bs<=w2n(YE bs)).
{ pose proof(proj1(proj1 Live))as(hcap&_&_&_&_&_&Cap&Bl&Tr&Fm&Mf&End&_).
pose proof(YlF bs ltac:(lia));lia. }
destruct(reserved_active_heads lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
input ctxt s0 k s t rv D M At Out U P Seeds Digit Bound Nib Sponge Low Bounds Journal Room Protect Live Run Cut(Init A B))
as(wide&Incl&Base&W&Heads).
assert(Key:last_target start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide s).
{ intros pre a b ep Prefix Hist On Tick Pre AtA Done0 Eq E Cut0 Epi Root.
destruct(proj1 Heads pre Hist On Tick)as((_&_& (_&WordAt) &_) &_).
destruct(Init A B)as(_&_&_&_&_&Dest&_).
destruct Dest as[(key&_&_&Field)|(_&key&w&Field&_)];
exists key;exact(conj Field(eq_trans WordAt Field)). }
destruct(active_root_data start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide
(Base _ _(or_intror(conj eq_refl eq_refl)))Room Bounds s t rv Map BKey Base W(Sites wide Base Heads)Heads
Key Run Cut)as(Undo& (Tables&Reg) &Install).
exact(conj Undo(conj(conj(Yej t bs tx msg fence first owns wide Tables Incl)Reg)Install)).
Qed.
End Driver.

End ClearArea.
End QcxY.

Module QcxZ.
Import QclB.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf.

Import Qax QbE QJb QaT QJU QG Qdw Qb5 Qbk QOG Qdk QaL QVA QcP QbF Qch QgH QY QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters SourceSemantics.
Import QcJ QiI QaR Qbp Qeh Qavs Qavt QaF Qb7 QaN Qdk QjP Qaa Qac Qag QaV QJ Qaf QG QQ QN QT Qaj QU Qad Qae Qai QbI Qap Qg7 QaL QwM Qbh Qbi Qab Qiy Qaq.

Import Q0f Qcf QIp QcxU Qcl0 Qcvb Qn7 QcvT Qb0t QcvY Q3X QcvW QaC QZ.

Import HostMemory.
Open Scope N_scope.
Import Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate Yi guestAst.

Lemma unique_prepared_driver(sys s t:S):
code sys=Yi ->reached prepared sys driver s ->reached prepared sys driver t ->s=t.
Proof.
destruct driver_unique_tables as(Closed&Inv&_).
assert(Body:excludes_site(fun q=>negb(separated driver_mark outside_driver q))(outside_names YCh)prepared=true)
by(vm_compute;reflexivity).
assert(Hit:driver_mark driver=true)by reflexivity.
intros C A B.
set(mark:=driver_mark)in*;set(outside:=outside_driver)in*;set(root:=prepared)in*;set(p:=driver)in*.
assert(Safe:forall q u,reached root sys q u ->separated mark outside q=true).
{ intros q u At;pose proof(YaT(fun q=>negb(separated mark outside q)) (outside_names YCh)Inv root sys q u C Body At)as No.
cbn beta in No;destruct(separated _ _ q);[reflexivity|discriminate]. }
assert(Live:excludes_site mark outside p=false)by(destruct p;cbn[excludes_site];rewrite Hit;reflexivity).
exact(proj2(Ydb4 mark outside Closed root sys p s
(YTi mark outside Closed root sys p s C Safe A Live)Hit C p t
(YTi mark outside Closed root sys p t C Safe B Live)Hit)).
Qed.

Import QcM Qclo.
Section Origin.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (wide:word 64->N->Prop) (after last:S) (frame:word 64).
Local Abbreviation live:=(QcvW.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide start).
Theorem creation_start_origin input ctxt s0 k post head:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start prepared post ->lower<=clock last ->YF post frame ->
wide packet(w2n stop-w2n packet) ->wide fence(w2n first-w2n fence) ->w2n msg+176<=w2n packet ->
w2n log+YJ<=w2n tx ->
evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->
live post ->creation_prepared after msg tx log fence frame wide post ->reached prepared post driver head ->
exists launch en mid rv,reached prepared post Ycg launch/\
lower<=clock launch/\Yl en=Yl launch/\
reached prepared post(Yh guestFn_frame_start)en/\
evaluate(Yh guestFn_frame_start,en)=(Some(panSem.Return rv),mid) /\
lower<=clock mid/\Yl head=Yl mid/\Yfou en frame/\
live en/\creation_prepared after msg tx log fence frame wide en.
Proof.
intros D Init U P Root Cut Active Packet Fence Room Below Run L(Fee&Fields&Words&Back&Band)At.
destruct(Ycu _ _ _ U P)as(Up&Sp).
pose proof(Yfow input ctxt s0 k lower post last frame bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet(w2n stop-w2n packet)D)as Step.
rewrite<-Init in Step.
destruct(Step Up Sp Root Cut Active(proj1 L)Packet Room Run)
as(launch&en&mid&rv&actual&finish&out&Visit&Entry&In&InitRun&Head&Fh&Drive&T&Fend& (h&HF&Cells) &RegEn&Older&Link&Geometry&Quiet).
assert(Code:code start=Yi)by(rewrite Init;exact(evaluate_decls_functions _ guestAst s0 D)).
pose proof(unique_prepared_driver post head actual(YP _ _ Code _ _ Root)At(Yn _ _ _ _ _ _ Visit Head))as ->.
pose proof(Yn _ _ _ _ _ _ Visit Entry)as To.
pose proof(YaO _ _ _ _ To)as Time;rewrite Run,InitRun in Time;cbn[snd]in Time.
exists launch,en,mid,rv;refine(conj Visit(conj _(conj In _))).
{ pose proof(Y5S _ _ _ _ Entry);pose proof(evaluate_clock _ _ _ _ InitRun);lia. }
refine(conj To(conj InitRun(conj(N.le_trans _ _ _ Cut Time)(conj Fh(conj Geometry _))))).
pose proof L as(Reg&Cold&Cache).
destruct(packet_cache_open start post launch h h bs pl rows n bo arr tx log buf msg fence first packet HF
ltac:(now rewrite(proj1 Cells))Cold Cache)as(CL&PL).
split;[exact(conj RegEn(conj(creation_cache_frame launch en _ _ _ _ _ _ _ _ _ _ _ _ In CL)
(process_exit_frame start launch en _ _ _ _ _ _ _ In PL)))|].
split.
- refine(YLD _ _ _ launch en In _).
exact(QclS.fee_rows_growth post launch bs tx log msg fence first wide h h(proj1 Reg)Fence HF Below
ltac:(now rewrite(proj1 Cells))Fee).
- split;[exact(transfer_fields_launch start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide
post launch en h frame L HF In Link Fields)|].
split.
2:{ split.
{ intros w item Live;apply Back.
destruct Cold as(v&q&_&Place&L0&_).
pose proof(proj1 Reg)as(g&_&_&_&Hp&_&_&B&F&M&J&End&_).
pose proof(table_heap_before _ _ _ _ HF)as Hp0.
unfold Yo in Hp,Hp0;rewrite Hp0 in Hp;injection Hp as<-.
exact(Yiv0 post launch bs h h v q HF ltac:(lia)ltac:(now rewrite(proj1 Cells))L0 Place w item
(YqH en launch w item Live(f_equal Yy(eq_sym In))
(f_equal memaddrs(eq_sym In))(f_equal be(eq_sym In)))). }
intros a W;rewrite<-(Band a W);destruct W as(_&_&b&len&O&C);exact(Older b len a O C). }
intros i Fit;rewrite<-(Words i Fit).
pose proof(proj1 Reg)as(hp&_&_&_&_&_&_&_&_&Fm&Mf&_).
unfold Yj;apply(Older _ _ _ Fence);unfold YB.
rewrite Yq by(pose proof(w2n_lt packet);lia);lia.
Qed.
End Origin.

End ClearArea.
End QcxZ.

Module Qcxa.
 
Import QLw QtT QzG QK0 Qcvf QEp QDn Qcvh Qgj QdA.

Import QxU.

Import QaA Qar Qaz.

Import Qcvd Qcvk Qyh Qe3 QiW Qau Qcf QZ QcR Qcvg Qrq Qqv QyC Qce Qam Qah Qao Qcvc QnK QeH QfH QnP QJ Qbw QbZ Qjs QvT Qf8 QP8 QqP Qcvb QcvW Qcva QdC QuR.

Import Qb7 QdD QSO QbR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qgd QY QT QbZ Qa3 Qks QU Qts Qau QbG Qbh QiC QaF Qaj QfH QQ QaL Qdk Qe3 Qv7 Qab Qai Qbn Qjs QBD Qg7 QFF QQJ Qeh QJ QaV Qac Qag QSa QzT QvV QI7 QcJ QiI QIp QnK QeH Qh4 Qcf Qfc Qaa QaR QMV QN QG QdQ Qad Qbp Qbi Qct QuR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import QcvY QcvT Q3X Qn7.
Import HostMemory.
Import Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QUd QVO QaU QdG Qcvl Qaq Qap.

Import alignment.
Import QgH Qcvm QM4.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qae QaK Qiy Qak QaG QbI.

Import QaC QcvW QHL QMP Q1h QSt QZN Qts QgG QbmP QxJ QclS Qclm QWz Qcln.

Import Qaf QkT QgI QRx QdW QcxZ QcxU Qcl0 QIp QuR.
Section Words.
Context {YiC:MessageWords}.
 
Theorem dispatch_journal bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k p child lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let Reg:=QcvW.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in
reached QG.entry_call start prologue p ->YF p child ->YH child ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->
forall site x args b ls rt r y,reached prologue p site x ->YN site(strlit "run_precompile")args ->
QJ.entry_call x(strlit "run_precompile")args b ls rt ->
evaluate(b,set_locals ls(dec_clock x))=(r,y) ->Yaf r ->lower<=clock y ->
Reg(set_locals ls(dec_clock x)) ->fee_rows msg tx log fence(set_locals ls(dec_clock x)) ->fee_rows msg tx log fence y.
Proof.
intros D start Reg Root Ev Fr Sub BsKey KeyLog Below site x args b ls rt r y At Here Enter Run Flow Time Init(Fee&St).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(YP _ _(proj1 M)_ _ Root)as Cp.
pose proof(YP _ _ Cp _ _ At)as C.
pose proof(YbK _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.
assert(A:YF x child).
{ unfold YF;rewrite(proj2(Yak _ _(proj1 closed_active_frame)_ _ _ _ Cp(proj1 prologue_keeps_active)At));exact Ev. }
assert(B:b=Yg8)by(rewrite(Qci.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
set(en:=set_locals ls(dec_clock x))in*.
pose proof Init as((Tables&Registered) &Cold&Cache).
pose proof Cache as(wd&item&_&_&_&_&_&_& (Front&_) &_& (_&_&_&_&_&W&_) &_).
pose proof Tables as(hp&old&fresh&warm&Ptr&Al&Lim&BT&TF&FM&Top&FH&_).
assert(Le:w2n wd<=w2n bs).
{ destruct Cache as(w&q&_&_&_&_&_&_&_&
(_&_&_&tab&_&_&_&_&Value&Span&_) &
(_&_&_&_&_&Name& (_&Eq) &_&Room&_) &_).
rewrite W in Name;injection Name as<-.
unfold Yj in Eq;rewrite Value in Eq;injection Eq as ->;lia. }
pose proof(Yn _ _ _ _ _ _ Root Visit)as Hit.
destruct(YXT x y(strlit "run_precompile")args Yg8 ls rt r(w2n hp)C(or_intror(or_introl eq_refl))
Enter(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Lim)))Run Flow)as(top&End&Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Mem:forall a,w2n wd<=w2n a ->w2n a+8<=w2n hp ->memory y a=memory en a).
{ intros a Above Bel;exact(Ygz4 input ctxt s0 k p en child wd hp a r y D Root Visit A Fr Front W Ptr Lim Above Bel Run Flow). }
assert(All:forall key,List.In key Yrn ->FLOOKUP(globals y)key=FLOOKUP(globals en)key).
{ intros key I0;pose proof(proj1(forallb_forall _ _)storage_global_check key I0)as Check;
apply andb_true_iff in Check as[Pair B0];apply andb_true_iff in Pair as[Cl Em];
exact(Yap _ _ Cl(Yg8,en)C B0 _ _ Run). }
exact(fee_links_scratch en y bs tx log msg fence first hp top owns(YE bs) (w2n wd)Le BsKey KeyLog
(Sub _ _(or_introl(active_key_region _ _ _ _ _ _ _ _ _))) (Sub _ _(Yka _ _ _ _ _ _ _ _ _ _ _))
Tables Ptr End(proj1 Span) (All(strlit "bs")ltac:(cbn;tauto)) (All(strlit "ts")ltac:(cbn;tauto))Dom Byte
(fun a Low High _=>Mem a Low High)Below(All journal_key(or_introl eq_refl))Fee St).
Qed.

Local Lemma count_kept_at_start:
forallb(fun k=>call_global_check k(preserves_key k 5)(Yh guestFn_frame_exception))(strlit "journal_n"::strlit "ws"::Yq3)=true.
Proof. vm_compute;reflexivity. Qed.


Import Qd0 Qan.
Theorem creation_started_journal input ctxt s0 k cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns(post x en mid head:state 64 HostMemory.HostMemory)child rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let Live:=QcvW.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in
YD QG.entry_call start cut ->YC QG.entry_call start cut ->Yb1 start cut ->
Ybc start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->
YbM bs tx log bo arr floor ->
w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n log ->
w2n msg+176<=w2n packet ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
Qh4.wrapper_packet_origin start cut prepared post msg packet ->
(forall q,reached prepared post(Yh guestFn_modify_state_commit)q ->Ybt q log) ->
reached QG.entry_call start prepared post ->
reached prepared post Ycg x ->cut<=clock x ->Yl en=Yl x ->
reached prepared post(Yh guestFn_frame_start)en ->
evaluate(Yh guestFn_frame_start,en)=(Some(panSem.Return rv),mid) ->
cut<=clock mid ->Yl head=Yl mid ->Yfou en child ->
Live en ->transfer_fields en msg tx fence child owns ->fee_rows msg tx log fence en ->
Live head/\fee_rows msg tx log fence head.
Proof.
intros D start Live U P Seeds Nib SpPl PlBs Geo BsKey KeyLog Room Cover Origin Names Rp PX Cut In AtStart InitRun Time Head
(EvEn&Fr&Empty&rec&Name&Low&Gap)Initial Fields FeeEn.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Cover;right;auto).
assert(Sub:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)
by(intros b len I0;apply Cover;left;exact I0).
assert(Region:owns fence(w2n first-w2n fence))by(apply Sub;right;split;reflexivity).
assert(Below:w2n log+YJ<=w2n tx)by(destruct Geo as(_& ? & ? & ? &_);lia).
set(Rows:=fee_rows msg tx log fence).
assert(FrameRows:forall u v:state 64 HostMemory.HostMemory,Yl v=Yl u ->Live u ->Rows u ->Rows v).
{ intros u v E Lu Fu.
exact(fee_rows_same u v bs tx log msg fence first owns Below(proj1(proj1 Lu))Region
(f_equal Yy E)(f_equal memaddrs E)(f_equal be E)Fu). }
assert(GrowRows:forall u v h top,Live u ->table_heap_frame u v h top ->
FLOOKUP(globals v)(strlit "journal_n")=FLOOKUP(globals u)(strlit "journal_n") ->Rows u ->Rows v).
{ intros u v h top Lu F J Fu.
exact(fee_rows_growth u v bs tx log msg fence first owns h top(proj1(proj1 Lu))Region F Below J Fu). }
assert(RX:reached QG.entry_call start Ycg x)by exact(Yn _ _ _ _ _ _ Rp PX).
pose proof(Yn _ _ _ _ _ _ Rp AtStart)as RootEn.
pose proof(path_mapped _ _ _ _ M RootEn)as Me.
pose proof(f_equal(@globals 64 _)In:globals en=globals x)as Gen.
assert(ActiveX:YF x child)by(unfold YF in*;now rewrite<-Gen).
assert(Cur:FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec))by now rewrite<-Gen.
enough(Live mid/\Rows mid)as(Lm&Fm).
{ split;[exact(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns mid head Head Lm)|].
exact(FrameRows mid head Head Lm Fm). }
destruct(classic(YjL en child))as[Silent|ActiveStart].
- pose proof(proj1(proj1 Initial))as(hp1&os1&fs1&ws1&Ptr1&Align1&High1&_).
destruct(YeFn en mid child rec rv hp1(strlit "journal_n"::strlit "ws"::Yq3)
count_kept_at_start ltac:(cbn;tauto)
Me Empty EvEn Name Fr Low Gap Silent Ptr1 Align1 High1 InitRun)as(Framed&K).
destruct(packet_cache_open start en mid hp1 hp1 bs pl rows n bo arr tx log buf msg fence first packet Framed
(K _(or_intror(or_introl eq_refl))) (proj1(proj2 Initial)) (proj2(proj2 Initial)))as(Cm&Pm).
split;[|exact(GrowRows en mid hp1 hp1 Initial Framed(K _(or_introl eq_refl))FeeEn)].
split;[|exact(conj Cm Pm)].
refine(YgG en mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp1 hp1 Me(proj1 Initial)Owned Room Framed _ _);apply K;cbn;tauto.
- destruct(Ycu _ _ _ U P)as(Up&Pp).
set(Step:=fun u:state 64 HostMemory.HostMemory=>Live u/\Rows u).
refine(Yiuz Step _ _ en mid child rec rv Me Empty EvEn Name Fr Low Gap _ InitRun).
{ intros u v E(Lu&Fu);split;[exact(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns u v E Lu)|exact(FrameRows u v E Lu Fu)]. }
{ intros u v Mu Dom Byte Keys Words(Lu&Fu).
split;[exact(live_child_older start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room u v Mu Dom Byte
(fun q I0=>Keys q(or_intror I0))Words Lu)|].
pose proof(proj1(proj1 Lu))as(h&_&_&_&Ph&Ah&Hh&_).
change(w2n h<=scratchStart)in Hh.
refine(GrowRows u v h h Lu _(Keys _(or_introl eq_refl))Fu).
constructor;[exact Ph|unfold Yo;rewrite Keys by(cbn;tauto);exact Ph|exact Ah|split;[lia|exact Hh]|apply Keys;cbn;tauto|apply Keys;cbn;tauto|
exact Dom|exact Byte|intros a B0;apply Words;lia]. }
intros u z0 r Site SameU Body Finished.
pose proof(YaO _ _ _ _ Site)as Z;rewrite InitRun,Body in Z;cbn[snd]in Z.
pose proof(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns en u SameU Initial)as LiveU.
assert(ActiveU:YF u child).
{ unfold YF;rewrite(f_equal(@globals 64 _)SameU:globals u=globals en);exact EvEn. }
pose proof(fields_same start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns en u child Initial
(f_equal Yy SameU) (f_equal memaddrs SameU) (f_equal be SameU)Fields)as Inputs.
pose proof(transfer_fields_move start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
u child cut(path_mapped _ _ _ _ Me Site)ActiveU Fr LiveU Inputs)as Reads.
pose proof(Yn _ _ _ _ _ _ AtStart Site)as FromP.
assert(O:Qh4.wrapper_packet_origin start cut prologue u msg packet).
{ destruct Origin as(o&ls&ret0&V&E&Ex0&C&N&Hp&Earlier).
exists o,ls,ret0;exact(conj V(conj E(conj Ex0(conj C(conj N(conj Hp(Yn _ _ _ _ _ _ Earlier FromP))))))). }
pose proof(Qcva.move_writer_from_seeds start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
input ctxt s0 k u cut D eq_refl U P(Yn _ _ _ _ _ _ RootEn Site)O
(fun q R=>Names q(Yn _ _ _ _ _ _ FromP R))
Geo(path_mapped _ _ _ _ Me Site)Owned Room Reads)as Move.
pose proof Geo as(BL&LB&BA&AT&ArrLo).
pose proof(dispatch_cache_writer bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
input ctxt s0 k u child cut D(Yn _ _ _ _ _ _ RootEn Site)ActiveU Fr ltac:(lia)ArrLo)as Dispatch.
assert(Emit:forall rn,YSJ(fun q=>Live q/\Rows(with_count rn q))u cut(strlit "emit_transfer_log")).
{ intro rn.
assert(Evx:FLOOKUP(globals x)(strlit "ev")=Some(ValWord child))by exact ActiveX.
refine(Yirl input ctxt s0 k cut x u r z0 child rec _ D U P Seeds ltac:(lia)RX Evx Cur
(Yn _ _ _ _ _ _ RootEn Site) (eq_trans SameU In)Body Finished ltac:(lia)_ _).
- intros y0(((Group&_) &_) &_).
destruct Group as(hp2&os2&fs2&ws2&Ptr2&Align2&High2&_);exists hp2;auto.
- intros x0 y0 hp2 top Mx0 Framed Keys(Lx&Fx);pose proof Lx as(Registered&ColdX&CacheX).
split.
+split.
*refine(YgG x0 y0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp2 top Mx0 Registered Owned Room Framed _ _);apply Keys;cbn;tauto.
*exact(packet_cache_open start x0 y0 hp2 top bs pl rows n bo arr tx log buf msg fence first packet Framed
(Keys _(or_introl eq_refl))ColdX CacheX).
+exact(counted_growth rn x0 y0 bs tx log msg fence first owns hp2 top(proj1 Registered)Region Framed Below Fx). }
refine(YirS Step u z0 r cut _(path_mapped _ _ _ _ Me Site)
(conj LiveU(FrameRows en u SameU Initial FeeEn))Body Finished ltac:(lia) (conj _(conj _ _))).
+intros x0 y0 Mx0(Gl0&Dom&Byte&Words) (Lu&Fu).
split.
*refine(live_child_older start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room x0 y0 Mx0 Dom Byte _ Words Lu).
intros;now rewrite Gl0.
*pose proof(proj1(proj1 Lu))as(h&_&_&_&Ph&Ah&Hh&_).
change(w2n h<=scratchStart)in Hh.
refine(GrowRows x0 y0 h h Lu _ ltac:(now rewrite Gl0)Fu).
constructor;[exact Ph|unfold Yo;now rewrite Gl0|exact Ah|split;[lia|exact Hh]|now rewrite Gl0|now rewrite Gl0|
exact Dom|exact Byte|intros a B0;apply Words;lia].
+intros site x0 args b ls rt v y0 At0 Here Enter Visit Run0 Flow Time0(Lx&Fx).
split;[exact(Move site x0 args b ls rt v y0 At0 Here Enter Visit Run0 Flow Time0 Lx)|].
pose proof(path_mapped _ _ _ _ Me Site)as Mu.
pose proof(YP _ _(proj1 Mu)_ _ At0)as C.
assert(B0:b=Yh guestFn_move_ether)by(rewrite(Qci.entry_body x0 _ _ _ _ _ C Enter);reflexivity).
subst b.
destruct(YcF x0 y0(strlit "move_ether")args _ ls rt v C ltac:(vm_compute;reflexivity)Enter Run0 Flow)as(value& ->).
destruct(Reads site x0 args ls rt value y0 At0 Here Enter Visit Run0 Time0 Lx)as(Cr&sender&recipient&Sn&Rc&QS&QR).
assert(O0:QuR.wrapper_packet_origin start cut(Yh guestFn_move_ether) (set_locals ls(dec_clock x0))msg packet).
{ destruct O as(o&ls0&ret0&V&E&Ex0&C0&N&Hp&Earlier).
pose proof(evaluate_clock _ _ _ _ Ex0)as Bound;change(clock ret0<=clock o-1)in Bound.
exists o,ls0,ret0;exact(conj V(conj E(conj eq_refl(conj(N.le_trans _ _ _ C0(N.le_trans _ _ _ Bound(N.le_sub_l _ _)))(conj N(conj Hp(Yn _ _ _ _ _ _ Earlier Visit))))))). }
exact(proj2(proj2(move_journal input ctxt s0 k cut bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns _ y0 value sender recipient
D U P Nib SpPl ltac:(lia)ltac:(lia)ltac:(lia)O0(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ RootEn Site)Visit)Room Cover BsKey KeyLog
Sn Rc QS QR(fun q R=>Names q(Yn _ _ _ _ _ _ FromP(Yn _ _ _ _ _ _ Visit R)))Geo Cr(proj1 Lx)Run0 Time0 Fx))).
+intros site x0 args b ls rt v y0 At0 Here Enter Visit Run0 Flow Time0(Lx&Fx).
split;[exact(Dispatch site x0 args b ls rt v y0 At0 Here Enter Visit Run0 Flow Time0 Lx)|].
exact(dispatch_journal bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k u child cut D
(Yn _ _ _ _ _ _ RootEn Site)ActiveU Fr Sub BsKey KeyLog Below site x0 args b ls rt v y0 At0 Here Enter Run0 Flow Time0 Lx Fx).
+intros site x0 args b ls rt v y0 At0 Here Enter Visit Run0 Flow Time0(Lx&Fx).
pose proof(proj2(proj1 Fx))as(_&rn&Count&_).
pose proof(path_mapped _ _ _ _ Me Site)as Mu.
pose proof(YP _ _(proj1 Mu)_ _ At0)as C.
assert(B0:b=Yh guestFn_emit_transfer_log)by(rewrite(Qci.entry_body x0 _ _ _ _ _ C Enter);reflexivity).
subst b.
destruct(Emit rn site x0 args _ ls rt v y0 At0 Here Enter Visit Run0 Flow Time0
(conj Lx(eq_rect_r Rows Fx(with_count_same rn _ Count))))as(Ly&Fy).
split;[exact Ly|].
assert(End:FLOOKUP(globals y0)journal_key=Some(ValWord rn)).
{ pose proof(proj1(forallb_forall _ _)storage_global_check journal_key(or_introl eq_refl))as Check;
apply andb_true_iff in Check as[Pair _];apply andb_true_iff in Pair as[Cl Em].
rewrite(Yap _ _ Cl(Yh guestFn_emit_transfer_log,set_locals ls(dec_clock x0))C Em _ _ Run0);exact Count. }
rewrite(with_count_same rn y0 End)in Fy;exact Fy.
Qed.

End Words.

End ClearArea.
End Qcxa.

Module Qcxb.
Import Base.
Import words.
Import finite_map.
Import panSem panProps.
Import ListNotations.

Import string.
Import mlstring.
Import Parameters.
Import pan_commonProps.
Import QaA QY QdC Qts Qawv QcN QLH QrP QaC Qw2 Qth QED QaH Qbb Qb4C QaI QaxV Qas QaQ Qbt QaW QsI.
Import Ast HostMemory.
Import SourceSemantics.
Import QcVA Qie QIR QdK Qer Qew QeC Qai Qbz QJ QaL QG Qaa Qcm QdA QaR QQg QmF QHL Qgd Qaq.
Open Scope N_scope.
Import Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import QclX QcxC Qchn QclY QdD QQ Qaf Qcf Qcvb QcvW QcxB QfT QnJ QMP Qn7 QaF Qb8 Qba Qaz QHL Qct QgZ Qae.


Import QcxT Qfc Qb5q Qb5u QIp QI7 Qjs Qdk Qcvm.
Import lemmas.
Local Opaque evaluate guestAst.
Import Qcl0 QcxU Qcxa QcxZ QbG Qar Qh4 Qan Qd0 QWz Qclw QbJh QclJ Qe3 Qb0t Qap QU QN.
Section Replay.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (wide:word 64->N->Prop) (after last:S) (frame:word 64).
Local Abbreviation live:=(QcvW.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide start).
Definition creation_launch_layout:=
forall post,reached Yax after prepared post ->
evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->
YF post frame ->live post ->creation_prepared after msg tx log fence frame wide post ->
forall head finish out,reached prepared post driver head ->
evaluate(driver,head)=(Some(panSem.Return out),finish) ->
lower<=clock finish ->live head ->
(~YzJ head ->~YAj head ->
YyI head dir(w2n tx) /\YJT head dir).

Theorem creation_launch_with_layout input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Yb1 start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->
YbM bs tx log bo arr floor ->
w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n log ->
w2n msg+176<=w2n packet ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->wide b len) ->
wrapper_packet_origin start lower Yax after msg packet ->
(forall p q,reached Yax after p q ->Ybt q log) ->
reached QG.entry_call start Yax after ->lower<=clock last ->
opened_child_layout after frame ->Ya after(strlit "child")frame ->Ya after(strlit "msg")msg ->
Yj after frame 112=Word msg ->Y7 after bs tx msg fence first wide ->
creation_launch_layout ->
creation_launch_facts start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide after last frame.
Proof.
intros D Init U P Seeds Nib Sp Pl Geo BK KL Room Cover O Names Root Cut Open Child Msg Link Tables Layout
post To Run Active Live Ready head finish out Visit Body Time AtHead.
pose proof(Yn _ _ _ _ _ _ Root To)as Rp.
destruct(creation_start_origin start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide after last frame
input ctxt s0 k post head D Init U P Rp Cut Active ltac:(apply Cover;right;auto)ltac:(apply Cover;left;right;auto)
Room ltac:(destruct Geo as(_& ? & ? & ? &_);lia)Run Live Ready Visit)
as(x&en&mid&rv&PX&Tx&In&At&Ev&T&H&Geometry&Initial& (Fee&St) &Fields&Words&_).
assert(Origin:wrapper_packet_origin start lower prepared post msg packet).
{ destruct O as(o&l&ret&V&E&Ex&C&N&Hp&Earlier);exists o,l,ret.
exact(conj V(conj E(conj Ex(conj C(conj N(conj Hp(Yn _ _ _ _ _ _ Earlier To))))))). }
set(W:=(fun i v=>v=Yj after msg i):MessageWords).
assert(K:@words_kept W msg en).
{ intros i Hi;exact(Words i(proj2(message_offset_bound i Hi))). }
pose proof(@creation_started_journal ClearZone W input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide post x en mid head frame rv D)as Step.
rewrite<-Init in Step.
destruct(Step U P Seeds Nib Sp Pl Geo BK KL Room Cover Origin
(fun q R=>Names _ q(Yn _ _ _ _ _ _ To R))Rp PX Tx In At Ev T H Geometry Initial Fields
(conj Fee(conj St K)))as(_&F&S0&WordsH).
refine(conj F(conj S0(conj WordsH _))).
intros NS NM.
destruct(Layout post To Run Active Live Ready head finish out Visit Body Time AtHead NS NM)as(Limit&Cache).
refine(conj Limit(conj Cache _)).
destruct(Ycu _ _ _ U P)as(Up&Sp1).
pose proof(Yiv8 input ctxt s0 k lower after post last head finish frame out msg D)as Cells.
rewrite<-Init in Cells.
refine(Cells U P Seeds Root Open Link _ To Active Run Visit Body Time WordsH).
pose proof(YiuY input ctxt s0 k lower after frame msg D)as Links.
rewrite<-Init in Links.
refine(Links Up Sp1 Root _ Child Msg _(Yfoy after bs tx msg fence first wide Tables)).
- pose proof(Y5S _ _ _ _ To);pose proof(evaluate_clock _ _ _ _ Run);lia.
- destruct Tables as(hp&_&_&_&_&_&High&_&_&_&Mf&End&_).
change(w2n hp<=scratchStart)in High;lia.
Qed.
End Replay.

End ClearArea.
End Qcxb.

Module Qcxc.
Import Base.
Import words.
Import finite_map.
Import panSem panProps.
Import ListNotations.

Import string.
Import mlstring.
Import Parameters.
Import pan_commonProps.
Import QaA QY QdC Qts Qawv QcN QLH QrP QaC Qw2 Qth QED QaH Qbb Qb4C QaI QaxV Qas QaQ Qbt QaW QsI.
Import Ast HostMemory.
Import SourceSemantics.
Import QcVA Qie QIR QdK Qer Qew QeC Qai Qbz QJ QaL QG Qaa Qcm QdA QaR QQg QmF QHL Qgd Qaq.
Open Scope N_scope.
Import Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import QclX QcxC Qchn QclY QdD QQ Qaf Qcf Qcvb QcvW QcxB QfT QnJ QMP Qn7 QaF Qb8 Qba Qaz QHL Qct QgZ Qae.


Import QcxT Qfc Qb5q Qb5u QIp QI7 Qjs Qdk Qcvm.
Import lemmas.
Local Opaque evaluate guestAst.
Import Qcl0 QcxU Qcxa QcxZ QbG Qar Qh4 Qan Qd0 QWz Qclw QbJh QclJ Qe3 Qb0t Qap QU QN Qcxb Qcm2 Qclz QfT QclB QcM Qbv Qbp Qad Qaa Qa5 Qaq QaC Qas.
Section Replay.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (wide:word 64->N->Prop) (after last:S) (frame:word 64).
Local Abbreviation live:=(QcvW.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide start).
Variable route:S.
Definition creation_directory_steps(piece:word 64->N->Prop):=

forall post,reached Yax after prepared post ->
evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->
YF post frame ->live post ->creation_prepared after msg tx log fence frame wide post ->
forall head finish out,reached prepared post driver head ->
evaluate(driver,head)=(Some(panSem.Return out),finish) ->
lower<=clock finish ->live head ->
(~YzJ head ->~YAj head ->
(forall b len,piece b len ->forall a,YB b len a ->memory head a=memory post a) /\
(forall ws0 item,YaC head ws0 item ->forall b len,piece b len ->
forall c k,YZ item c k ->YU b len c k)).


Theorem creation_layout_from_steps parts records zones index:
mapped route ->reached Qbv.YdI route Yax after ->
Yo route stop ->w2n tx<=w2n packet ->w2n packet<=w2n stop ->
Yqw route dir(w2n tx)parts records zones index ->
let piece:=frozen_piece route dir parts records zones index in
(forall b len,piece b len ->w2n log+YJ<=w2n b/\w2n b+len<=w2n tx) ->
(forall b len,piece b len ->wide b len) ->wide packet(w2n stop-w2n packet) ->
(forall b len,piece b len ->forall a,YB b len a ->memory after a=memory route a) ->
creation_directory_steps piece ->
creation_launch_layout start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide after last frame.
Proof.
intros M Path H Before Room Frozen piece Span Sub Packet Read Steps post Hit Run A L Ready head finish out Visit Body Time Live NS NM.
destruct(Steps post Hit Run A L Ready head finish out Visit Body Time Live NS NM)as(Keep&Away).
refine(YivC route head driver bs tx log msg fence first packet stop wide dir parts records zones index
M(Yn _ _ _ _ _ _ Path(Yn _ _ _ _ _ _ Hit Visit))H Before Room Frozen Span Sub Packet
(proj1(proj1 Live))_ Away).
destruct Ready as(_&_&_&_&Bank).
intros b len R a W;rewrite(Keep b len R a W),<-(Read b len R a W).
apply Bank;destruct(Span b len R)as(Lo&Hi);unfold YB in W.
split;[lia|split;[lia|exists b,len;exact(conj(Sub b len R)W)]].
Qed.
End Replay.

End ClearArea.
End Qcxc.

Module Qcxd.
 
Import QLw QtT QzG QK0 Qcvf QEp QDn Qcvh Qgj QdA.

Import QxU.

Import QaA Qar Qaz.

Import Qcvd Qcvk Qyh Qe3 QiW Qau Qcf QZ QcR Qcvg Qrq Qqv QyC Qce Qam Qah Qao Qcvc QnK QeH QfH QnP QJ Qbw QbZ Qjs QvT Qf8 QP8 QqP Qcvb QcvW Qcva QdC QuR.

Import Qb7 QdD QSO QbR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qgd QY QT QbZ Qa3 Qks QU Qts Qau QbG Qbh QiC QaF Qaj QfH QQ QaL Qdk Qe3 Qv7 Qab Qai Qbn Qjs QBD Qg7 QFF QQJ Qeh QJ QaV Qac Qag QSa QzT QvV QI7 QcJ QiI QIp QnK QeH Qh4 Qcf Qfc Qaa QaR QMV QN QG QdQ Qad Qbp Qbi Qct QuR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import QcvY QcvT Q3X Qn7.
Import HostMemory.
Import Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QUd QVO QaU QdG Qcvl Qaq Qap.

Import alignment.
Import QgH Qcvm QM4.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qae QaK Qiy Qak QaG QbI.

Import QaC QcvW QHL QMP Q1h QSt QZN Qts QgG QbmP QxJ QclS Qclm QWz Qcm4 Qcm5.

Import Qaf QkT QgI QRx QdW QcxZ QcxU Qcl0 QIp QuR.
Section Reads.
Context {reads:ReadPieces}.
 
Theorem dispatch_journal bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k p child lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let Reg:=QcvW.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in
reached QG.entry_call start prologue p ->YF p child ->YH child ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->
forall site x args b ls rt r y,reached prologue p site x ->YN site(strlit "run_precompile")args ->
QJ.entry_call x(strlit "run_precompile")args b ls rt ->
evaluate(b,set_locals ls(dec_clock x))=(r,y) ->Yaf r ->lower<=clock y ->
Reg(set_locals ls(dec_clock x)) ->fee_rows msg owns tx log fence(set_locals ls(dec_clock x)) ->fee_rows msg owns tx log fence y.
Proof.
intros D start Reg Root Ev Fr Sub BsKey KeyLog Below site x args b ls rt r y At Here Enter Run Flow Time Init(Fee&St).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(YP _ _(proj1 M)_ _ Root)as Cp.
pose proof(YP _ _ Cp _ _ At)as C.
pose proof(YbK _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.
assert(A:YF x child).
{ unfold YF;rewrite(proj2(Yak _ _(proj1 closed_active_frame)_ _ _ _ Cp(proj1 prologue_keeps_active)At));exact Ev. }
assert(B:b=Yg8)by(rewrite(Qci.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
set(en:=set_locals ls(dec_clock x))in*.
pose proof Init as((Tables&Registered) &Cold&Cache).
pose proof Cache as(wd&item&_&_&_&_&_&_& (Front&_) &_& (_&_&_&_&_&W&_) &_).
pose proof Tables as(hp&old&fresh&warm&Ptr&Al&Lim&BT&TF&FM&Top&FH&_).
assert(Le:w2n wd<=w2n bs).
{ destruct Cache as(w&q&_&_&_&_&_&_&_&
(_&_&_&tab&_&_&_&_&Value&Span&_) &
(_&_&_&_&_&Name& (_&Eq) &_&Room&_) &_).
rewrite W in Name;injection Name as<-.
unfold Yj in Eq;rewrite Value in Eq;injection Eq as ->;lia. }
pose proof(Yn _ _ _ _ _ _ Root Visit)as Hit.
destruct(YXT x y(strlit "run_precompile")args Yg8 ls rt r(w2n hp)C(or_intror(or_introl eq_refl))
Enter(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Lim)))Run Flow)as(top&End&Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Mem:forall a,w2n wd<=w2n a ->w2n a+8<=w2n hp ->memory y a=memory en a).
{ intros a Above Bel;exact(Ygz4 input ctxt s0 k p en child wd hp a r y D Root Visit A Fr Front W Ptr Lim Above Bel Run Flow). }
assert(All:forall key,List.In key Yrn ->FLOOKUP(globals y)key=FLOOKUP(globals en)key).
{ intros key I0;pose proof(proj1(forallb_forall _ _)storage_global_check key I0)as Check;
apply andb_true_iff in Check as[Pair B0];apply andb_true_iff in Pair as[Cl Em];
exact(Yap _ _ Cl(Yg8,en)C B0 _ _ Run). }
exact(fee_links_scratch en y bs tx log msg fence first hp top owns(YE bs) (w2n wd)Le BsKey KeyLog
(Sub _ _(or_introl(active_key_region _ _ _ _ _ _ _ _ _))) (Sub _ _(Yka _ _ _ _ _ _ _ _ _ _ _))
Tables Ptr End(proj1 Span) (All(strlit "bs")ltac:(cbn;tauto)) (All(strlit "ts")ltac:(cbn;tauto))Dom Byte
(fun a Low High _=>Mem a Low High)Below(All journal_key(or_introl eq_refl)) (All(strlit "ws")ltac:(cbn;tauto))ltac:(intros wx ax Nwx Lox _ Hix;rewrite W in Nwx;injection Nwx as<-;apply Mem;lia)Fee St).
Qed.

Local Lemma count_kept_at_start:
forallb(fun k=>call_global_check k(preserves_key k 5)(Yh guestFn_frame_exception))(strlit "journal_n"::strlit "ws"::Yq3)=true.
Proof. vm_compute;reflexivity. Qed.


Import Qd0 Qan.
Theorem creation_started_reads input ctxt s0 k cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns(post x en mid head:state 64 HostMemory.HostMemory)child rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let Live:=QcvW.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in
YD QG.entry_call start cut ->YC QG.entry_call start cut ->Yb1 start cut ->
Ybc start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->
YbM bs tx log bo arr floor ->
w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n log ->
w2n msg+176<=w2n packet ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
Qh4.wrapper_packet_origin start cut prepared post msg packet ->
(forall q,reached prepared post(Yh guestFn_modify_state_commit)q ->Ybt q log) ->
reached QG.entry_call start prepared post ->
reached prepared post Ycg x ->cut<=clock x ->Yl en=Yl x ->
reached prepared post(Yh guestFn_frame_start)en ->
evaluate(Yh guestFn_frame_start,en)=(Some(panSem.Return rv),mid) ->
cut<=clock mid ->Yl head=Yl mid ->Yfou en child ->
Live en ->transfer_fields en msg tx fence child owns ->fee_rows msg owns tx log fence en ->
Live head/\fee_rows msg owns tx log fence head.
Proof.
intros D start Live U P Seeds Nib SpPl PlBs Geo BsKey KeyLog Room Cover Origin Names Rp PX Cut In AtStart InitRun Time Head
(EvEn&Fr&Empty&rec&Name&Low&Gap)Initial Fields FeeEn.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Cover;right;auto).
assert(Sub:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)
by(intros b len I0;apply Cover;left;exact I0).
assert(Region:owns fence(w2n first-w2n fence))by(apply Sub;right;split;reflexivity).
assert(Below:w2n log+YJ<=w2n tx)by(destruct Geo as(_& ? & ? & ? &_);lia).
set(Rows:=fee_rows msg owns tx log fence).
assert(FrameRows:forall u v:state 64 HostMemory.HostMemory,Yl v=Yl u ->Live u ->Rows u ->Rows v).
{ intros u v E Lu Fu.
exact(fee_rows_same u v bs tx log msg fence first owns Below(proj1(proj1 Lu))Region
(f_equal Yy E)(f_equal memaddrs E)(f_equal be E)Fu). }
assert(GrowRows:forall u v h top,Live u ->table_heap_frame u v h top ->
FLOOKUP(globals v)(strlit "journal_n")=FLOOKUP(globals u)(strlit "journal_n") ->FLOOKUP(globals v)(strlit "ws")=FLOOKUP(globals u)(strlit "ws") ->Rows u ->Rows v).
{ intros u v h top Lu F J W0 Fu.
exact(fee_rows_growth u v bs tx log msg fence first owns h top(proj1(proj1 Lu))Region F Below J W0 Fu). }
assert(RX:reached QG.entry_call start Ycg x)by exact(Yn _ _ _ _ _ _ Rp PX).
pose proof(Yn _ _ _ _ _ _ Rp AtStart)as RootEn.
pose proof(path_mapped _ _ _ _ M RootEn)as Me.
pose proof(f_equal(@globals 64 _)In:globals en=globals x)as Gen.
assert(ActiveX:YF x child)by(unfold YF in*;now rewrite<-Gen).
assert(Cur:FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec))by now rewrite<-Gen.
enough(Live mid/\Rows mid)as(Lm&Fm).
{ split;[exact(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns mid head Head Lm)|].
exact(FrameRows mid head Head Lm Fm). }
destruct(classic(YjL en child))as[Silent|ActiveStart].
- pose proof(proj1(proj1 Initial))as(hp1&os1&fs1&ws1&Ptr1&Align1&High1&_).
destruct(YeFn en mid child rec rv hp1(strlit "journal_n"::strlit "ws"::Yq3)
count_kept_at_start ltac:(cbn;tauto)
Me Empty EvEn Name Fr Low Gap Silent Ptr1 Align1 High1 InitRun)as(Framed&K).
destruct(packet_cache_open start en mid hp1 hp1 bs pl rows n bo arr tx log buf msg fence first packet Framed
(K _(or_intror(or_introl eq_refl))) (proj1(proj2 Initial)) (proj2(proj2 Initial)))as(Cm&Pm).
split;[|exact(GrowRows en mid hp1 hp1 Initial Framed(K _(or_introl eq_refl)) (K _(or_intror(or_introl eq_refl)))FeeEn)].
split;[|exact(conj Cm Pm)].
refine(YgG en mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp1 hp1 Me(proj1 Initial)Owned Room Framed _ _);apply K;cbn;tauto.
- destruct(Ycu _ _ _ U P)as(Up&Pp).
set(Step:=fun u:state 64 HostMemory.HostMemory=>Live u/\Rows u).
refine(Yiuz Step _ _ en mid child rec rv Me Empty EvEn Name Fr Low Gap _ InitRun).
{ intros u v E(Lu&Fu);split;[exact(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns u v E Lu)|exact(FrameRows u v E Lu Fu)]. }
{ intros u v Mu Dom Byte Keys Words(Lu&Fu).
split;[exact(live_child_older start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room u v Mu Dom Byte
(fun q I0=>Keys q(or_intror I0))Words Lu)|].
pose proof(proj1(proj1 Lu))as(h&_&_&_&Ph&Ah&Hh&_).
change(w2n h<=scratchStart)in Hh.
refine(GrowRows u v h h Lu _(Keys _(or_introl eq_refl)) (Keys(strlit "ws")ltac:(cbn;tauto))Fu).
constructor;[exact Ph|unfold Yo;rewrite Keys by(cbn;tauto);exact Ph|exact Ah|split;[lia|exact Hh]|apply Keys;cbn;tauto|apply Keys;cbn;tauto|
exact Dom|exact Byte|intros a B0;apply Words;lia]. }
intros u z0 r Site SameU Body Finished.
pose proof(YaO _ _ _ _ Site)as Z;rewrite InitRun,Body in Z;cbn[snd]in Z.
pose proof(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns en u SameU Initial)as LiveU.
assert(ActiveU:YF u child).
{ unfold YF;rewrite(f_equal(@globals 64 _)SameU:globals u=globals en);exact EvEn. }
pose proof(fields_same start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns en u child Initial
(f_equal Yy SameU) (f_equal memaddrs SameU) (f_equal be SameU)Fields)as Inputs.
pose proof(transfer_fields_move start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
u child cut(path_mapped _ _ _ _ Me Site)ActiveU Fr LiveU Inputs)as Reads.
pose proof(Yn _ _ _ _ _ _ AtStart Site)as FromP.
assert(O:Qh4.wrapper_packet_origin start cut prologue u msg packet).
{ destruct Origin as(o&ls&ret0&V&E&Ex0&C&N&Hp&Earlier).
exists o,ls,ret0;exact(conj V(conj E(conj Ex0(conj C(conj N(conj Hp(Yn _ _ _ _ _ _ Earlier FromP))))))). }
pose proof(Qcva.move_writer_from_seeds start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
input ctxt s0 k u cut D eq_refl U P(Yn _ _ _ _ _ _ RootEn Site)O
(fun q R=>Names q(Yn _ _ _ _ _ _ FromP R))
Geo(path_mapped _ _ _ _ Me Site)Owned Room Reads)as Move.
pose proof Geo as(BL&LB&BA&AT&ArrLo).
pose proof(dispatch_cache_writer bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
input ctxt s0 k u child cut D(Yn _ _ _ _ _ _ RootEn Site)ActiveU Fr ltac:(lia)ArrLo)as Dispatch.
assert(Emit:forall rn,YSJ(fun q=>Live q/\Rows(with_count rn q))u cut(strlit "emit_transfer_log")).
{ intro rn.
assert(Evx:FLOOKUP(globals x)(strlit "ev")=Some(ValWord child))by exact ActiveX.
refine(Yirl input ctxt s0 k cut x u r z0 child rec _ D U P Seeds ltac:(lia)RX Evx Cur
(Yn _ _ _ _ _ _ RootEn Site) (eq_trans SameU In)Body Finished ltac:(lia)_ _).
- intros y0(((Group&_) &_) &_).
destruct Group as(hp2&os2&fs2&ws2&Ptr2&Align2&High2&_);exists hp2;auto.
- intros x0 y0 hp2 top Mx0 Framed Keys(Lx&Fx);pose proof Lx as(Registered&ColdX&CacheX).
split.
+split.
*refine(YgG x0 y0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp2 top Mx0 Registered Owned Room Framed _ _);apply Keys;cbn;tauto.
*exact(packet_cache_open start x0 y0 hp2 top bs pl rows n bo arr tx log buf msg fence first packet Framed
(Keys _(or_introl eq_refl))ColdX CacheX).
+exact(counted_growth rn x0 y0 bs tx log msg fence first owns hp2 top(proj1 Registered)Region Framed Below Fx). }
refine(YirS Step u z0 r cut _(path_mapped _ _ _ _ Me Site)
(conj LiveU(FrameRows en u SameU Initial FeeEn))Body Finished ltac:(lia) (conj _(conj _ _))).
+intros x0 y0 Mx0(Gl0&Dom&Byte&Words) (Lu&Fu).
split.
*refine(live_child_older start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room x0 y0 Mx0 Dom Byte _ Words Lu).
intros;now rewrite Gl0.
*pose proof(proj1(proj1 Lu))as(h&_&_&_&Ph&Ah&Hh&_).
change(w2n h<=scratchStart)in Hh.
refine(GrowRows x0 y0 h h Lu _ ltac:(now rewrite Gl0)ltac:(now rewrite Gl0)Fu).
constructor;[exact Ph|unfold Yo;now rewrite Gl0|exact Ah|split;[lia|exact Hh]|now rewrite Gl0|now rewrite Gl0|
exact Dom|exact Byte|intros a B0;apply Words;lia].
+intros site x0 args b ls rt v y0 At0 Here Enter Visit Run0 Flow Time0(Lx&Fx).
split;[exact(Move site x0 args b ls rt v y0 At0 Here Enter Visit Run0 Flow Time0 Lx)|].
pose proof(path_mapped _ _ _ _ Me Site)as Mu.
pose proof(YP _ _(proj1 Mu)_ _ At0)as C.
assert(B0:b=Yh guestFn_move_ether)by(rewrite(Qci.entry_body x0 _ _ _ _ _ C Enter);reflexivity).
subst b.
destruct(YcF x0 y0(strlit "move_ether")args _ ls rt v C ltac:(vm_compute;reflexivity)Enter Run0 Flow)as(value& ->).
destruct(Reads site x0 args ls rt value y0 At0 Here Enter Visit Run0 Time0 Lx)as(Cr&sender&recipient&Sn&Rc&QS&QR).
assert(O0:QuR.wrapper_packet_origin start cut(Yh guestFn_move_ether) (set_locals ls(dec_clock x0))msg packet).
{ destruct O as(o&ls0&ret0&V&E&Ex0&C0&N&Hp&Earlier).
pose proof(evaluate_clock _ _ _ _ Ex0)as Bound;change(clock ret0<=clock o-1)in Bound.
exists o,ls0,ret0;exact(conj V(conj E(conj eq_refl(conj(N.le_trans _ _ _ C0(N.le_trans _ _ _ Bound(N.le_sub_l _ _)))(conj N(conj Hp(Yn _ _ _ _ _ _ Earlier Visit))))))). }
exact(proj2(proj2(move_journal input ctxt s0 k cut bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns _ y0 value sender recipient
D U P Nib SpPl ltac:(lia)ltac:(lia)ltac:(lia)O0(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ RootEn Site)Visit)Room Cover BsKey KeyLog
Sn Rc QS QR(fun q R=>Names q(Yn _ _ _ _ _ _ FromP(Yn _ _ _ _ _ _ Visit R)))Geo Cr(proj1 Lx)Run0 Time0
ltac:(intros wx Nwx;pose proof(proj2(proj2 Lx))as Px;destruct Px as(w1&it&ow&by0&_&_&_&_&Wk1&_& (h1&_&_&_&_&Nm1&_) &_);
pose proof(eq_trans(eq_sym Nm1)Nwx)as Eqw;injection Eqw as<-;exact Wk1)Fx))).
+intros site x0 args b ls rt v y0 At0 Here Enter Visit Run0 Flow Time0(Lx&Fx).
split;[exact(Dispatch site x0 args b ls rt v y0 At0 Here Enter Visit Run0 Flow Time0 Lx)|].
exact(dispatch_journal bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k u child cut D
(Yn _ _ _ _ _ _ RootEn Site)ActiveU Fr Sub BsKey KeyLog Below site x0 args b ls rt v y0 At0 Here Enter Run0 Flow Time0 Lx Fx).
+intros site x0 args b ls rt v y0 At0 Here Enter Visit Run0 Flow Time0(Lx&Fx).
pose proof(proj2(proj1 Fx))as(_&rn&Count&_).
pose proof(path_mapped _ _ _ _ Me Site)as Mu.
pose proof(YP _ _(proj1 Mu)_ _ At0)as C.
assert(B0:b=Yh guestFn_emit_transfer_log)by(rewrite(Qci.entry_body x0 _ _ _ _ _ C Enter);reflexivity).
subst b.
pose proof(proj1(proj2(proj2(proj2(proj2 Fx)))))as World0.
destruct(Emit rn site x0 args _ ls rt v y0 At0 Here Enter Visit Run0 Flow Time0
(conj Lx(eq_rect_r Rows Fx(with_count_same rn _ Count World0))))as(Ly&Fy).
split;[exact Ly|].
assert(End:FLOOKUP(globals y0)journal_key=Some(ValWord rn)).
{ pose proof(proj1(forallb_forall _ _)storage_global_check journal_key(or_introl eq_refl))as Check;
apply andb_true_iff in Check as[Pair _];apply andb_true_iff in Pair as[Cl Em].
rewrite(Yap _ _ Cl(Yh guestFn_emit_transfer_log,set_locals ls(dec_clock x0))C Em _ _ Run0);exact Count. }
assert(World1:FLOOKUP(globals y0)(strlit "ws")=Some(ValWord read_world)).
{ rewrite(world_run(Yh guestFn_emit_transfer_log) (set_locals ls(dec_clock x0))y0 _ C ltac:(vm_compute;reflexivity)Run0);exact World0. }
rewrite(with_count_same rn y0 End World1)in Fy;exact Fy.
Qed.

End Reads.

End ClearArea.
End Qcxd.

Module Qcxe.
Import Base.
Import words.
Import finite_map.
Import panSem panProps.
Import ListNotations.

Import string.
Import mlstring.
Import Parameters.
Import pan_commonProps.
Import QaA QY QdC Qts Qawv QcN QLH QrP QaC Qw2 Qth QED QaH Qbb Qb4C QaI QaxV Qas QaQ Qbt QaW QsI.
Import Ast HostMemory.
Import SourceSemantics.
Import QcVA Qie QIR QdK Qer Qew QeC Qai Qbz QJ QaL QG Qaa Qcm QdA QaR QQg QmF QHL Qgd Qaq.
Open Scope N_scope.
Import Q3X.
Section ClearArea.
Context {ClearZone:clear_area}.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import QclX QcxC Qchn QclY QdD QQ Qaf Qcf Qcvb QcvW QcxB QfT QnJ QMP Qn7 QaF Qb8 Qba Qaz QHL Qct QgZ Qae.


Import QcxT Qfc Qb5q Qb5u QIp QI7 Qjs Qdk Qcvm.
Import lemmas.
Local Opaque evaluate guestAst.
Import Qcl0 QcxU Qcxa QcxZ QbG Qar Qh4 Qan Qd0 QWz Qclw QbJh QclJ Qe3 Qb0t Qap QU QN Qcxb Qcm2 Qclz QfT QclB QcM Qbv Qbp Qad Qaa Qa5 Qaq QaC Qas Qcxc Qcm4 Qcxd Qclo Qcm8 Qcm7 Qoi.
Section Replay.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (wide:word 64->N->Prop) (after last:S) (frame:word 64).
Theorem creation_directory_from_cache input ctxt s0 k(piece:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Yb1 start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->
YbM bs tx log bo arr floor ->
w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n log ->
w2n msg+176<=w2n packet ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->wide b len) ->
wrapper_packet_origin start lower Yax after msg packet ->
(forall p q,reached Yax after p q ->Ybt q log) ->
reached QG.entry_call start Yax after ->lower<=clock last ->
(forall b len,piece b len ->wide b len) ->
(forall b len,piece b len ->w2n log+YJ<=w2n b/\w2n b+len<=w2n tx) ->
(forall b len,piece b len ->YhV after b len) ->
creation_directory_steps start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide after last frame piece.
Proof.
intros D Init U P Seeds Nib Sp Pl Geo BK KL Room Cover O Names Root Cut Sub Span Layout
post To Run Active Live Ready head finish out Visit Body Time AtHead NS NM.

pose proof(Yn _ _ _ _ _ _ Root To)as Rp.
destruct(creation_start_origin start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide after last frame
input ctxt s0 k post head D Init U P Rp Cut Active ltac:(apply Cover;right;auto)ltac:(apply Cover;left;right;auto)
Room ltac:(destruct Geo as(_& ? & ? & ? &_);lia)Run Live Ready Visit)
as(x&en&mid&rv&PX&Tx&In&At&Ev&T&H&Geometry&Initial& (Fee&St) &Fields&Words&Same&Saved).
assert(Origin:wrapper_packet_origin start lower prepared post msg packet).
{ destruct O as(o&l&ret&V&E&Ex&C&N&Hp&Earlier);exists o,l,ret.
exact(conj V(conj E(conj Ex(conj C(conj N(conj Hp(Yn _ _ _ _ _ _ Earlier To))))))). }
pose proof(proj1(proj1 Initial))as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&_).
pose proof(proj1(proj2 Initial))as(world&item&_&Place&Cache&_).
pose proof Cache as(_&_&_&_&_&W&_).
destruct(YivD en world bs item Cache Place)as(Low&High).
set(zone:=fun(b:word 64)(len:N)=>b=world/\len=w2n bs-w2n world).
set(ext:=fun b len=>wide b len \/zone b len).
set(R:=Build_ReadPieces(fun b len=>piece b len \/zone b len) (fun a v=>v=memory en a)world bs).
assert(K:@reads_kept R log ext tx en).
{ split;[|exact(conj(fun b len a _ _=>eq_refl)(conj W Bs))].
intros b len[I|[-> ->]].
- destruct(Span b len I)as(Lo&Hi);exact(conj(or_introl(Sub b len I))(conj(or_introl Lo)Hi)).
- pose proof(proj1(proj1 Initial))as(_&_&_&_&_&_&_&BT&_).
split;[right;split;reflexivity|split;[right;cbn;split;lia|lia]]. }
assert(Prefix:wide(n2w 88)(w2n bs+80-88))by(apply Cover;left;left;left;right;right;right;right;right;auto).
pose proof(YivF en bs tx msg fence first wide world item(proj1(proj1 Initial))Prefix Cache Place)as Large.
pose proof(@creation_started_reads ClearZone R input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop ext post x en mid head frame rv D)as Step.
rewrite<-Init in Step.
destruct(Step U P Seeds Nib Sp Pl Geo BK KL Room(fun b len I=>or_introl(Cover b len I))Origin
(fun q R0=>Names _ q(Yn _ _ _ _ _ _ To R0))Rp PX Tx In At Ev T H Geometry
(conj(conj Large(proj2(proj1 Initial)))(proj2 Initial))
(YivG en msg tx fence frame wide ext(fun b len I=>or_introl I)Fields)
(conj Fee(conj St K)))as(_&_&_&_&Final&Key&_).
split.
- intros b len I a A;destruct Ready as(_&_&_&_&Kept).
destruct(Span b len I)as(Lo&Hi);unfold YB in A.
assert(Band:Y6P tx log wide a)by(split;[lia|split;[lia|exists b,len;exact(conj(Sub b len I)A)]]).
exact(eq_trans(Final b len a(or_introl I)A)(eq_trans(Saved a Band)(eq_sym(Kept a Band)))).
- intros v q L b len I.
assert(LowKeep:forall a,w2n world<=w2n a ->w2n a+8<=w2n bs ->memory head a=memory en a).
{ intros a A B;apply(Final world(w2n bs-w2n world)a(or_intror(conj eq_refl eq_refl)));unfold YB;lia. }
destruct(YivE en head world bs item Cache Place Key LowKeep v q L)as(-> & ->).
exact(Layout b len I world item(Same world item Cache)).
Qed.
End Replay.

End ClearArea.
End Qcxe.

Module Qcxf.
Import panLang.
Import Qchn Qwy QcwU QcwT Qcvo Qb5u Qb5q Qcwg Qby Qcwd QiK QgZ Qcr QaC Qao QnP QcwV Qcwh Q91 QaU QJ Qag Qfc Qcjh Qbpz QcSJ Qgd QS4 Q1h QMP QHL QiD QaI Qcwi Qcvp Qxs QMV QBD Qdk QaL Qct QcvW QaF Qar Qcjj QqP QhQ QcxA Qcx8 Qd0 Qan Qaz QzG QEp Qcwf Qcvc QrN QPQ QcvT QP8 Qcvb QdC QdD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG Qaf QJ Qac Qaa QQ Qfc QdQ Qe3 Qa7 QaL Qav3 Qh4 QiI QaR QiC Qyk QaA QbG Qar QgE Qad Qu1 Q77 QY Qab QZ Qbp QfP Qae Qai Qcf Qaj QT QN QU QaQ Qas Qbt QaI Qbj Qks QcJ.
Open Scope N_scope.


Import HostMemory.
Import QbJh QcvY Qn7 Q3X QcvU Qah Qm1 Qax Qcc.
Local Opaque evaluate Yi guestAst.
Local Example open_process_keeps_cache_pointer:keeps_key(strlit "ws")Ynj Ych=true.
Proof. vm_compute;reflexivity. Qed.

Import Q3X.

Section ClearArea.
Context {ClearZone:clear_area}.

Theorem process_cache_from_tail(Post:state 64 HostMemory.HostMemory->Prop)input ctxt s0 k lower bo arr pl rows n bs ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
forall en mid frame msg tx log buf dir floor fence first packet stop(base:word 64->N->Prop),
let owns:=Yah base packet stop in
let registered:=fun s=>Y7 s bs tx msg fence first owns/\
Yl8 s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)in
wrapper_packet_origin start lower Ych en msg packet ->reached QG.entry_call start Ych en ->
evaluate(Ych,en)=(Some(panSem.Return(ValWord frame)),mid) ->
lower<=clock mid ->Ya en(strlit "msg")msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
registered en ->
Ym6 en bs pl rows n bo arr tx log buf msg fence first ->
process_cache_exit start en bs arr tx msg fence first packet ->
(forall after last hp,reached Ych en Yax after ->table_heap_frame en after hp hp ->
(forall key,List.In key Y3k ->FLOOKUP(globals after)key=FLOOKUP(globals en)key) ->
wrapper_packet_origin start lower Yax after msg packet ->
reached QG.entry_call start Yax after ->
evaluate(Yax,after)=(Some(panSem.Return(ValWord frame)),last) ->lower<=clock last ->
(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+24<dimword 64) ->
Ya after(strlit "child")frame ->Ya after(strlit "msg")msg ->
opened_child_layout after frame ->YlX after frame ->Yj after frame 112=panSem.Word msg ->
Ydc after frame msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->registered after ->
Ym6 after bs pl rows n bo arr tx log buf msg fence first ->
process_cache_exit start after bs arr tx msg fence first packet ->
Post last) ->
(forall x y,Yl y=Yl x ->Post x ->Post y) ->Post mid.
Proof.
intros D start U P en mid frame msg tx log buf dir floor fence first packet stop base owns registered
Origin Root Run Cut Name MsgEnd Span(Group&Catalog)Seed Live Tail PostFrame.
pose proof Group as(hp&old&fresh&warm&Ptr&Align&High&_&_&_&Room&First&
_&_&_&_&_&_&_&Fits).
destruct(Ycu _ _ _ U P)as(U' &P').
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(Yh5O input ctxt s0 k lower en mid frame msg hp D U' P' Root Name
ltac:(change(w2n hp<=scratchStart)in High;lia)Ptr Align High Run Cut)
as(after&last&Visit&Exec&Time&Exit&Cur& (Child&Named) &Layout&Saved&Link&Low&Frame&Keys&Handles).
assert(OriginAfter:wrapper_packet_origin start lower Yax after msg packet).
{ destruct Origin as(site&ls&ret&R&E&V&T&Local&Heap&To).
exists site,ls,ret;exact(conj R(conj E(conj V(conj T(conj Local(conj Heap(Yn _ _ _ _ _ _ To Visit))))))). }
assert(PacketOwned:owns packet(w2n stop-w2n packet))by(right;auto).
assert(After:registered after).
{ refine(YgG en after _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp
(path_mapped _ _ _ _ M Root) (conj Group Catalog)PacketOwned MsgEnd Frame _ _);apply Keys;cbn;tauto. }
pose proof(proj2(Yak _ _(proj1 decoder_keeps_ws)_ _ _ _
(YP _ _(proj1 M)_ _ Root)open_process_keeps_cache_pointer Visit))as WsAfter.
destruct(packet_cache_open start en after hp hp bs pl rows n bo arr tx log buf msg fence first packet Frame WsAfter Seed Live)
as(Cold&Current).
apply(PostFrame last mid Exit).
exact(Tail after last hp Visit Frame Keys OriginAfter
(Yn _ _ _ _ _ _ Root Visit)Exec Time Cur Child Named Layout Saved Link
(Handles(Yfoy en bs tx msg fence first owns Group))MsgEnd Span After Cold Current).
Qed.

Import QWJ QeW QbR.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcvm Q6Q QcZS Qcc7 Qcc8 Qcij QcxC Qckh QTT QMD QcxK QcwN QcxL QcxF QbI Qau QcxN QcJZ QTm QQg QNS Qni QIR QhH QLM Qqy Qbv QxJ Qauq QaF2 QaY QCR Qgd QdC Qcl8 QcR QcI QcxO QCy Qct QiD Qb3o QaL QclA QcxV Qcvb QCo.

Import QcG1 QB4 QaN QjP Qdn Qfn Qcl0 Qcll QclV QcxU Qcxb QcxB QmF Qclz QfT Qcly Qcm0 Qcm1 QclB Qcxc QlG QmL Qcxe Qclo Qoi.
Section Children.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws:word 64).
End Children.

Theorem prepared_both_from_replay input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop(more:word 64->N->Prop) (after last:S)frame(ready:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Yb1 start lower ->YhA start pl ->Ybc start pl ->
w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->
YbM bs tx log bo arr floor ->
(forall p s,reached Yax after p s ->Ybt s log) ->
wrapper_packet_origin start lower Yax after msg packet ->
reached QG.entry_call start Yax after ->w2n msg+176<=w2n packet ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->more b len) ->
replay_sites_for start lower bo arr pl rows n bs ws ready msg tx log buf dir floor fence first packet stop more after last frame ->
forall post,reached Yax after prepared post ->
evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->
YF post frame ->
QcvW.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more start post ->ready post ->
forall head finish out,reached prepared post driver head ->
evaluate(driver,head)=(Some(panSem.Return out),finish) ->
lower<=clock finish ->
QcvW.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more start head ->
process_cache_exit start finish bs arr tx msg fence first packet/\
((YzJ head \/YAj head ->
Qckx.YEV bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop more head) ->
Qckx.YEV bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop more finish).
Proof.
intros D start M U P Seeds DigBefore NibOrder Sponge PlBs KeyLog Geo JournalAt AfterOrigin AtAfter Before Protect Drive.
intros post AtPost RunPost ActPost Post Ready head finish out VisitHead DriveBody DriveCut LiveHead.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ AtAfter(Yn _ _ _ _ _ _ AtPost VisitHead)))as HeadMap.
destruct(wrapper_under_output input ctxt s0 k lower Yax after msg packet D AfterOrigin)
as(output&InitOut&FromOut).
pose proof(Yn _ _ _ _ _ _ AtPost VisitHead)as DriverAt.
assert(Sites:forall wide:word 64->N->Prop,
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->wide b len) ->
ordinary_head_inputs start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide head ->
ordinary_cache_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide head).
{
clear Protect;intros wide Protect HeadInputs.
assert(Publish:forall en,reached driver head Qcx.finish_body en ->
YjI bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide en lower Yqx).
{ intros e Here x y hashPtr len rv AtX Tgt Code Len Small Range PublishRun CutY(Rx&Lx).
pose proof(Yn _ _ _ _ _ _ DriverAt Here)as Hit.
pose proof(Geo)as(BL&LB&BA&AT&AF).
refine(YXp input ctxt s0 k lower Qcx.finish_body e bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide
D U P NibOrder Sponge ltac:(lia)ltac:(lia)ltac:(lia)Protect ltac:(lia) (Geo)
(JournalAt _ _ Hit)_
(ex_intro _ output(conj InitOut(Yn _ _ _ _ _ _ FromOut Hit)))
(Yn _ _ _ _ _ _ AtAfter Hit)Before x y hashPtr len rv AtX Tgt Code Len Small Range PublishRun CutY Rx Lx).
split;reflexivity. }
assert(HeapPublish:forall en,reached driver head Qcx.finish_body en ->
YjI bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide en lower(history_setter_heap bs arr tx msg fence first)).
{ intros e Here x y hashPtr len rv AtX Tgt Code Len Small Range PublishRun CutY(Rx&Lx).
pose proof(Yn _ _ _ _ _ _ DriverAt Here)as Hit.
pose proof(Geo)as(BL&LB&BA&AT&AF).
refine(history_publication_heap input ctxt s0 k lower Qcx.finish_body e bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide
D U P NibOrder Sponge ltac:(lia)ltac:(lia)ltac:(lia)Protect ltac:(lia) (Geo)
(JournalAt _ _ Hit)_
(ex_intro _ output(conj InitOut(Yn _ _ _ _ _ _ FromOut Hit)))
(Yn _ _ _ _ _ _ AtAfter Hit)Before x y hashPtr len rv AtX Tgt Code Len Small Range PublishRun CutY Rx Lx).
split;reflexivity. }
assert(LowPublish:forall en,reached driver head Qcx.finish_body en ->
YjI bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide en lower(YisL start bs)).
{ intros e Here x y hashPtr len rv AtX Tgt Code Len Small Range PublishRun CutY(Rx&Lx).
pose proof(Yn _ _ _ _ _ _ DriverAt Here)as Hit.
pose proof(Geo)as(BL&LB&BA&AT&AF).
refine(YisM input ctxt s0 k lower e bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide
D U P NibOrder Sponge ltac:(lia)ltac:(lia)ltac:(lia)Protect ltac:(lia) (Geo)
(JournalAt _ _ Hit)
(ex_intro _ output(conj InitOut(Yn _ _ _ _ _ _ FromOut Hit)))
(Yn _ _ _ _ _ _ AtAfter Hit)Before x y hashPtr len rv AtX Tgt Code Len Small Range PublishRun CutY(conj Rx Lx)). }
refine(ordinary_cache_from_inputs start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide
(Protect _ _(or_intror(conj eq_refl eq_refl)))Before head input ctxt s0 k finish out D eq_refl U P NibOrder Sponge ltac:(lia)
(ex_intro _ output(conj InitOut(Yn _ _ _ _ _ _ FromOut DriverAt)))
(fun p st Hit=>JournalAt p st(Yn _ _ _ _ _ _ DriverAt Hit))M Seeds
(Yn _ _ _ _ _ _ AtAfter(Yn _ _ _ _ _ _ AtPost VisitHead))DriveBody DriveCut HeadMap _ KeyLog ltac:(pose proof(Geo)as(_&LBound&_);lia) (Geo)
(ordinary_head_adapter start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide head HeadMap(Geo)
(Protect _ _(or_intror(conj eq_refl eq_refl)))Before Publish HeapPublish LowPublish
(fun b len R=>Protect b len(or_introl R))ltac:(pose proof(Geo)as(_&LB&BA&AT&_);lia)
HeadInputs)).
exact Protect.
}
split.
refine(ordinary_reserved_return lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more input ctxt s0 k head finish out
D M(Yn _ _ _ _ _ _ AtAfter DriverAt)
(ex_intro _ output(conj InitOut(Yn _ _ _ _ _ _ FromOut DriverAt)))
U P Seeds DigBefore ltac:(pose proof(Geo)as(_&LB&BA&AT&_);lia)NibOrder Sponge ltac:(lia) (Geo)
(fun st Hit=>JournalAt _ st(Yn _ _ _ _ _ _ DriverAt Hit))
Before Protect LiveHead DriveBody DriveCut
(Drive post AtPost RunPost ActPost Post Ready head finish out VisitHead DriveBody DriveCut LiveHead)Sites).
refine(QcxY.reserved_root_data lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more input ctxt s0 k head finish out
D M(Yn _ _ _ _ _ _ AtAfter DriverAt)
(ex_intro _ output(conj InitOut(Yn _ _ _ _ _ _ FromOut DriverAt)))
U P Seeds DigBefore ltac:(pose proof(Geo)as(_&LB&BA&AT&_);lia)NibOrder Sponge ltac:(lia) (Geo)
(fun st Hit=>JournalAt _ st(Yn _ _ _ _ _ _ DriverAt Hit))
Before Protect LiveHead DriveBody DriveCut
(Drive post AtPost RunPost ActPost Post Ready head finish out VisitHead DriveBody DriveCut LiveHead)Sites).
Qed.

Theorem prepared_from_replay input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop(more:word 64->N->Prop) (after last:S)frame:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Yb1 start lower ->YhA start pl ->Ybc start pl ->
w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->
YbM bs tx log bo arr floor ->
(forall p s,reached Yax after p s ->Ybt s log) ->
wrapper_packet_origin start lower Yax after msg packet ->
reached QG.entry_call start Yax after ->w2n msg+176<=w2n packet ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->more b len) ->
child_replay_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more after last frame ->
forall post,reached Yax after prepared post ->
evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->
YF post frame ->
QcvW.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more start post ->
prepared_cache_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more post frame.
Proof.
intros D start M U P Seeds Digit Nib Sponge PlBs KeyLog Geo Journal Origin At Before Protect Drive
post To Run Active Live head finish out Visit Body Cut Current.
exact(proj1(prepared_both_from_replay input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more after last frame(fun _=>True)
D M U P Seeds Digit Nib Sponge PlBs KeyLog Geo Journal Origin At Before Protect Drive
post To Run Active Live Logic.I head finish out Visit Body Cut Current)).
Qed.




Import QZ QcJ.
Lemma matched_return_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop
(base wide:word 64->N->Prop)frame(x h t:S)hp:
YbM bs tx log bo arr floor ->
(forall b len,base b len ->wide b len) ->wide packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->
QcvW.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide start x ->
transfer_fields x msg tx fence frame wide ->
Yaw x ->YpD x bs pl rows n bo arr tx log buf msg fence first ->
mapped h ->Yl h=Yl x ->table_heap_frame h t hp hp ->
(forall k,List.In k QclD.YiuG ->FLOOKUP(globals t)k=FLOOKUP(globals h)k) ->
Qckx.YEV bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop base t.
Proof.
intros Geo Inc Own Room Live(_&_&_&key&Field&Query)Links Bag M Eq Heap Names.
pose proof(proj1(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide x h Eq Live))as R.
pose proof(YgG h t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp M R Own Room Heap
(Names _ ltac:(right;right;right;left;reflexivity))
(Names _ ltac:(right;right;right;right;left;reflexivity)))as(Tables&Reg).
split.
- refine(Qcks.Yitr _ _ _ _ _ _ _ _ _ _ _ _ _ Geo h t hp hp Heap _
(Qcks.Yitq _ _ _ _ _ _ _ _ _ _ _ _ _ Geo x h Eq(conj Links Bag))).
intros k K;apply Names;do 5 right;exact K.
- split;[exact(conj(Yej t bs tx msg fence first base wide Tables Inc)Reg)|].
exists key,wide;split;[|exact(conj Tables Query)].
pose proof(proj1 R)as(top&_&_&_&Ptr&_&_&_&_&_&Fit&EndHeap&_).
pose proof(table_heap_before _ _ _ _ Heap)as H;unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
unfold Yj;rewrite(table_older_words _ _ _ _ Heap)by(rewrite Yq by(pose proof(w2n_lt hp);lia);lia).
now rewrite(f_equal(@memory _ _)Eq:memory h=memory x).
Qed.

Theorem tail_cache_children input ctxt s0 k lower bo arr pl rows n bs ws site ls ret val:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Yb1 start lower ->
YhA start pl ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->
w2n(YE bs)+52<=w2n bo ->
YkF bo arr pl rows n bs(fun c=>c=ws)site ->
YIw site ->
QcmA.YivI start lower bo arr pl rows n bs ws site ls ret val ->
wrapper_cache_children start lower bo arr pl rows n bs ws site ls ret val.
Proof.
intros D start U P Seeds DigBefore NibOrder Sponge PlBs KeyBo Inv FeeSite Steps key msg ptr tx log buf dir floor fence first s owns Sender SendCell Al At Enter Run Cut Layout
Journal Tables Cold Storage Pos Seed Warm SenderRegion Empty Dest Safe Owned Cache AreaStart.
assert(FeeStart:Yeg tx log s).
{ pose proof Tables as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&Ts&_).
pose proof(proj2 Journal)as(BsLog&LogBo&BoArr&ArrTx&_).
destruct(FeeSite bs tx log Bs Ts(proj1(proj1 Journal))ltac:(lia)ltac:(lia))as(Ln&OwnJ).
exact(conj(Yce site s eq_refl Ln)(YBr site s tx log eq_refl OwnJ)). }
destruct(Steps key msg ptr tx log buf dir floor fence first Sender SendCell Al At Enter Run Cut Layout
Journal Tables Cold Storage Pos Seed Warm SenderRegion Empty Dest Safe Owned Cache FeeStart)as(Process&Create).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof Layout as(_&_&_&_&_&Sk0&Log0&_).
assert(KeyLog:w2n(YE bs)+64<=w2n log).
{ pose proof Inv as(_&All).
destruct(All ws eq_refl)as(_&idxJ&_).
destruct idxJ as(idx&heap0&sk&j&owner&tab&_&SK&J&Cap&_&After&_).
change(FLOOKUP(globals site)sk_key=Some(ValWord(YE bs)))in Sk0.
change(FLOOKUP(globals site)(strlit "journal")=Some(ValWord log))in Log0.
rewrite Sk0 in SK;injection SK as<-;rewrite Log0 in J;injection J as<-;exact After. }
split.
2:{ intro Zero;pose proof(proj2 Journal)as(BL0&LB0&BA0&AX0&_).
destruct(Create Zero)as(Limit&Order&Roots&Debits).
intros route last packet stop small reg0 Origin Visit Body Time Named Null Out Room Span Prefix Keys GKeep ToRoute Init0 Cold0 Live.
pose proof Tables as(_&_&_&_&_&_&_&_&TxFit&Fence&_).
pose proof Layout as(_&_&_&_&_&_&_&_&EntryCatalog).
assert(RouteLimit:YdQ route dir(YcW(YhV s)tx)).
{ refine(Yiv9 s route bs pl rows n bo arr tx log buf ws dir floor(w2n fence)packet stop(YhV s)
(path_mapped _ _ _ _ M At)EntryCatalog Limit ltac:(lia)Prefix _ _);apply Keys;cbn;tauto. }
assert(SiteFrame:table_heap_frame site route packet stop)by(destruct Prefix;constructor;assumption).
destruct(YivA site route bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(YhV s)
Seed Warm(proj2 Journal)Tables SiteFrame Span(fun k I=>Keys k(or_intror(or_intror I)))RouteLimit)
as(parts&records&zones&index&Frozen&PieceBounds&Protected&Big&Group0).
assert(ApartRoute:forall b len,frozen_piece route dir parts records zones index b len ->YhV route b len).
{ intros b len I w q Z;apply(Protected b len I w q).
destruct Owned as(world&item&_&Place&L0&_).
refine(Yiv0 s route bs packet stop world item Prefix ltac:(lia)_ L0 Place w q Z).
apply GKeep;unfold Yrn;cbn;tauto. }
set(extended:=fun b len=>owns b len \/frozen_piece route dir parts records zones index b len)in*.
set(base:=Yah extended packet stop)in*.
pose proof(conj Group0(proj2 Init0))as Init.
clear Tables Create;rename Big into Tables.
refine(creation_cache_from_calls input ctxt s0 k lower bo arr pl rows n bs ws s msg tx log buf dir floor fence first extended D M BL0 ltac:(lia)
route last packet stop Origin Visit Body Time Named Null Out Room Span Prefix Keys GKeep ToRoute Init Cold0 Live _).
intros cold exit.
assert(Outer:reached YdI route create_branch route).
{ rewrite(proj2 YqO);eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|].
exact(branch_run _ _ _ _ _(Yero route last msg _ Named Null Body)). }
split.
2:{ intros en mid v To Ex T Name Reg Prior Before DeployBack(FeeCreation&J0&DeployKeep)Ln Bag.
pose proof(Yn _ _ _ _ _ _ Outer To)as Path.
pose proof(Yn _ _ _ _ _ _ Visit Path)as Root.
assert(Src:wrapper_packet_origin start lower(Yh guestFn_process_create_message)en msg packet).
{ destruct Origin as(o&ol&ret0&V&E&R&C&N&Hp&J).
exists o,ol,ret0;exact(conj V(conj E(conj R(conj C(conj N(conj Hp(Yn _ _ _ _ _ _ J Path))))))). }
assert(Nm:Ybt en log).
{ assert(Ms:mapped s)by exact(path_mapped _ _ _ _ M At).
exact(Ymb Ybf s _ en log(proj1 Ms)
ltac:(split;vm_compute;reflexivity) (Yn _ _ _ _ _ _ ToRoute Path) (proj1 Journal)). }
pose proof(proj2 Journal)as(BL&LB&BA&AX&AF).
assert(Writers:creation_exit_steps start en lower bs arr tx msg fence first packet).
{ refine(root_exit_steps start en lower bs arr tx msg fence first packet pl rows n bo log buf ws dir floor stop base
M(Yae _ _ _ D)U P Root(proj2 Journal) (or_intror(conj eq_refl eq_refl))Room _ _).
2:{ intros st ls0 rt0 fr z AtBind Rst Ent call LocalMsg Eval Tz.
pose proof(YbK _ en _ st(strlit "process_message")_ Ych ls0 rt0 Rst
ltac:(split;reflexivity)Ent)as VisitCall.
assert(OriginCall:wrapper_packet_origin start lower Ych call msg packet).
{ destruct Src as(o&ol&ret0&V&E&R&C&N&Hp&J).
exists o,ol,ret0;exact(conj V(conj E(conj R(conj C(conj N(conj Hp(Yn _ _ _ _ _ _ J VisitCall))))))). }
assert(SiteTime:lower<=clock st).
{ pose proof(evaluate_clock _ _ _ _ Eval)as Ct;change(clock z<=clock st-1)in Ct;lia. }
assert(ProtectBase:forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->base b len).
{ intros p l[R|R];[left;left;left;left;exact R|right;exact R]. }
destruct(creation_prefix_registered input ctxt s0 k lower en st call bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop base
D M U P NibOrder Sponge ltac:(lia)ltac:(lia)ltac:(lia)ProtectBase(proj2 Journal)
Src Root Room Name J0 Ln AtBind SiteTime eq_refl Reg)as(TablesCall&LinksCall).
destruct(creation_prefix_caches input ctxt s0 k lower en st call msg packet bs pl rows n bo arr tx log buf fence first base stop
D U P Src Name J0 Ln BL ltac:(lia)ltac:(lia)ltac:(lia)AtBind SiteTime eq_refl Bag(proj1 TablesCall)
(or_intror(conj eq_refl eq_refl))Span Before)as(BagCall&CC&PC&PrefixBack).
set(Post:=fun x:S=>process_cache_exit start x bs arr tx msg fence first packet/\
Qckx.YEV bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop base x).
assert(FrPost:forall x y,Yl y=Yl x ->Post x ->Post y).
{ intros x y Eq(Q&R).
exact(conj(process_exit_frame start x y bs arr tx msg fence first packet Eq Q)
(QcxX.root_return_frame bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop base(proj2 Journal)x y Eq R)). }
refine(process_cache_from_tail Post input ctxt s0 k lower bo arr pl rows n bs ws D U P
call z fr msg tx log buf dir floor fence first packet stop extended OriginCall
(Yn _ _ _ _ _ _ Root VisitCall)Eval Tz LocalMsg Room Span TablesCall CC PC
_ FrPost).
intros after last0 hp Visit0 HF Keys0 Orig0 At0 Run0 Cut0 Cur Child Named0 Layout0 Captured Link Handles Before0 Size Reg0 Cold1 Current.
destruct(creation_transfer_origin input ctxt s0 k lower en st call bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop base
D M U P NibOrder Sponge ltac:(lia)ltac:(lia)ltac:(lia)ProtectBase(proj2 Journal)
Src Root Room Name J0 Ln AtBind SiteTime eq_refl Reg after hp fr HF Link)
as(wide&Inc&Group&Env&Empty0&Zero0&Placement&Transfer&MsgKeep&ReadKeep).
assert(WrapperKeep:forall a,Qaq.YB msg 176 a ->memory after a=memory s a).
{ intros a W;rewrite(MsgKeep a W),(DeployKeep a(or_introl W)).
destruct Prefix as[_ _ _ _ _ _ _ _ Older];apply Older;unfold Qaq.YB in W;lia. }
assert(BK:w2n bs+80<=w2n(YE bs)).
{ apply YlF;destruct(proj1 Reg)as(hcap&_&_&_&_&_&Cap&Bl&Tr&Fm&Mf&End&_);lia. }
pose proof(creation_prefix_fee input ctxt s0 k lower en st call bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop base
D M U P NibOrder Sponge ltac:(lia)ltac:(lia)ltac:(lia)ProtectBase(proj2 Journal)
BK KeyLog Src Root Room Name J0 AtBind SiteTime eq_refl Reg FeeCreation)as FeeCall.
assert(FeeOpened:Yvd tx log fence after).
{ refine(QclS.fee_rows_growth call after bs tx log msg fence first base hp hp
(proj1 TablesCall)_ HF ltac:(lia)_ FeeCall).
- apply ProtectBase;left;right;auto.
- apply Keys0;unfold Y3k;cbn;tauto. }
assert(Protect:forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->wide b len)
by(intros b len H;apply Inc,ProtectBase,H).
assert(Names0:forall p a,reached Yax after p a ->Ybt a log).
{ intros p a Hit;refine(Ymb QcI.creation_body en p a log(YP _ _(proj1 M)_ _ Root)
ltac:(split;reflexivity) (Yn _ _ _ _ _ _ VisitCall(Yn _ _ _ _ _ _ Visit0 Hit))Nm). }
assert(ApartHead:forall b len,frozen_piece route dir parts records zones index b len ->YhV after b len).
{ intros b len I w q Z.
apply(ApartRoute b len I w q),DeployBack,PrefixBack.
destruct CC as(world&item&_&Place&L0&_).
pose proof(proj1 TablesCall)as(g&_&_&_&Ptr&_&_&BT&TF&FM&MF&FH&_).
pose proof(table_heap_before _ _ _ _ HF)as P0.
unfold Yo in Ptr,P0;rewrite P0 in Ptr;injection Ptr as<-.
refine(Yiv0 call after bs hp hp world item HF ltac:(lia)_ L0 Place w q Z).
exact(proj2(Yak _ _(proj1 decoder_keeps_ws)_ _ _ _
(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Root VisitCall))
open_process_keeps_cache_pointer Visit0)). }
pose proof(creation_directory_from_cache start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide after last0 fr
input ctxt s0 k(frozen_piece route dir parts records zones index)D eq_refl U P Seeds NibOrder Sponge PlBs
(proj2 Journal)BK KeyLog Room Protect Orig0 Names0 At0 Cut0
(fun b len W=>Inc b len(or_introl(or_intror W)))PieceBounds ApartHead)as LayoutSteps.
assert(LayoutLaunch:creation_launch_layout start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide after last0 fr).
{ refine(creation_layout_from_steps start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide after last0 fr
route parts records zones index(path_mapped _ _ _ _ M Visit)
(Yn _ _ _ _ _ _ Path(Yn _ _ _ _ _ _ VisitCall Visit0)) (table_heap_after _ _ _ _ Prefix)
ltac:(lia)ltac:(lia)Frozen PieceBounds(fun b len W=>Inc b len(or_introl(or_intror W)))
(Inc _ _(or_intror(conj eq_refl eq_refl)))_ LayoutSteps).
intros b len W a A0.
destruct(PieceBounds b len W)as(Lo&Hi);unfold Qaq.YB in A0.
assert(R:base b len)by(left;right;exact W).
rewrite(ReadKeep b len a R A0 ltac:(lia)ltac:(lia)).
apply DeployKeep;right;split;[lia|split;[lia|exists b,len;exact(conj R A0)]]. }
assert(SrcBs:sourceBase<=w2n bs)by exact(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate) (N.le_trans _ _(w2n bs)Sponge ltac:(lia))).
pose proof(creation_launch_with_layout start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide after last0 fr
input ctxt s0 k D eq_refl U P Seeds NibOrder Sponge PlBs(proj2 Journal)BK KeyLog Room Protect Orig0 Names0 At0 Cut0 Layout0 Child Named0 Link Group LayoutLaunch)as Launch.
pose proof(creation_replay_from_heads start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide after last0 fr
input ctxt s0 k s D eq_refl At0 U P Seeds Roots Debits Room SrcBs BL ltac:(lia)Names0 Order WrapperKeep Placement Transfer Launch)
as(Drive&Inactive).
assert(Bundle:YpD after bs pl rows n bo arr tx log buf msg fence first).
{ destruct BagCall as(world&kb&X&Old);exists world,kb,X.
pose proof(proj2(Yak _ _(proj1 decoder_keeps_ws)_ _ _ _
(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Root VisitCall))
open_process_keeps_cache_pointer Visit0))as WsAfter.
destruct HF as[Ptr0 Ptr1 Align0 Span0 _ _ Dom Byte Older].
refine(YiUB call after hp hp bs pl rows n bo arr tx log buf msg fence first world kb X
Ptr0 Ptr1 Align0 Span0 Dom Byte _ BL ltac:(lia) (fun a _=>Older a)Old).
intros g[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];try exact WsAfter;apply Keys0;cbn;tauto. }
refine(creation_child_return start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide Post
input ctxt s0 k after last0 fr D eq_refl U P Seeds(proj2 Journal)Orig0(Names0 _)At0 Layout0 Link
(path_mapped _ _ _ _ M At0)Named0(proj1(proj2 Layout0))Run0 Cut0(Inc _ _(or_intror(conj eq_refl eq_refl)))
Before0(conj(conj Group(proj2 Reg0))(conj Cold1 Current))Transfer Size NibOrder Sponge ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)
Protect Env Empty0 Zero0 Placement(Yty call after bs tx msg fence first base hp hp(proj1 TablesCall)HF LinksCall)
Bundle BK KeyLog FeeOpened _ FrPost _).
- intros post ToPost RunPost ActPost PostLive Ready head finish out VisitHead DriveBody DriveCut LiveHead.
destruct(prepared_both_from_replay input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide after last0 fr
(creation_prepared after msg tx log fence fr wide)D M U P Seeds DigBefore NibOrder Sponge PlBs KeyLog(proj2 Journal)Names0 Orig0 At0 Before0 Protect Drive
post ToPost RunPost ActPost PostLive Ready head finish out VisitHead DriveBody DriveCut LiveHead)as(Exit&Result).
assert(Early:YzJ head \/YAj head ->
Qckx.YEV bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide head).
{ intro Short.
destruct(Inactive post ToPost RunPost ActPost PostLive Ready head finish out VisitHead DriveBody DriveCut LiveHead Short)
as((Caller&JournalH) &Untouched&SameTarget).
pose proof(Names0 _ head(Yn _ _ _ _ _ _ ToPost VisitHead))as NamesH.
pose proof(proj1(proj1 LiveHead))as(hcap&_&_&_&_&_&Cap&Bl&Tr&Fm&Mf&End&_).
assert(SB:sourceBase<=w2n YG)by(vm_compute;discriminate).
split.
- exact(conj Caller(YirN head bs pl rows n bo arr tx log buf msg fence first ltac:(lia)
(YlF bs ltac:(lia))ltac:(lia)NamesH Untouched JournalH(proj1(proj2 LiveHead)))).
- split;[exact(proj1 LiveHead)|].
destruct Transfer as(_&_&_&dst&WordAt&Read).
exists dst,wide;exact(conj(eq_trans SameTarget WordAt)(conj(proj1(proj1 LiveHead))Read)). }
destruct(Result Early)as(Pre& (Rt&Ct) &Key).
exact(conj Exit(conj Pre(conj(conj(Yej finish bs tx msg fence first base wide Rt Inc)Ct)Key))).
- intros x h t top Lx Fields Links BagX Mh Eq Frame Names CacheEnd.
exact(conj CacheEnd(matched_return_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop base wide fr
x h t top(proj2 Journal)Inc(Inc _ _(or_intror(conj eq_refl eq_refl)))Before0 Lx Fields Links BagX Mh Eq Frame Names)). }
intros call Hit.
destruct(wrapper_under_output input ctxt s0 k lower _ _ _ _ D Src)as(output&Out0&Sub).
assert(J:Ybt call log).
{ refine(Ymb QcI.creation_body en _ call log(YP _ _(proj1 M)_ _ Root)_ Hit Nm).
split;vm_compute;reflexivity. }
refine(ordinary_code_from_inputs input ctxt s0 k lower call bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop base
D U P NibOrder Sponge ltac:(lia)ltac:(lia)ltac:(lia)_ ltac:(lia) (proj2 Journal)J
(ex_intro _ output(conj Out0(Yn _ _ _ _ _ _ Sub Hit)))
(Yn _ _ _ _ _ _ Root Hit)Room).
intros p l[R|R];[left;left;left;left;exact R|right;exact R]. }
exact(creation_packet_exit start lower en mid v bs arr tx msg fence first packet
M(Yae _ _ _ D) (YeE input ctxt s0 k _ _ en _ D Root(or_introl eq_refl))
U P Root Ex ltac:(lia)Name
Writers). }
intros lc rt mid v en Call To Ex T Reg _ Prior.
destruct Journal as(Jnames&Geometry).
destruct Layout as(_&_&Target&_&Geo&_);destruct Geo as[? [KeyStart KeyEnd]KeyArray Buf ? Fit Floor].
assert(Path:reached YdI route(Yh guestFn_account_deployable)en)
by exact(Yn _ _ _ _ _ _ Outer To).
split.
{ pose proof Tables as(_&_&_&_&_&_&_&Bt&Tf&Fm&Mf&_).
assert(Saved:forall a,creation_watch msg log packet base a ->exists b len,extended b len/\Qaq.YB b len a).
{ intros a[W|(_&Hi&b&len&R&W)].
- exists fence,(w2n first-w2n fence);split;[left;left;left;right;auto|unfold Qaq.YB in*;lia].
- destruct R as[R|[->_]];[now exists b,len|unfold Qaq.YB in W;lia]. }
split.
1:{ pose proof(YhpB site route ls ptr bs tx msg fence first packet stop extended(YP _ _(proj1 M)_ _ Visit)
ltac:(left;left;left;left;left;left;auto)Cold Tables Target(proj2 Dest)Prefix Room ltac:(lia)Named Null lc rt Call)as Operand.
destruct Geometry as(BL&LB&BA&AX&_).
refine(creation_read_region_fee(Yh guestFn_account_deployable) (or_introl eq_refl)
input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop base en mid v
D U P NibOrder Sponge ltac:(lia)ltac:(lia)ltac:(lia)_(Yn _ _ _ _ _ _ Visit Path)Room _
KeyStart KeyLog ltac:(lia) (proj1 Operand)Reg Ex ltac:(lia)_).
- destruct Origin as(o&ol&ret0&V&E&R&C&N&Hp&J).
exists o,ol,ret0;exact(conj V(conj E(conj R(conj C(conj N(conj Hp(Yn _ _ _ _ _ _ J Path))))))).
- intros p l[R|R];[left;left;left;left;exact R|right;exact R].
- destruct Owned as(world&item&_&_&_&_&G).
assert(SFrame:table_heap_frame site route packet stop)by(destruct Prefix;constructor;assumption).
refine(YLD _ _ _ route en eq_refl _).
refine(QclS.fee_rows_growth site route bs tx log msg fence first _ packet stop G _ SFrame ltac:(lia)_ _).
+left;right;auto.
+apply GKeep;unfold Yrn;cbn;tauto.
+exact(YLD _ _ _ s site eq_refl(conj FeeStart(Yiss s bs tx fence Cold Storage))). }
refine(deployment_journal_seed input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first extended
(creation_watch msg log packet base)D U P NibOrder Sponge ltac:(lia)ltac:(lia)ltac:(lia)ltac:(intros a[[L H]|[L[H _]]];lia)
(fun b len R=>or_introl(or_introl(or_introl R)))Saved en mid v packet stop
_ _ _ _ Null _ _ _(Yn _ _ _ _ _ _ Visit Path)Ex ltac:(lia)Room Span ltac:(intros a[[L H]|[L[H _]]];lia)Reg).
- exact(YhpB site route ls ptr bs tx msg fence first packet stop extended(YP _ _(proj1 M)_ _ Visit)
ltac:(left;left;left;left;left;left;auto)Cold Tables Target(proj2 Dest)Prefix Room ltac:(lia)Named Null lc rt Call).
- exact(Yeon site route ls tx msg bs fence first packet stop extended Storage Cold Tables
ltac:(left;left;left;left;left;right;right;right;right;right;auto)Prefix Room).
- unfold Ybt;change(Ybt route log).
destruct Jnames as(J&Cap);unfold Ybt;rewrite !GKeep by(unfold Yrn;cbn;tauto);exact(conj J Cap).
- exact(YhpF site route ls ptr msg fence packet stop Target(proj2 Dest)Empty Prefix Room Null).
- exact(YhpG site route ls ptr msg packet stop Target(proj2 Dest)Prefix Room Null).
- assert(SFrame:table_heap_frame site route packet stop)by(destruct Prefix;constructor;assumption).
exact(Yhp2 route en _ _ _ _ _ eq_refl(Yg5L site route bs tx msg fence first packet stop SenderRegion SFrame Room)).
- destruct Origin as(o&ol&ret0&V&E&R&C&N&Hp&J).
exists o,ol,ret0;exact(conj V(conj E(conj R(conj C(conj N(conj Hp(Yn _ _ _ _ _ _ J Path))))))).
}
refine(deploy_keeps_caches input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first extended en mid v packet stop
D U P NibOrder Sponge ltac:(lia)ltac:(lia)ltac:(lia) (fun b len R=>or_introl(or_introl(or_introl R)))
_ _ _ _(Yn _ _ _ _ _ _ Visit Path)Ex ltac:(lia)Room Span Reg _ _ Prior).
- exact(YhpB site route ls ptr bs tx msg fence first packet stop extended(YP _ _(proj1 M)_ _ Visit)
ltac:(left;left;left;left;left;left;auto)Cold Tables Target(proj2 Dest)Prefix Room ltac:(lia)Named Null lc rt Call).
- unfold Ybt;change(Ybt route log).
destruct Jnames as(J&Cap);unfold Ybt;rewrite !GKeep by(unfold Yrn;cbn;tauto);exact(conj J Cap).
- exact(YhpG site route ls ptr msg packet stop Target(proj2 Dest)Prefix Room Null).
- destruct Origin as(o&ol&ret0&V&E&R&C&N&Hp&J).
exists o,ol,ret0;exact(conj V(conj E(conj R(conj C(conj N(conj Hp(Yn _ _ _ _ _ _ J Path))))))).
- exact(Yce route en eq_refl(Yhxs s route bs tx msg fence first packet stop extended Tables Prefix(proj1 FeeStart))).
- assert(LowBs:sourceBase<=w2n bs)by exact(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate) (N.le_trans _ _(w2n bs)Sponge ltac:(lia))).
destruct(YiLf s bs pl rows n bo arr tx log buf msg fence first extended Tables
(fun b len R=>or_introl(or_introl(or_introl R)))LowBs KeyStart ltac:(destruct Geometry as(_&LB&BA&AX&_);lia)
Jnames Storage(proj2 FeeStart) (creation_cache_frame site s _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Owned))as(world&kb&X&Old).
exists world,kb,X.
destruct Prefix as[Hp New Align Span0 _ _ Dom Byte Older].
destruct Geometry as(BL&LB&BA&AX&_).
exact(YiUB s en packet stop bs pl rows n bo arr tx log buf msg fence first world kb X
Hp New Align Span0 Dom Byte GKeep BL ltac:(lia) (fun a _=>Older a)Old). }
intros Low en mid frame packet stop more registered Count JournalAt Origin Root Body Time Name Room Span Heap Keys Init Prior Live.
refine(process_cache_from_tail(fun x=>process_cache_exit start x bs arr tx msg fence first packet)input ctxt s0 k lower bo arr pl rows n bs ws D U P
en mid frame msg tx log buf dir floor fence first packet stop owns Origin Root Body Time Name Room Span Init Prior Live _(fun x y=>process_exit_frame start x y bs arr tx msg fence first packet)).
intros after last hp Visit HF OpenKeys AfterOrigin AtAfter Exec T Cur Child Named Layout0 Captured Link Handles Before Size Reg Cold0 Current.
pose proof(Process Low en mid frame packet stop Origin Root Body Time Name Room Span Heap Keys Init Prior(YjKK _ _ _ _ _ _ _ _ _ Live)
after last hp Visit HF OpenKeys AfterOrigin AtAfter Exec T Cur Child Named Layout0 Captured Link Handles Before Size Reg Cold0(YjKK _ _ _ _ _ _ _ _ _ Current))as Sites.


assert(NZ:ptr<>n2w 0).
{ intros E;rewrite E in Low;change(w2n(n2w 0:word 64))with 0 in Low;unfold sourceBase in Low;lia. }
destruct Safe as[Bad|(PtrLow&PtrEnd)];[contradiction|].
assert(Fields:transfer_fields after msg tx fence frame more).
{ refine(Yirh s en after bs pl rows n bo arr tx log buf msg fence first packet stop hp frame key ptr more
(creation_cache_frame site s bs pl rows n bo arr tx log buf msg fence first eq_refl Owned)
Cold Storage SendCell Al(or_introl(or_intror(conj eq_refl eq_refl))) (proj1 Dest NZ)
PtrLow PtrEnd _ Heap(proj1 Init)HF Link).
intros b len Seg;exact(or_introl(or_introl(or_introl Seg))). }
assert(Names:forall k,List.In k[strlit "bal_accounts";Yag false] ->
FLOOKUP(globals after)k=FLOOKUP(globals en)k).
{ intros name[<-|[<-|[]]];apply OpenKeys;cbn;tauto. }
assert(SiteFrame:table_heap_frame site en packet stop)by(destruct Heap;constructor;assumption).
destruct(YfpJ site en after bs pl rows n bo arr tx log buf ws dir floor fence msg first packet stop hp more
Seed Warm SiteFrame HF(fun name I=>Keys name(or_intror(or_intror I)))Names(proj1 Reg)
(or_intror(conj eq_refl eq_refl)))as(Scan0&_).
pose proof Layout as(_&_&Ptr24&_&Geom&SkSite&LogSite&_).
assert(BSKey:w2n bs+80<=w2n(YE bs)).
{ apply YlF;destruct(proj1 Init)as(hcap&_&_&_&_&_&Cap&Bl&Tr&Fm&Mf&End&_);lia. }
assert(Recipient:YrF site msg bs)by(exists ptr;exact(conj PtrLow(conj PtrEnd(conj Ptr24(proj1 Dest NZ))))).
pose proof(Yepf site en msg bs packet stop Recipient SiteFrame Room)as InEn.
pose proof(table_heap_after _ _ _ _ SiteFrame)as HpStop;pose proof(table_heap_before _ _ _ _ HF)as HpBefore.
unfold Yo in HpStop,HpBefore;rewrite HpStop in HpBefore;injection HpBefore as<-.
pose proof(Yepf en after msg bs stop stop InEn HF ltac:(lia))as InAfter.
pose proof(YfpK site msg fence first packet Warm(table_heap_before _ _ _ _ SiteFrame))as SeedHead.
pose proof(YfpL site en msg packet stop SeedHead SiteFrame)as EntryHead.
pose proof(YfpL en after msg stop stop EntryHead HF)as AfterHead.
assert(Limit:w2n stop<=scratchStart).
{ destruct(proj1 Init)as(h&_&_&_&PtrH&_&Max&_).
unfold Yo in PtrH;rewrite HpStop in PtrH;injection PtrH as<-;exact Max. }
pose proof(proj2 Journal)as(BsLog&LogBo&BoArr&ArrTx&FloorBound).
pose proof(dispatch_loop_from_writers start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more input ctxt s0 k after frame
D eq_refl U P NibOrder DigBefore Sponge(or_introl(or_introl(or_introl(Yka _ _ _ _ _ _ _ _ _ _ _))))
ltac:(lia)ltac:(lia)FloorBound KeyBo(system_builder_storage_key_bound _ _ _ _ _ _ Geom)ArrTx AfterOrigin
ltac:(intros b len[I|I];[left;left;now left|now right])M AtAfter Layout0 InAfter AfterHead(or_introl(or_introl(or_introl(or_intror(conj eq_refl eq_refl)))))
(or_intror(conj eq_refl eq_refl))PlBs ltac:(pose proof(proj2 Journal)as(_&_&_&BoundTx&_);lia)Scan0 Current
(proj2 Journal)Before(fun p z R=>JournalAt p z(Yn _ _ _ _ _ _ Visit R)) (Yit0 s en after bs tx msg fence first packet stop stop owns Tables Cold Heap HF))as Joint.
destruct(split_authorization_loop start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more after frame
BSKey KeyLog ltac:(pose proof(proj2 Journal)as(_&LB&BA&AT&_);lia)Joint)as(Loop&ReplayLoop).
pose proof(dispatch_from_cache_loop start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more after frame
M AtAfter(proj1 Layout0)InAfter AfterHead Handles(or_introl(or_introl(or_introl(or_intror(conj eq_refl eq_refl)))))
(or_intror(conj eq_refl eq_refl))PlBs ltac:(pose proof(proj2 Journal)as(_&_&_&BoundTx&_);lia)Loop)as Dispatch.
pose proof(initialized_dispatch_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more input ctxt s0 k after last frame
D eq_refl U P NibOrder Sponge PlBs KeyBo ltac:(lia) (system_builder_storage_key_bound _ _ _ _ _ _ Geom)
(system_builder_buffer_order _ _ _ _ _ _ Geom) (system_builder_buffer_bound _ _ _ _ _ _ Geom)FloorBound
AfterOrigin AtAfter Layout0(fun b len I=>or_introl(or_introl(or_introl I)))
(or_introl(or_introl(or_intror(conj eq_refl eq_refl)))) (or_intror(conj eq_refl eq_refl))
(path_mapped _ _ _ _ M AtAfter)(proj1 Layout0)Link Handles InAfter AfterHead Limit Exec T
(or_introl(or_introl(or_introl(or_intror(conj eq_refl eq_refl))))) (conj Scan0(conj(conj Cold0 Current)Fields))Dispatch)as Depth.
 
pose proof(Qcka.dispatch_loop_from_writers start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more input ctxt s0 k after frame
D eq_refl U P NibOrder DigBefore Sponge(or_introl(or_introl(or_introl(Yka _ _ _ _ _ _ _ _ _ _ _))))
ltac:(lia)ltac:(lia)FloorBound KeyBo(system_builder_storage_key_bound _ _ _ _ _ _ Geom)ArrTx AfterOrigin
ltac:(intros b len[I|I];[left;left;now left|now right])M AtAfter Layout0 InAfter AfterHead(or_introl(or_introl(or_introl(or_intror(conj eq_refl eq_refl)))))
(or_intror(conj eq_refl eq_refl))PlBs ltac:(pose proof(proj2 Journal)as(_&_&_&BoundTx&_);lia)Scan0(YjKK _ _ _ _ _ _ _ _ _ Current)
(proj2 Journal)Before(fun p z R=>JournalAt p z(Yn _ _ _ _ _ _ Visit R)) (Yit0 s en after bs tx msg fence first packet stop stop owns Tables Cold Heap HF))as Joint0.
destruct(Qcka.split_authorization_loop start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more after frame
BSKey KeyLog ltac:(pose proof(proj2 Journal)as(_&LB&BA&AT&_);lia)Joint0)as(Loop0&_).
pose proof(QckU.dispatch_from_cache_loop start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more after frame
M AtAfter(proj1 Layout0)InAfter AfterHead Handles(or_introl(or_introl(or_introl(or_intror(conj eq_refl eq_refl)))))
(or_intror(conj eq_refl eq_refl))PlBs ltac:(pose proof(proj2 Journal)as(_&_&_&BoundTx&_);lia)Loop0)as Dispatch0.
pose proof(Qcje.initialized_dispatch_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more input ctxt s0 k after last frame
D eq_refl U P NibOrder Sponge PlBs KeyBo ltac:(lia) (system_builder_storage_key_bound _ _ _ _ _ _ Geom)
(system_builder_buffer_order _ _ _ _ _ _ Geom) (system_builder_buffer_bound _ _ _ _ _ _ Geom)FloorBound
AfterOrigin AtAfter Layout0(fun b len I=>or_introl(or_introl(or_introl I)))
(or_introl(or_introl(or_intror(conj eq_refl eq_refl)))) (or_intror(conj eq_refl eq_refl))
(path_mapped _ _ _ _ M AtAfter)(proj1 Layout0)Link Handles InAfter AfterHead Limit Exec T
(or_introl(or_introl(or_introl(or_intror(conj eq_refl eq_refl))))) (conj Scan0(conj(conj Cold0(YjKK _ _ _ _ _ _ _ _ _ Current))Fields))Dispatch0)as Depth0.
assert(InitialStorage:Yo3 after tx fence).
{ refine(Yist s en after bs tx fence packet stop stop Cold Storage _ Heap HF).
pose proof Tables as(h0&_&_&_&Ph&_&_&_&_&Fm&Mf&End0&_).
pose proof(eq_trans(eq_sym Ph)(table_heap_before _ _ _ _ Heap))as E0;injection E0 as ->;lia. }
assert(FeeAfter:Yeg tx log after).
{ destruct Owned as(world&item&_&_&_&_&G).
pose proof(Yisz site en bs tx log msg fence first packet stop _ G SiteFrame ltac:(lia)Count
(conj(Yce s site eq_refl(proj1 FeeStart))(YBr s site tx log eq_refl(proj2 FeeStart))))as FeeEn.
refine(Yisz en after bs tx log msg fence first stop stop more(proj1 Init)HF ltac:(lia)_ FeeEn).
apply OpenKeys;unfold Y3k;cbn;tauto. }
pose proof(Sites FeeAfter InitialStorage Depth0)as Drive.
pose proof(delegation_from_journal_loop start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more after frame
M AtAfter(proj1 Layout0)InAfter AfterHead Handles(or_introl(or_introl(or_introl(or_intror(conj eq_refl eq_refl)))))
(or_intror(conj eq_refl eq_refl))ltac:(lia)ReplayLoop)as Replay.
assert(Plain:forall x,QcvW.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more start x ->
Qr0.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more start x)
by(intros x(A&B&C);exact(conj A(conj B(YjKK _ _ _ _ _ _ _ _ _ C)))).
assert(Children:child_cache_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more after last frame).
{ split;[exact Depth|split].
1:{ refine(prepared_from_replay input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more after last frame
D M U P Seeds DigBefore NibOrder Sponge PlBs KeyLog(proj2 Journal)
(fun p st Hit=>JournalAt p st(Yn _ _ _ _ _ _ Visit Hit))AfterOrigin AtAfter Before _
(fun post AtP RunP ActP LP RdP head finish out VH DB DC LH=>Drive post AtP RunP ActP(Plain _ LP)RdP head finish out VH DB DC(Plain _ LH))).
intros b len[Region|Packet];[left;left;left;exact Region|right;exact Packet]. }
intros handler done To Eval TimeH MsgH EvH Saved Changed Nonempty RegH.
intros depth finish v Hit Same Md Active Rec Cells Data DepthBody DepthCut DepthFr Order.
pose proof(proj2 Journal)as(_&LogEnd&BoEnd&ArrEnd&_).
destruct(depth_replay start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more frame more
ltac:(lia)after depth finish handler v(proj1 Reg)FeeAfter InitialStorage Hit Same Md Active Rec Cells Data
(or_introl(or_introl(or_introl(or_intror(conj eq_refl eq_refl)))))DepthBody DepthCut DepthFr
(journal_helpers start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more input ctxt s0 k after depth frame
D eq_refl AtAfter AfterOrigin ltac:(intros b len[I|I];[left;left;now left|now right])
(system_builder_storage_key_bound _ _ _ _ _ _ Geom)ArrTx U P ltac:(lia)FloorBound
(system_builder_buffer_order _ _ _ _ _ _ Geom) (system_builder_buffer_bound _ _ _ _ _ _ Geom)
Layout0(proj1(proj2 Layout0))Md Hit Same BSKey KeyLog ltac:(lia)
(or_introl(or_introl(or_introl(or_intror(conj eq_refl eq_refl)))))Order Depth Replay Nonempty))as((Links&Owner) &StH).
pose proof(Yisq handler bs arr tx log Owner)as Clear.
assert(ActiveH:Yam handler bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(Yd0 handler bs tx msg fence first more _
(fun b len I=>or_introl(or_introl(or_introl I))) (proj1(proj1 RegH))). }
destruct(Yisr handler bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
ActiveH ltac:(lia)ltac:(lia) (JournalAt _ _(Yn _ _ _ _ _ _ Visit To))StH Owner)as(address&LiveH).
destruct Saved as(bank&Bank&_).
exact(replay_handler_cache start handler done frame msg bank _ bs pl rows n bo arr tx log buf address fence first floor packet
(path_mapped _ _ _ _(path_mapped _ _ _ _ M AtAfter)To) (proj1 Layout0)EvH MsgH Bank Links(proj2 Journal)
LiveH Clear Eval(proj2(proj2 RegH))). }
refine(child_cache_return start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more input ctxt s0 k after last frame D eq_refl U P Seeds(proj2 Journal)AfterOrigin(fun z R=>JournalAt _ z(Yn _ _ _ _ _ _ Visit R))AtAfter Layout0 Link
(path_mapped _ _ _ _ M AtAfter)Named(proj1(proj2 Layout0))Exec T
(or_intror(conj eq_refl eq_refl))Before(conj Reg(conj Cold0 Current))Fields(or_introl(or_introl(or_introl(or_intror(conj eq_refl eq_refl)))))Scan0 _(system_builder_storage_key_bound _ _ _ _ _ _ Geom)
(system_builder_buffer_order _ _ _ _ _ _ Geom) (system_builder_buffer_bound _ _ _ _ _ _ Geom)Children).
intros b len[I|I];[left;left;now left|now right].
Qed.

End ClearArea.
End Qcxf.

Module Qcxg.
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
Import QaA Qar QY QU QdC QbG Qjd QRk Qaj QQ QdN QMD Qmb QSz Qbv Qxr QPQ QSl QQs Qab Qai QJ QQn QGP QXs QRE QIq QgE Qh4 QcW Qa7 QN QG Qaz Qad QiK QE5 QsI.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QWs QiD Qah Qa9 Qgx QeE QFP QaR.

Import alignment.

Import HostMemory.
Import QWJ QeW Qzk QBP Qn7 QSY Qan Q3X QcvU Qcxf.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section ClearArea.
Context {ClearZone:clear_area}.

 
Theorem YjKN input ctxt s0 k lower bo arr pl rows n bs ws en site ls ret val:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
w2n(YE bs)<=w2n bo ->w2n bo<=w2n arr ->
w2n YG<=w2n bs ->YLf start site(lower+1)bs ->
Y32 site ->Yil5 start en site bo arr pl rows n bs ws ->
YjKM start lower bo arr pl rows n bs ws site ls ret val ->
reached QG.entry_call start YcS site ->
QJ.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]Ybf ls One ->
let entry:=set_locals ls(dec_clock site)in evaluate(Ybf,entry)=(Some(panSem.Return val),ret) ->
lower<=clock ret ->YdV start site bs arr ->
(forall tx,FLOOKUP(globals site)(strlit "ts")=Some(ValWord tx) ->YjKJ tx site) ->
exists tx msg fence first packet,FLOOKUP(globals site)(strlit "ts")=Some(ValWord tx) /\Ya entry(strlit "msg")msg/\val=ValWord packet/\
process_cache_exit start ret bs arr tx msg fence first packet.
Proof.
intros D start U P KeyLo Arr Front Packet Reserve(Inv&Env&_)Children At Enter entry Run Cut Cache Ready.
destruct Env as
((tx&log&buf&dir&floor&fence&e&ToE&ToSite&Fence&J&B&Buf&Floor&Group&Scan&Seed&Install&
msg&first&Named&Warm&Regular&SenderRegion&Empty&ptr&Target&Dest&Safe) &Position).
set(base:=YMY(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)(YE bs)arr).
destruct(Install msg first Warm)as(Tables&Cold&Storage0).
pose proof(Yhrm site bs tx msg fence first _ _ bo arr KeyLo Arr Tables)as Small.
assert(Low:ptr=n2w 0 \/sourceBase<=w2n ptr)by(destruct Safe as[Z|[L H]];auto).
assert(Fields:Yhrk site bo arr pl rows n bs ws msg ptr tx log buf dir floor fence first)
by(exact(conj Named(conj Target(conj Low(conj J(conj B(conj Buf(conj Floor(conj Small Scan))))))))).
pose proof(Yhrl input ctxt s0 k lower bo arr pl rows n bs ws site ls ret val
msg ptr tx log buf dir floor fence first D U P At Enter Run Cut Inv Fields)as Layout.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
destruct Reserve as(bs0&tx0&msg0&f0&ft0&key&Bs0&Ts0&Msg0&Sender&SendCell&Reg).
pose proof Tables as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&Ts&_).
rewrite Bs in Bs0;injection Bs0 as<-;rewrite Ts in Ts0;injection Ts0 as<-.
unfold Ya in Msg0,Named;rewrite Named in Msg0;injection Msg0 as<-.
set(owns:=YilZ base key).
assert(Full:YaU site bs tx msg fence first owns)
by exact(YilY site bs tx msg fence first f0 ft0 base key Tables Reg).
pose proof(Yers entry bo arr pl rows n bs ws msg ptr tx log buf dir floor fence first
(YeaQ _ _ _ _ _ _ _ site entry(path_mapped _ _ _ _ M At)eq_refl Inv)Layout)as Journal.
destruct Packet as(env&pl0&rs0&n0&bo0&arr0&tx0&log0&buf0&Route&T0&J0&Earlier).
rewrite Ts in T0;injection T0 as<-.
pose proof(proj1(proj1 Journal))as Jsite.
change(FLOOKUP(globals site)(strlit "journal")=Some(ValWord log))in Jsite.
rewrite Jsite in J0;injection J0 as<-.
pose proof(YiLj start site env(lower+1)bs pl rows n bo arr tx log buf msg fence first owns
pl0 rs0 n0 bo0 arr0 buf0 M Route Front Full(fun b len R=>or_introl(or_introl R))Warm Earlier)as Owned.
destruct(Children key msg ptr tx log buf dir floor fence first Sender SendCell(proj1 Reg)At Enter Run Cut Layout
Journal Full Cold Storage0 Position Seed Warm SenderRegion Empty Dest Safe Owned Cache(Ready tx Ts))as(packet& -> &Exit).
exists tx,msg,fence,first,packet;exact(conj Ts(conj(proj1 Layout)(conj eq_refl Exit))).
Qed.
End ClearArea.
End Qcxg.

Module Qcxh.
 
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QEU QEY Qsd Qsr Qd7 Qdf Qez Qe9 QnR Qgg Qf7 QcB Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qad QbA Qbb Qbt Qcj QcF Qbs QaW QaQ Qcl Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qae Qab Qcw QaO.
Open Scope N_scope.
Local Opaque guestAst Yi.

Import extra.
Import panLang.
Import QGJ Qs7 Qqd Qfd Qbp QDG Qau QT QgB QaB QbV QbL.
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
Import Qdf QbR Qzz Qje Qem QmQ QdV Qj5 QiC QQ Qaq Qas Qad Qa5 QfT Qtc Qez Qcc QjY QdS Qc1 QJ Qaf QG Qab Qai Qaa Qah Qic Qb1 Qar QZ Qac QN QT Qae QwD QnQ QyQ.
Open Scope N_scope.


Import QcT5 QwD QlG Q27 Q6w QGJ Qs7 QCQ QnS QEU QmQ Qkp QPn QgE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qek QBV Qb2 QcE2 QgO QaC.
 
Class ReadZone:Type:=read_zone:word 64->N->Prop.
Section Zone.
Context {zone:ReadZone}.
Definition withdrawal_scan_catalog {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:=
YnX s bs pl rows n bo arr tx log buf cell directory floor zone.

Lemma YjKO {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
Qez.withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor.
Proof. exact(Yhau s bs pl rows n bo arr tx log buf cell directory floor zone). Qed.

Lemma withdrawal_scan_catalog_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:
Yl t=Yl s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor.
Proof. exact(YWP s t bs pl rows n bo arr tx log buf cell directory floor zone). Qed.

 
Lemma YjKP {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor hp top(lo:N):
mapped s ->YaZ s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
Qez.withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor ->
Yo s hp ->Yo t top ->w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->
lo<=floor ->(lo<=w2n bs \/lo<=w2n arr+128) ->
(forall a,lo<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
(forall k,List.In k[strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros M Group(h&ps&rs&zs&Dir&Snap&Ix&Floor&Bound&Regions&Reads)Scan H T Grow Dom Byte LoF LoA Keep Names.
pose proof(eq_trans(eq_sym(proj1 Dir))H)as E;injection E as ->.
assert(Pieces:forall b len,Yeo s hp directory ps rs zs b len ->
forall a,YB b len a ->memory t a=memory s a).
{ intros b len Piece a[Lo Hi].
pose proof(YuU s hp directory ps rs zs floor
(proj2(proj2(proj2(proj2(proj2 Dir)))))Floor b len Piece).
pose proof(Ync s hp directory ps rs zs Dir b len Piece);apply Keep;lia. }
pose proof(Ypj s t hp top directory ps ps rs zs Dir M Dom Byte T
Grow(or_introl eq_refl) (Names _(or_introl eq_refl))Pieces)as DirT.
destruct Snap as(os&fs&Block&Tx&Full&_).
destruct(Ix hp os fs H Block Tx Full)as(index&Global&_&Low&Ready&Apart&_).
apply(history_scan_region t bs pl rows n bo arr tx log buf cell directory floor zone Scan).
exists top,ps,rs,zs;split;[exact DirT|].
apply(Yhat s t hp top directory ps ps rs zs zone index Dir Reads Pieces Global
(Names _(or_intror(or_introl eq_refl)))Ready).
destruct Ready as(Base&Width&Wide&Content);split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(YfF s t hp top _ _ _(table_lanes index)_ Content Grow Width eq_refl Dom Byte).
intros b len a Seg[Lo End];pose proof(Yda s hp index b len(conj Base(conj Width(conj Wide Content)))Seg)as(Sl&Sh).
assert(Prefix:YU(n2w 88)(w2n bs+80-88)b len)by(apply Apart;[left;split;reflexivity|exact Seg]).
unfold YU in Prefix;change(w2n(n2w 88:word 64))with 88 in Prefix;unfold sourceBase in Base.
apply Keep;[|lia];destruct LoA as[LoB|LoB];[destruct Prefix;lia|lia].
Qed.

Theorem active_catalog_older_frame {F}(s t:state 64 F)hp top bs pl rows n bo arr tx log buf cell directory floor:
let builder:=BuilderKeyBuffer buf in
mapped s ->YaZ s bs pl rows n bo arr tx log builder ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
Yo s hp ->Yo t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yz ->
memaddrs t=memaddrs s ->be t=be s ->older_words s t hp ->
(forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
YaZ t bs pl rows n bo arr tx log builder/\
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
cbv zeta;intros;eapply YiNg;eassumption.
Qed.

Lemma scan_catalog_above_block {F}(en last:state 64 F)bs pl rows n bo arr tx log buf cell directory floor hp top:
let builder:=BuilderKeyBuffer buf in
mapped en ->YaZ en bs pl rows n bo arr tx log builder ->
withdrawal_scan_catalog en bs pl rows n bo arr tx log buf cell directory floor ->
w2n bs<=floor ->Yo en hp ->Yo last top ->aligned 3 top ->
w2n hp<=w2n top<=w2n Yz ->memaddrs last=memaddrs en ->be last=be en ->
(forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x) ->
(forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->
FLOOKUP(globals last)k=FLOOKUP(globals en)k) ->
withdrawal_scan_catalog last bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros builder M Group C Below H T A Span Dom Byte Keep Names.
refine(YjKP en last bs pl rows n bo arr tx log buf cell directory floor hp top(w2n bs)M Group C
(Q27.scan_catalog_above_block en last bs pl rows n bo arr tx log buf cell directory floor hp top M Group(YjKO _ _ _ _ _ _ _ _ _ _ _ _ _ C)Below H T A Span Dom Byte Keep Names)
H T(proj1 Span)Dom Byte Below(or_introl(N.le_refl _))Keep _).
intros k I;apply Names;destruct I as[<-|[<-|[]]];cbn;tauto.
Qed.

Theorem descriptor_gap_scan_layout {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:
let builder:=BuilderKeyBuffer buf in
mapped s ->YaZ s bs pl rows n bo arr tx log builder ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
YGq s bs pl rows n bo arr tx log builder ->
w2n bs+80<=w2n bo ->w2n arr<=w2n tx ->w2n arr<=floor ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,(w2n a<w2n bo+88 \/w2n arr<=w2n a) ->memory t a=memory s a) ->
YaZ t bs pl rows n bo arr tx log builder/\
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor/\
YGq t bs pl rows n bo arr tx log builder/\
forall extra,Ycx bs pl rows n bo arr tx log buf extra s ->Ycx bs pl rows n bo arr tx log buf extra t.
Proof.
intros builder M Group C Gap Before After FloorHi Gl Dom Byte Keep.
destruct(Q6w.descriptor_gap_scan_layout s t bs pl rows n bo arr tx log buf cell directory floor
M Group(YjKO _ _ _ _ _ _ _ _ _ _ _ _ _ C)Gap Before After FloorHi Gl Dom Byte Keep)as(G&Scan&Rest).
split;[exact G|split;[|exact Rest]].
pose proof C as(hp&ps&rs&zs&Dir&_).
refine(YjKP s t bs pl rows n bo arr tx log buf cell directory floor hp hp(w2n arr)M Group C Scan(proj1 Dir)_(N.le_refl _)Dom Byte
FloorHi(or_intror(N.le_add_r _ _)) (fun a A _=>Keep a(or_intror A)) (fun k _=>f_equal(fun g=>FLOOKUP g k)Gl)).
unfold Yo;rewrite Gl;exact(proj1 Dir).
Qed.

Theorem YjKQ input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell directory floor area nib rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->
FLOOKUP(globals en)YaH=Some(ValWord nib) ->w2n nib+64<=w2n bs ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
YaZ en bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
w2n YG<=w2n bs ->w2n nib+64<=floor ->w2n YG<=floor ->
YnX en bs pl rows n bo arr tx log buf cell directory floor area ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
YnX last bs pl rows n bo arr tx log buf cell directory floor area.
Proof.
intros D start At Nib Nlo U P G Front Floor FloorS C Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
pose proof(YP _ _(proj1 M)_ _ At)as Code.
destruct C as(hp&parts&records&zones&Dir&Snap&Ix&Address&Bound&Regions&Reads).
pose proof G as(h&old&fresh&Ptr&_&Hi&_).
unfold Yo in Ptr;rewrite(proj1 Dir)in Ptr;injection Ptr as<-.
assert(Geo:forall b len,Yeo en hp directory parts records zones b len ->
w2n nib+64<=w2n b/\w2n YG<=w2n b).
{ intros b len Piece.
pose proof(YuU en hp directory parts records zones floor
(proj2(proj2(proj2(proj2(proj2 Dir)))))Address b len Piece);lia. }
destruct(YeF3 input ctxt s0 k en last lower hp directory parts records zones bs pl rows n bo arr tx log
(BuilderKeyBuffer buf)nib rv D At Nib Nlo U P G Front Dir Snap Geo Run Time)
as(top&Span&Final&Snapshot&_).
pose proof(YeF6 input ctxt s0 k en last lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)
nib rv buf parts records zones D At Nib Nlo U P G Ix Front Run Time)as Index.
assert(Keep:forall a,w2n nib+64<=w2n a ->w2n YG<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory en a).
{ intros a A B Top;apply(YjQ en last a rv Code);[|exact Run].
exact(initialized_witness_word input ctxt s0 k en last hp nib a lower rv D At(proj1 Dir)Hi Top Nib A B U P Run Time). }
assert(DirKeep:forall b len,Yeo en hp directory parts records zones b len ->
forall a,YB b len a ->memory last a=memory en a).
{ intros b len Piece a(Lo&End).
destruct(Geo b len Piece)as(Nibble&Sponge).
pose proof(Ync en hp directory parts records zones Dir b len Piece)as(_&_&Cap).
apply Keep;lia. }
exists top,parts,records,zones;split;[exact Final|split;[exact Snapshot|split;[exact Index|]]].
split;[exact Address|split;[lia|split;[exact Regions|]]].
destruct Snap as(os&fs&Bs&Tx&Group&_).
destruct(Ix hp os fs(proj1 Dir)Bs Tx Group)as(item&Name&_&_&Ready&Apart&_).
assert(SameName:FLOOKUP(globals last)(Yag false)=FLOOKUP(globals en)(Yag false)).
{ exact(Yap _ _(proj1 witness_preserves_index)(after_block_read,en)Code
(proj2 witness_preserves_index)_ _ Run). }
apply(Yhat en last hp top directory parts parts records zones area item
Dir Reads DirKeep Name SameName Ready).
pose proof Ready as(Base&Width&Wide&Content).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(YfF en last hp top _ _ _(table_lanes item)_ Content Span Width eq_refl Domain Byte).
intros b len a Seg(Lo&End).
pose proof(Yha _ _ _ _ _ _ Content Base Wide b len Seg)as(Begin&_&Cap).
pose proof(Apart(n2w 88)(w2n bs+80-88)b len(or_introl(conj eq_refl eq_refl))Seg)as Away.
unfold YU in Away;change(w2n(n2w 88:word 64))with 88 in Away.
destruct Away;apply Keep;unfold sourceBase in Base;lia.
Qed.

Theorem ordinary_account_witness input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell directory floor
(extra:word 64->N->Prop)nib rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaH=Some(ValWord nib) ->
w2n nib+64<=w2n bs ->w2n YG<=w2n bs ->
w2n nib+64<=floor ->w2n YG<=floor ->
(forall b len,extra b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b) ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ycx bs pl rows n bo arr tx log buf extra en ->
withdrawal_scan_catalog en bs pl rows n bo arr tx log buf cell directory floor ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
Ycx bs pl rows n bo arr tx log buf extra last/\
withdrawal_scan_catalog last bs pl rows n bo arr tx log buf cell directory floor/\
forall b len a,extra b len ->YB b len a ->memory last a=memory en a.
Proof.
intros D start At Nib NB SB NF SF EF U P L C Run Cut.
destruct(QGJ.ordinary_account_witness input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell directory floor extra nib rv
D At Nib NB SB NF SF EF U P L(YjKO _ _ _ _ _ _ _ _ _ _ _ _ _ C)Run Cut)as(Lt&_&Words).
split;[exact Lt|split;[|exact Words]].
exact(YjKQ input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell directory floor zone nib rv D At Nib NB U P(proj1 L)SB NF SF C Run Cut).
Qed.

Theorem withdrawal_catalog_owned_record_set {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor
(in_block:bool)row tab key value ret(external:word 64->N->Prop):
let builder:=BuilderKeyBuffer buf in
let owns:=Ydi(Ybq bs pl rows n log bo arr builder tx)tx in
YaZ s bs pl rows n bo arr tx log builder ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
List.In row(if in_block then block_rows++[YaF]else tx_rows) ->
Yj s(if in_block then bs else tx)(record_offset row)=Word tab ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall h old fresh,List.Forall2(YaR s bs)(block_rows++[YaF])old ->List.Forall2(YaR s tx)tx_rows fresh ->YdP s h owns(old++fresh) ->
forall a,Ycy key(record_key_size row)a ->exists b len,(owns b len \/external b len \/exists q,List.In q(old++fresh) /\Yx q<>tab/\YZ q b len) /\YB b len a) ->
(forall hp,Yo s hp ->forall b len,external b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->
(forall h old fresh,Yo s h ->List.Forall2(YaR s bs)(block_rows++[YaF])old ->
List.Forall2(YaR s tx)tx_rows fresh ->YdP s h owns(old++fresh) ->
forall item,List.In item(old++fresh) ->Yav external item) ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor/\
(forall b len a,external b len ->YB b len a ->memory t a=memory s a).
Proof.
intros builder owns Group Catalog Cell Buf Code Member Slot M T K V Fit Query ExtBounds ExtApart Run.
exact(YiNh s t bs pl rows n bo arr tx log buf cell directory floor
in_block row tab key value ret external zone Group Catalog Cell Buf Code Member Slot M T K V Fit Query ExtBounds ExtApart Run).
Qed.
Theorem ordinary_journal_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log hp next buf cell directory floor extra:
let builder:=BuilderKeyBuffer buf in
mapped s ->Ycx bs pl rows n bo arr tx log buf extra s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
Yo s hp ->Yo t next ->aligned 3 next ->w2n hp<=w2n next<=w2n Yz ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->
memaddrs t=memaddrs s ->be t=be s ->Yxi s t hp log ->
(forall nm,List.In nm[strlit "bs";strlit "ts";Yag false;strlit "bal_accounts"] ->
FLOOKUP(globals t)nm=FLOOKUP(globals s)nm) ->
Ycx bs pl rows n bo arr tx log buf extra t/\
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros builder M L C H Ht Align Span Before Past Aft Fl D B W Names.
destruct(QcE2.ordinary_journal_frame s t bs pl rows n bo arr tx log hp next buf cell directory floor extra
M L(YjKO _ _ _ _ _ _ _ _ _ _ _ _ _ C)H Ht Align Span Before Past Aft Fl D B W Names)as(Lt&Scan).
split;[exact Lt|].
refine(YjKP s t bs pl rows n bo arr tx log buf cell directory floor hp next(w2n arr+128)M(proj1 L)C Scan H Ht(proj1 Span)D B
Fl(or_intror(N.le_refl _))_ _).
- intros a A Top;apply W;[exact Top|lia].
- intros k[<-|[<-|[]]];apply Names;cbn;tauto.
Qed.

End Zone.
End Qcxh.

Module Qcxi.
 
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QEU QEY Qsd Qsr Qd7 Qdf Qez Qe9 QnR Qgg Qf7 QcB Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qad QbA Qbb Qbt Qcj QcF Qbs QaW QaQ Qcl Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qae Qab Qcw QaO.
Import panLang.
Import QGJ Q26 Q5I Qu2 QSr Q3R QdJ Qau Q27 Q33 QgK Qbh Qb2 QT QaM QQK Qag.
Import Q3S Qpl Q5Y Q4V QNy QaN Qmo Qn1 Qav QbR Qs7 Qaw ProtectedGlobal Qa3 Qam QB4 QbC.
Import Q6w QPk Q6v Q4j Qri QBL QPn QgE Qwl QaG QmY QFz Qka Qch QcP QwD QcT5 Q66 Qcxh.
 
Section Zone.
Context {read_zone:ReadZone}.
Open Scope N_scope.

Local Opaque guestAst Yi.

Local Abbreviation mark:=(Yfe "sender").

Theorem descriptor_path_to_sender_layout {F}(start st alloc pub:state 64 F)count txs bs pl rows n bo arr tx log buf cell directory floor:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Y8T st ->
caller_path mark YCR alloc Y8T st ->
reached QG.entry_call start YtC pub ->Ya pub(strlit "ntx")count ->
w2n bo+88<=w2n txs ->w2n txs+w2n count*16+16<=w2n arr ->
FLOOKUP(globals st)(strlit "bo")=Some(ValWord bo) ->memaddrs st(bo+n2w 24)%w ->Yj st bo 24=Word txs ->
w2n bs+80<=w2n bo ->w2n arr<=w2n tx ->w2n arr<=floor ->
YGq st bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
YaZ st bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_scan_catalog st bs pl rows n bo arr tx log buf cell directory floor ->
YaZ alloc bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_scan_catalog alloc bs pl rows n bo arr tx log buf cell directory floor/\
(forall a,(w2n a<w2n bo+88 \/w2n arr<=w2n a) ->memory alloc a=memory st a) /\
forall extra,Ycx bs pl rows n bo arr tx log buf extra st ->Ycx bs pl rows n bo arr tx log buf extra alloc.
Proof.
intros M B At Path Pub Count Lo Hi Bo Dom Slot Bs Tx Floor Gap Group C.
change Y8T with(Seq(YYN false)(Seq(YYN true)Yte))in Path.
destruct(YejH _ _ _ _ _ _ Path eq_refl)as(mid&First&Rest).
destruct(YejH _ _ _ _ _ _ Rest eq_refl)as(v&Second&Tail).
assert(Root:reached QG.entry_call start(YYN false)st)
by(eapply reached_child;[exact At|apply seq_left_run]).
destruct(YejP false start st pub count M Pub Count Root)as(j&Index&J).
destruct(proj2(YeUO start st M B At))as(bytes&len&Enc).
assert(L:w2n(Yoc txs(n2w j))=w2n txs+j*16)
by(rewrite(proj1(Yzs txs j 8));apply Yq;pose proof(w2n_lt arr);lia).
assert(H:w2n(Yoc txs(n2w j)+n2w 8)%w=w2n txs+(j*16+8))
by(rewrite(proj2(Yzs txs j 8));apply Yq;pose proof(w2n_lt arr);lia).
assert(Ne:(bo+n2w 24)%w<>Yoc txs(n2w j)).
{ intro E;apply(f_equal w2n)in E;rewrite Yq in E by(pose proof(w2n_lt txs);lia);lia.
}
destruct(YcjA st mid v bo txs j bytes len Bo Dom Slot Index Ne Enc First Second)as(Gv&Dv&Bv&Keep).
assert(AtV:reached QG.entry_call start Yte v).
{ eapply reached_child;[eapply reached_child;[exact At|apply seq_right_run;exact First]|apply seq_right_run;exact Second].
}
pose proof(cut_path_reaches _ _ _ _ _ Tail)as Reach.
pose proof(Yn _ _ _ _ _ _ AtV Reach)as AtA.
pose proof(path_mapped _ _ _ _ M AtV)as Mv.
pose proof(path_mapped _ _ _ _ M AtA)as Ma.
pose proof(Y6A _ _ _ _ _ Tail chain_id_prefix_read_only(proj1 Mv))as Data.
assert(Frame:forall a,(w2n a<w2n bo+88 \/w2n arr<=w2n a) ->memory alloc a=memory st a).
{ intros a Region;rewrite(f_equal fst Data:memory alloc=memory v);apply Keep;intro Eq;subst a;lia.
}
destruct(descriptor_gap_scan_layout st alloc bs pl rows n bo arr tx log buf cell directory floor(path_mapped _ _ _ _ M At)
Group C Gap Bs Tx Floor(eq_trans(f_equal snd Data)Gv)
ltac:(rewrite(proj2 Ma),<-(proj2 Mv);exact Dv)
ltac:(rewrite(Qbh.reached_byte_order _ _ _ _ AtA),<-(Qbh.reached_byte_order _ _ _ _ AtV);exact Bv)
Frame)as(Ga&Ca&_&Regions).
exact(conj Ga(conj Ca(conj Frame Regions))).
Qed.



End Zone.
End Qcxi.

Module Qcxj.
 
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QEU QEY Qsd Qsr Qd7 Qdf Qez Qe9 QnR Qgg Qf7 QcB Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qad QbA Qbb Qbt Qcj QcF Qbs QaW QaQ Qcl Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qae Qab Qcw QaO.
Import panLang.
Import QGJ Q26 Q5I Qu2 QSr Q3R QdJ Qau Q27 Q33 QgK Qbh Qb2 QT QaM QQK Qag.
Import Q3S Qpl Q5Y Q4V QNy QaN Qmo Qn1 Qav QbR Qs7 Qaw ProtectedGlobal Qa3 Qam QB4 QbC.
Import QwD QcT5 Q67 Qcxh.
 
Section Zone.
Context {read_zone:ReadZone}.
Open Scope N_scope.

Local Opaque guestAst Yi.

Local Abbreviation body:=(Yde false).

Local Abbreviation mark:=(Yfe "sender").

Local Abbreviation encoder:=(Yh guestFn_encode_transaction).

Local Example encode_keeps_globals:forallb(fun key=>call_global_check key(preserves_key key 24)encoder)YejX=true.
Proof.
vm_compute;reflexivity.
Qed.

Local Example encode_decl:FLOOKUP Yi(strlit "encode_transaction")=
Some([(strlit "tx",One)],(encoder,Comb[One;One])).
Proof.
vm_compute;reflexivity.
Qed.

Theorem ordinary_encoder_to_descriptors {F}(start m alloc:state 64 F)lower:
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->
YC QG.entry_call start lower ->reached QG.entry_call start body m ->
lower<=clock m ->caller_path mark YCR alloc body m ->
exists st,caller_path mark YCR alloc Y8T st/\
reached QG.entry_call start Y8T st/\
mapped st/\ FLOOKUP(globals st)(strlit "bo")=FLOOKUP(globals m)(strlit "bo") /\
forall hp,Yo m hp ->
(forall a,w2n a+8<=w2n hp ->memory st a=memory m a) /\
forall bs pl rows n bo arr tx log buf cell directory floor,
YaZ m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_scan_catalog m bs pl rows n bo arr tx log buf cell directory floor ->
YaZ st bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_scan_catalog st bs pl rows n bo arr tx log buf cell directory floor/\
forall extra,Ycx bs pl rows n bo arr tx log buf extra m ->Ycx bs pl rows n bo arr tx log buf extra st.
Proof.
intros M B U P At Cut Path.
change body with(Seq YbDp YbDq)in Path.
destruct(YejH _ _ _ _ _ _ Path eq_refl)as(enc&Index&Tail).
change YbDq with(DecCall(strlit "enc")(Comb[One;One])(strlit "encode_transaction")
[Var Local(strlit "tx")]Y8T)in Tail.
destruct(YO7 mark YCR alloc enc(strlit "enc")(Comb[One;One])(strlit "encode_transaction")[Var Local(strlit "tx")]Y8T eq_refl Tail)as(pc&ls&rt&v&last&Enter&Run&Edge&Way).
pose proof(path_mapped _ _ _ _ M At)as Mm.
pose proof(YQ _ _ _ _ Index Mm)as Me.
destruct Enter as(vs&Args&Look&Tick);rewrite(Yai _ _ _ _ _ _ _ _ _(proj1 Me)encode_decl Look)in Run.
set(st:=set_var(strlit "enc")v(set_locals(locals enc)last)).
assert(Names:forall key,List.In key YejX ->FLOOKUP(globals st)key=FLOOKUP(globals m)key).
{ intros key In;pose proof encode_keeps_globals as All;rewrite forallb_forall in All.
change(FLOOKUP(globals last)key=FLOOKUP(globals m)key).
rewrite(YbG key _(Ybx key 24)encoder(All key In)
(set_locals ls(dec_clock enc))last _(proj1 Me)Run).
apply(proj2(YejQ m enc Index));destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];discriminate.
}
exists st;split;[exact Way|split].
- eapply reached_child;[eapply reached_child;[exact At|apply seq_right_run;exact Index]|exact Edge].
- split;[exact(YQ _ _ _ _ Run Me)|split;[apply Names;cbn[YejX List.In];tauto|]].
intros hp Hp.
destruct(YeaH start m lower M B U P At Cut)as(h&fp&sp&Ap&O).
pose proof(proj1 Ap)as H;unfold Yo in Hp;rewrite Hp in H;injection H as<-.
destruct(YejQ m enc Index)as(Mem&Gl).
assert(Ae:YaL enc hp fp sp).
{ destruct Ap as(A&Fp&Sp);unfold YaL;rewrite !Gl by discriminate;auto.
}
destruct(Ycj5(set_locals ls(dec_clock enc))last hp fp sp v Me Ae O Run)as(top&Post&Ord&Grow&Low).
assert(Keep:forall a,w2n a+8<=w2n hp ->memory st a=memory m a).
{ intros a End;change(memory last a=memory m a);rewrite(Low a End);exact(f_equal(fun x=>x a)Mem).
}
split;[exact Keep|].
intros bs pl rows n bo arr tx log buf cell directory floor Group C.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
destruct(evaluate_invariants _ _ _ _ Index)as(Di&_&Bi&_).
pose proof Ord as(_&Limit&_&_&_&Al&_).
destruct(active_catalog_older_frame m st hp top bs pl rows n bo arr tx log buf cell directory floor Mm Group C Hp(proj1 Post)
Al(conj Grow Limit)(eq_trans D Di)(eq_trans Byte Bi)(fun a _ H=>Keep a H)
ltac:(intros key In;apply Names;cbn[YejX List.In]in*;tauto))as(Gt&Ct).
split;[exact Gt|split;[exact Ct|]];intros extra L.
exact(YZA m st bs pl rows n bo arr tx log buf extra hp top L Gt Hp(proj1 Post)
Grow(eq_trans D Di)(eq_trans Byte Bi)(fun a _ H=>Keep a H)).
Qed.
End Zone.
End Qcxj.

Module Qcxk.
 
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QEU QEY Qsd Qsr Qd7 Qdf Qez Qe9 QnR Qgg Qf7 QcB Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qad QbA Qbb Qbt Qcj QcF Qbs QaW QaQ Qcl Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qae Qab Qcw QaO.
Import panLang.
Import QGJ Q26 Q5I Qu2 QSr Q3R QdJ Qau Q27 Q33 QgK Qbh Qb2 QT QaM QQK Qag.
Import Q3S Qpl Q5Y Q4V QNy QaN Qmo Qn1 Qav QbR Qs7 Qaw ProtectedGlobal Qa3 Qam QB4 QbC.
Import Q6w QPk Q6v Q4j Qri QBL QPn QgE Qwl QaG QmY QFz Qka Qch QcP Q66 Q67 QJQ QiK QpN Qd6 Qou QwD QcT5 QXf Qcxh Qcxi Qcxj.
 
Section Zone.
Context {read_zone:ReadZone}.
Open Scope N_scope.

Local Opaque guestAst Yi.

Local Abbreviation mark:=(Yfe "sender").

Local Definition receipt_gap_region(bo arr b:word 64)(len:N):=b=bo/\len=Yc6 bo arr.

Theorem ordinary_sender_allocation_layout {F}(start first m alloc:state 64 F)lower bs pl rows n bo arr cells tx log buf c dir floor:
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->
YC QG.entry_call start lower ->reached QG.entry_call start(Yde false)m ->
caller_path mark YCR alloc(Yde false)m ->lower<=clock m ->
mapped first ->Yn4 start first bo arr ->YkF bo arr pl rows n bs cells m ->
w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->
YaZ m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_scan_catalog m bs pl rows n bo arr tx log buf c dir floor ->w2n bs+80<=w2n bo ->
Yj m bo 24=Yj first bo 24 ->
(forall tx log buf,YaZ m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
YGq m bs pl rows n bo arr tx log(BuilderKeyBuffer buf)) ->
YaZ alloc bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_scan_catalog alloc bs pl rows n bo arr tx log buf c dir floor/\
(forall hp a,Yo m hp ->(w2n a<w2n bo+88 \/w2n arr<=w2n a) ->w2n a+8<=w2n hp ->memory alloc a=memory m a) /\
forall extra,Ycx bs pl rows n bo arr tx log buf extra m ->Ycx bs pl rows n bo arr tx log buf extra alloc.
Proof.
intros M B U P At Path Cut Mf(pub&count&txs&rcs&Pub&Count&Fields&Lo&Sz&Hi)
(Out&_)Fl Buf Tx Group Scan Bs Slot Gap.
destruct(ordinary_encoder_to_descriptors start m alloc lower M B U P At Cut Path)as(st&Tail&St&Ms&BoName&After).
destruct(proj2(proj2(proj2 Fields))24 txs(or_intror(or_intror(or_introl eq_refl))))as(_&Dom&W).
destruct Out as(h&sk&hdr&tab&Heap&_&_&Order& (Bo&_& (endhp&EndHp&Bound&Cap) &_) &_).
unfold Yo in EndHp;rewrite Heap in EndHp;injection EndHp as<-.
destruct(After h Heap)as(Older&Transfer).
pose proof(path_mapped _ _ _ _ M At)as Mm.
assert(DomS:memaddrs st(bo+n2w 24)%w)by(rewrite(proj2 Ms),<-(proj2 Mf);exact Dom).
assert(SlotS:Yj st bo 24=Word txs).
{ unfold Yj;rewrite Older;[exact(eq_trans Slot W)|rewrite Yq by(pose proof(w2n_lt arr);lia);lia].
}
destruct(Transfer bs pl rows n bo arr tx log buf c dir floor Group Scan)as(Gs&Cs&Layout).
pose proof(layout_receipt_gap st bs pl rows n bo arr tx log buf
(Layout _(receipt_gap_layout m bs pl rows n bo arr tx log buf Group ltac:(lia)(Gap tx log buf Group))))as GapS.
destruct(descriptor_path_to_sender_layout start st alloc pub count txs bs pl rows n bo arr tx log buf c dir floor
M B St Tail Pub Count Lo ltac:(lia) (eq_trans BoName Bo)DomS SlotS Bs ltac:(lia)ltac:(lia)GapS Gs Cs)as(Ga&Ca&Keep&Lift).
split;[exact Ga|split;[exact Ca|]].
split;[|intros extra L;exact(Lift _(Layout _ L))].
intros hp a Hp Above End.
unfold Yo in Hp;rewrite Heap in Hp;injection Hp as<-.
exact(eq_trans(Keep a Above)(Older a End)).
Qed.

Theorem ordinary_sender_allocation_frame {F}(start first m alloc:state 64 F)lower bs pl rows n bo arr cells tx log buf c dir floor:
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->
YC QG.entry_call start lower ->reached QG.entry_call start(Yde false)m ->
caller_path mark YCR alloc(Yde false)m ->lower<=clock m ->
mapped first ->Yn4 start first bo arr ->YkF bo arr pl rows n bs cells m ->
w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->
YaZ m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_scan_catalog m bs pl rows n bo arr tx log buf c dir floor ->w2n bs+80<=w2n bo ->
Yj m bo 24=Yj first bo 24 ->
(forall tx log buf,YaZ m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
YGq m bs pl rows n bo arr tx log(BuilderKeyBuffer buf)) ->
YaZ alloc bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_scan_catalog alloc bs pl rows n bo arr tx log buf c dir floor/\
forall hp a,Yo m hp ->(w2n a<w2n bo+88 \/w2n arr<=w2n a) ->w2n a+8<=w2n hp ->memory alloc a=memory m a.
Proof.
intros M B U P At Path Cut Mf Seed Inv Fl Buf Tx Group Scan Bs Slot Gap.
destruct(ordinary_sender_allocation_layout start first m alloc lower bs pl rows n bo arr cells tx log buf c dir floor
M B U P At Path Cut Mf Seed Inv Fl Buf Tx Group Scan Bs Slot Gap)as(G&C&Words&_);exact(conj G(conj C Words)).
Qed.

Theorem ordinary_sender_allocation_witness {F}(start first m alloc:state 64 F)lower bs pl rows n bo arr cells tx log buf c dir floor:
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->
YC QG.entry_call start lower ->reached QG.entry_call start(Yde false)m ->
caller_path mark YCR alloc(Yde false)m ->lower<=clock m ->
mapped first ->Yn4 start first bo arr ->YkF bo arr pl rows n bs cells m ->
w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->
YaZ m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_scan_catalog m bs pl rows n bo arr tx log buf c dir floor ->w2n bs+80<=w2n bo ->
Yj m bo 24=Yj first bo 24 ->
(forall tx log buf,YaZ m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
YGq m bs pl rows n bo arr tx log(BuilderKeyBuffer buf)) ->
YaZ alloc bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_scan_catalog alloc bs pl rows n bo arr tx log buf c dir floor/\
forall hp a,Yo m hp ->w2n arr<=w2n a ->w2n a+8<=w2n hp ->memory alloc a=memory m a.
Proof.
intros M B U P At Path Cut Mf Seed Inv Fl Buf Tx Group Scan Bs Slot Gap.
destruct(ordinary_sender_allocation_frame start first m alloc lower bs pl rows n bo arr cells tx log buf c dir floor M B U P At Path Cut Mf Seed Inv Fl Buf Tx Group Scan Bs Slot Gap)as(G&C&Words).
split;[exact G|split;[exact C|]].
intros hp a H Lo Hi;exact(Words hp a H(or_intror Lo)Hi).
Qed.

Theorem ordinary_sender_allocation_cells {F}(start first m alloc:state 64 F)lower bs pl rows n bo arr cells tx log buf c dir floor:
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->
YC QG.entry_call start lower ->reached QG.entry_call start(Yde false)m ->
caller_path mark YCR alloc(Yde false)m ->lower<=clock m ->
mapped first ->Yn4 start first bo arr ->YkF bo arr pl rows n bs cells m ->
w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->
YaZ m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_scan_catalog m bs pl rows n bo arr tx log buf c dir floor ->w2n bs+80<=w2n bo ->
Yj m bo 24=Yj first bo 24 ->
(forall tx log buf,YaZ m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
YGq m bs pl rows n bo arr tx log(BuilderKeyBuffer buf)) ->
cells c ->
(forall off,List.In off[48;56] ->Yj alloc pl off=Yj m pl off) /\
(forall off,List.In off[56;64] ->Yj alloc bo off=Yj m bo off).
Proof.
intros M B U P At Path Cut Mf Seed Inv Fl Buf Tx Group Scan Bs Slot Gap.
intros C.
destruct(ordinary_sender_allocation_frame start first m alloc lower bs pl rows n bo arr cells tx log buf c dir floor M B U P At Path Cut Mf Seed Inv Fl Buf Tx Group Scan Bs Slot Gap)as(_&_&Keep).
destruct Inv as((h&sk&hdr&tab&Hp&_&_&Order& (_&_& (endhp&EndHp&Bound&Cap) &_) &_) &Cats).
destruct(Cats c C)as((_&_&Pl&_) &_).
unfold Yo in EndHp;rewrite Hp in EndHp;injection EndHp as<-.
split;intros off I;cbn[List.In]in I;destruct I as[<-|[<-|[]]];unfold Yj;
apply(Keep h _ Hp);rewrite Yq by(pose proof(w2n_lt arr);lia);lia.
Qed.
End Zone.
End Qcxk.
