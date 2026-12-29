From Candidate Require Import ProofBatch0025 ProofBatch0047 ProofBatch0069 ProofBatch0054 ProofBatch0053 ProofBatch0006 ProofBatch0034 ProofBatch0070 ProofBatch0068 ProofBatch0057 ProofBatch0051 ProofBatch0044 ProofBatch0067 ProofBatch0040 ProofBatch0011 ProofBatch0000 ProofBatch0055 ProofBatch0013 ProofBatch0012 ProofBatch0007 ProofBatch0028 ProofBatch0074 ProofBatch0076 ProofBatch0003 ProofBatch0024 ProofBatch0002 ProofBatch0077 ProofBatch0035 ProofBatch0039 ProofBatch0088 ProofBatch0080 ProofBatch0085 ProofBatch0089 ProofBatch0093 ProofBatch0090 ProofBatch0134 ProofBatch0125 ProofBatch0095 ProofBatch0052 ProofBatch0023 ProofBatch0118 ProofBatch0001 ProofBatch0065 ProofBatch0075 ProofBatch0046 ProofBatch0059 ProofBatch0020 ProofBatch0029 ProofBatch0021 ProofBatch0036 ProofBatch0045 ProofBatch0087 ProofBatch0071 ProofBatch0037 ProofBatch0038 ProofBatch0056 ProofBatch0081 ProofBatch0005 ProofBatch0022 ProofBatch0026 ProofBatch0010 ProofBatch0091 ProofBatch0004 ProofBatch0086 ProofBatch0041 ProofBatch0082 ProofBatch0066 ProofBatch0062 ProofBatch0084 ProofBatch0098 ProofBatch0078 ProofBatch0099 ProofBatch0064 ProofBatch0119 ProofBatch0133 ProofBatch0127 ProofBatch0126 ProofBatch0103 ProofBatch0072 ProofBatch0058 ProofBatch0014 ProofBatch0073 ProofBatch0129 ProofBatch0132 ProofBatch0018 ProofBatch0104 ProofBatch0063 ProofBatch0019 ProofBatch0120 ProofBatch0092 ProofBatch0105 ProofBatch0108 ProofBatch0083 ProofBatch0131 ProofBatch0121 ProofBatch0032 ProofBatch0114 ProofBatch0100 ProofBatch0130 ProofBatch0101 ProofBatch0102 ProofBatch0097 ProofBatch0124 ProofBatch0123 ProofBatch0043 ProofBatch0106 ProofBatch0094 ProofBatch0116 ProofBatch0008 ProofBatch0079 ProofBatch0096 ProofBatch0111 ProofBatch0122 ProofBatch0128 ProofBatch0110 ProofBatch0061.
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
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.compiler.encoders.asm Require asm.

Module Qci1.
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

Import QJ5 QiD Qb6 QcM Ql7 Qol QhF Qir Qr0 Qn7 QuL QfJ Qcq Qah QdC QbKu QqP QcL.
Import HostMemory.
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

Import QAF QCu Qchz Q30 Qb3J Qa8 Q9B QTd Qa5 Qap Qae QDn QOB QS7 QxU Qao Qbq Qcw Qb3f Qci0 Qb3k QaW Qbd.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).


Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet
(w2n stop-w2n packet)msg fence first R/\Yby s msg).
Theorem mark_data(s t:S)side row dst key value ret:
mapped s ->YH ev ->(forall b len,base b len ->owns b len) ->
List.In row(YzU side) ->
(match side with Some false=>record_offset row<>32/\row<>Yvy|_=>True end) ->
Yj s(YJ3 side bs tx msg)(record_offset row)=Word dst ->
Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
(forall R:word 64->N->Prop,(forall b len,owns b len ->R b len) ->Scan s R ->Scan t R) ->
P s ->P t.
Proof.
intros M Rec Sub Member Diff MarkSlot T K V Run Post(((Tables&Cat) &Ix) &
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

destruct(Post R(fun _ _ O=>or_introl O)(conj(conj Full Cat)Ix))as((New&Catalog) &Sep).
destruct(Yird s t bs tx msg fence first R side row dst key value ret Full Member MarkSlot M T K V Run)as(Keep&High).
split;[split;[exact(conj(Yd0 t bs tx msg fence first R owns(fun _ _ O=>or_introl O)New)Catalog)|exact Sep]|].
split.
- destruct Live0 as(h0&H&Al&Cap&From&Ready).
pose proof(eq_trans(eq_sym H)Ptr)as E;injection E as ->.
destruct Place as(lo&hi&Min&Forest).
pose proof Forest as(tab&_&_&_&_&Eq&Fit&_).
pose proof Ready as(_& (_&Slot) &_&Span&_).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.

pose proof New as(top&_&_&_&After&Aligned&Limit&_).
destruct(Yho(Yh guestFn_htab_set)s t(w2n h)ret(proj1 M)
eq_refl eq_refl eq_refl(ex_intro _ h(conj Ptr(conj(N.le_refl _)Max)))Run)as(top' &Pt&Grow&_).
unfold Yo in After;rewrite After in Pt;injection Pt as<-.
assert(Stable:Ycd t w bs).
{ exists lo,hi;split;[exact Min|].
apply(Yrg s t w bs lo hi(Yx item)Forest Eq Span).
intros a Low HighA;apply(Keep(n2w 88)(w2n bs+80-88));[right;left;left;apply Yka|].
unfold YB;change(w2n(n2w 88:word 64))with 88.
change sourceBase with 2701131776 in From;lia. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Cache:YaC t w item).
{ exists top;refine(conj After(conj Aligned(conj Limit(conj From _)))).
refine(Yis s t h top w item Ready Grow
(Yap _ _(proj1 ws_pointer_after_init) (Yh guestFn_htab_set,s) (proj1 M)eq_refl _ _ Run)Dom Byte _).
intros b len a Reg C;apply(Keep b len);[right;left;now right|exact C]. }
split.
+exists w,item;exact(conj Gaps(conj Stable(conj Cache(conj Journal
(Yd0 t bs tx msg fence first R X(fun _ _ O=>or_intror(or_introl O))New))))).
+exists w,item,other,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Own(conj End(conj Work(conj Stable(conj Cache(conj Gap(conj Apart
(Yd0 t bs tx msg fence first R other(fun _ _ O=>or_intror(or_intror O))New)))))))).

- assert(Tx:forall j,j+8<=72 ->Yj t tx j=Yj s tx j).
{ intros j J;unfold Yj;apply(Keep tx 72);[left;apply Sub;left;left;right;auto|].
unfold YB;rewrite Yq by(pose proof(w2n_lt fence);lia);lia. }
assert(Msg:forall j,j+8<=176 ->Yj t msg j=Yj s msg j).
{ intros j J;unfold Yj;apply(Keep fence(w2n first-w2n fence));[left;apply Sub;left;right;auto|].
unfold YB;rewrite Yq by(pose proof(w2n_lt first);lia);lia. }
split.
+split.
*exact(Yirb s t bs tx msg fence first R side row dst key value ret Full Member
ltac:(destruct side as[[]|];cbn in Diff;cbn;tauto)MarkSlot M T K V Run Storage(Tx 32 ltac:(lia))).
*pose proof New as(top&_&_&_&After&_);exists top;split;[exact After|].
apply(YN2 t bs tx msg fence first R bound top New After).
exact(Yirc s t bs tx msg fence first R bound side row dst key value ret Full Member
ltac:(destruct side as[[]|];cbn in Diff;cbn;tauto)MarkSlot M T K V Run Acct(Tx 16 ltac:(lia))).
+split.
*unfold Yj;rewrite High;[exact Link|].
destruct Rec as(Lo&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(w2n Yz)with scratchStart.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
*rewrite(Msg 16 ltac:(lia)),(Msg 32 ltac:(lia));auto.
Qed.
End Storage.
End Qci1.

Module Qci2.
Import Qar.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QAz QfZ Qas QbA Qa5 Qaq QaH Qad QZ Qcl Qbs QaW Qbb QcF Qbt QaQ Qbd Qwm Qb1 QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdv QoK.
Open Scope N_scope.
Import Q2c Qh5 QkI Qhv QYV Qe9 Qdf QkX QbR Qcj QC9.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).

Import QawB QwK QaR QaI QaA QCE Q2v Qb9 Qcj QbG QGu Qj5 Qn6 Qem Qez QCS QRS Q9I.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qb2 QZa QeH Qb3g Qty QdA Qem Q9I QPU QfH Qb34 QbKF QiC QbKG QbKH QbKI.
Theorem Yire {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first dst key value ret owns:
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
Yby s msg ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
Yj s msg 152=Word dst ->
(forall h target,Yo s h ->Ybe s h target ->Yx target=dst ->YaB s h target) ->
Yb5 20 owns key ->mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(setter,s)=(Some(panSem.Return ret),t) ->
(registered_scan_tables t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns/\Yby t msg) /\
forall b len a,owns b len ->YB b len a ->memory t a=memory s a.
Proof.
intros(RunTables&Catalog)Index Bo To Fence Slot Strong Query M T K V Run.
destruct(Yfqi s t bs tx msg fence first dst key value ret owns Bo To Fence M RunTables Slot Strong Query T K V Run)as(Final&Frame).
split;[|exact Frame].
set(extra:=fun(top:word 64)parts records zones=>Ycw parts records zones packet bytes/\YAC t top parts records zones msg).
assert(After:YTq t bs pl rows n bo arr tx log buf cell dir floor packet bytes
(fun h ps rs zs=>extra h ps rs zs/\Yby t msg)).
{ destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(YBU s t ret M Run(Yag false)ltac:(cbn;tauto))as Global.
refine(Yfqh s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Catalog Dom Byte Global _).
intros hp parts records zones old fresh index Hp Name Ready Safe Apart Block Dir Regions Tx Group Sep(Packet&Heat).
destruct(Yfql s hp bs tx msg fence first old fresh index owns RunTables Hp Fence Index Name Ready Block Tx
(fun r I=>proj1(proj1 Group r I)))as(Bounds&warm&Bind&Unique&Gr).
set(ext:=Yfqk owns msg old fresh index)in*.
assert(Q:Yb5 20 ext key).
{ destruct Query as(Fit&Words);split;[exact Fit|intros a W;destruct(Words a W)as(b&len&O&Cell);exists b,len;exact(conj(or_introl O)Cell)]. }
destruct RunTables as(h&os&fs&ws&H&A&Max&_);unfold Yo in H,Hp;rewrite Hp in H;injection H as<-.
destruct(Yfqj s t hp dir parts records zones msg warm dst key value ret ext Dir A Max Bind Gr Unique Heat
(or_intror(or_introl(conj eq_refl eq_refl)))Bounds Slot(fun row I=>Strong hp row Hp(proj1(proj1 Gr row I)))Q M T K V Run)
as(top&later&Grow&Step&EndDir&Heated&BoundRows&NewGroup&Keep).
exists top,(Yv2 parts hp top),records,zones;split;[exact Grow|split;[exact Step|split;[exact EndDir|split]]].
- intros b len a Fields C;apply(Keep b len a);[|exact C].
destruct Fields as[(-> & ->)|[(-> & ->)|(r& [->|I] &Piece)]].
+now left.
+now left.
+right;right;now left.
+right;right;right;exists r;auto.
- split;[exact(conj(proj1(Yeb0 s t hp top dir parts records zones _ _ _ packet bytes Dir Packet Step EndDir))Heated)|].
refine(Yeov t msg top index later _ _ BoundRows(fun r I=>proj1(proj1 NewGroup r I))_).
+now rewrite Global.
+destruct Ready as(L&W&Wide&Live);split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(YfF s t hp top _ _ _(table_lanes index)_ Live Grow W eq_refl Dom Byte).
intros b len a Seg;apply(Keep b len a);right;right;now left.
+intros b len Ix;split;[exact(proj1(Index hp index Hp Name Ready b len Ix))|].
intros r p bytes0 I Seg;exact(proj2(proj1 NewGroup r I)b len p bytes0(or_intror(or_intror(or_introl Ix)))Seg). }
destruct After as(h&ps&rs&zs&old&fresh&index&H&D&B&Tx&Group&Rdy&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Heated&IX) &Gap).
split;[split;[exact Final|]|exact IX].
exists h,ps,rs,zs,old,fresh,index;do 17(split;[assumption|]);exact(conj Heated Gap).
Qed.
End Qci2.

Module Qci3.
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
Import QeK Qaq Qek Qno Qgb Ql2 Qan QcE Q7D Q8B QHj Qb2 QfL Q73 QkZ Q4K Q8C QaNj Qio Qlb.
Import alignment.
Import QcC QaQ Qfj QaH Qa5 QBa QJn QsT QSf QfK QdM QcN Qlj Qdj Qfi QaI Qas.
Lemma Yirf {F}(s:state 64 F)hp tab size stride arrays:
YYd s hp tab size stride arrays ->Yj s tab 72=Word(n2w 0) ->
YYq s hp tab size stride arrays.
Proof.
intros(Min&Ak&An&Ao&End&pos&next&live&slots&Lay&Head&Pool&Balance&Range&Bounded&Shape)Zero.
assert(Empty:slots=[]).
{ destruct slots as[|slot rest];[reflexivity|].
destruct Pool as((_&H) &_&Valid&_);change(Yj s tab 72=Word slot)in H.
rewrite Zero in H;injection H as<-;inversion Valid as[|i xs(Positive&_)Rest];subst.
change(0<w2n(n2w 0:word 64)<w2n next)in Positive;change(0<0<w2n next)in Positive;lia. }
subst slots;unfold Ytz in Balance;cbn[length N.of_nat]in Balance;rewrite N.add_0_r in Balance.
split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|]]]]].
destruct Shape as[(-> &Root&_)|(Positive&root&tag&Routed)].
- change(w2n next=1)in Balance.
assert(E:next=n2w 1)by(rewrite<-(n2w_w2n next),Balance;reflexivity).
subst next;left;exact(conj Lay(conj Head Root)).
- assert(Ne:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite Ne in Balance.
right;exists pos,next;split;[|exact(conj Range Balance)].
split;[exact(conj Lay Head)|exists root,live,tag;auto].
Qed.
Theorem Yirg {F}(s:state 64 F)hp row:
Ybe s hp row ->Yj s(Yx row)72=Word(n2w 0) ->YaB s hp row.
Proof.
intros(L&Width&Wide&Live)Zero;exact(conj L(conj Width(conj Wide(Yirf _ _ _ _ _ _ Live Zero)))).
Qed.
End Qci3.

Module QR9.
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

Import QJ5 QiD Qb6 QcM Ql7 Qol QhF Qir Qr0 Qn7 QuL QfJ Qcq Qah QdC QbKu QqP QcL.
Import HostMemory.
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

Import QAF QCu Qchz Q30 Qb3J Qa8 Q9B QTd Qa5 Qap Qae QDn QOB QS7 QxU Qao Qbq Qcw Qb3f Qci0 Qb3k QaW Qbd.
Import extra.
Import Qc6 QaQ Qas QbJn QbJq Qgj QxU Qb2 Qcl QaW Qbd QcF Qbt QaH QoK Qak Qby Qah QbJr QbJo Qci1 Qci2 QaI Qci3 QacF QEp.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).




Theorem warm_body_data(call z:S)dst actual v:
(forall b len,base b len ->owns b len) ->YH ev ->mapped call ->
Ya call(strlit "t")dst ->Ya call(strlit "key")actual ->Ya call(strlit "value")(n2w 1) ->
evaluate(Yh guestFn_htab_set,call)=(Some(panSem.Return v),z) ->P call ->
Yyn call msg dst ->Yb5 20 owns actual ->P z.
Proof.
intros Sub Rec M D K V Eval Seed(Bind&Free) (Fit&Query).
refine(mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses
call z None(Build_record_table 152 20 24 4)dst actual(n2w 1)v M Rec Sub ltac:(left;reflexivity)I Bind D K V Eval _ Seed).
intros R Inc((Old&Cat) &Sep).
assert(Strong:forall hp row,Yo call hp ->Ybe call hp row ->Yx row=dst ->YaB call hp row).
{ intros hp row Ptr Ready Name;apply(Yirg call hp row Ready);now rewrite Name. }
assert(Q:Yb5 20 R actual).
{ split;[exact Fit|intros a W;destruct(Query a W)as(b&len&O&C);exists b,len;split;[now apply Inc|exact C]]. }
destruct(Yire call z bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first dst actual(n2w 1)v R
(conj Old Cat)Sep
ltac:(apply Inc,Sub;left;left;left;left;auto)ltac:(apply Inc,Sub;left;left;right;auto)
ltac:(apply Inc,Sub;left;right;auto)Bind Strong Q M D K V Eval)as(((New&Catalog) &Ix) &_).
exact(conj(conj New Catalog)Ix).
Qed.
End Storage.
End QR9.

Module QRs.
Import QLw QbJv Qb3D QbA4 QbG QiD Qbc.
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


Import QAF Qchz Qcht QGY Qn7 QuL QaV.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Dispatch.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).


Local Abbreviation Live R:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R ev addresses).
Local Abbreviation P:=(Live owns).

Definition dispatch_phase(en:S) (R:word 64->N->Prop)site f x:=
(R=owns/\Y0Q site f=true) \/
(exists key top mid,R=Yah owns key top/\YMg site f=true/\
reached YaI en Ykm mid/\reached Ykm mid site x/\
Ya mid(strlit "daddr")key/\aligned 3 key/\w2n key+24<=w2n top/\Yfpn mid ev msg).
Theorem phased_dispatch_calls(en z:S)r:
mapped en ->YF en ev ->YH ev ->YdS ev ->
P en ->owns fence(w2n first-w2n fence) ->
evaluate(YaI,en)=(r,z) ->Yaf r ->lower<=clock z ->
(forall gate,reached YaI en Yy3 gate ->P gate ->Yfpp gate ev msg) ->
(forall R site f args x body ls rt o y,dispatch_phase en R site f x ->YxH f=true ->f<>strlit "memcpy" ->YN site f args ->
reached YaI en site x ->QJ.entry_call x f args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->Yaf o ->
lower<=clock y ->YF call ev ->Live R call ->Live R y) ->P z.
Proof.
intros M Active Rec Cells Initial Region Exec Flow Time Header Calls.
pose proof(proj1(proj2(proj2(proj2 Initial))))as Link.
assert(SameAll:forall R:word 64->N->Prop,R fence(w2n first-w2n fence) ->forall s t,mapped s ->Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->Live R s ->Live R t).
{ intros R Reg s t Ms E Dom Byte;refine(depth_data_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R ev addresses s t
Rec Reg Ms(f_equal snd E)Dom Byte _);intros;now rewrite(f_equal fst E:memory t=memory s). }
assert(MoveAll:forall R:word 64->N->Prop,R fence(w2n first-w2n fence) ->forall s t,mapped s ->Live R s ->forall hp top off,off<=168 ->off<>152 ->off<>160 ->off<>16 ->off<>32 ->
Yo s hp ->Yo t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yz ->
(forall k,List.In k(strlit "ws"::dispatch_names) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->a<>(msg+n2w off)%w ->memory t a=memory s a) ->
Yj t ev 112=Yj s ev 112 ->Live R t).
{ intros R Reg s t Ms((Gr&Ix) & (Cold&Cache) &Fields)hp top i Hi AA AK A B Ptr Top Al Span Keys Dom Byte Keep L.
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
(forall site f x,reached root initial site x ->mark site f=true ->dispatch_phase en R site f x) ->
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
+pose proof(proj1(proj1(proj1 Prior)))as(hp&os&fs&warm&Ptr&Al&Max&_).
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
refine(Move s t Ms Prior hp hp i _ _ _ _ _ Ptr _ Al(conj(N.le_refl _)Max) (fun k _=>f_equal(fun g=>FLOOKUP g k)Gl)Dom Byte _ _).
all:try(destruct Inside as[<-|[<-|[<-|[<-|[]]]]];lia).
-- unfold Yo;now rewrite Gl.
-- intros a _;exact(proj2(proj2(YbH s t _ _ _ _(Ybd s _ msg(n2w i)Named)V Run))a).
-- unfold Yj;apply(proj2(proj2(YbH s t _ _ _ _(Ybd s _ msg(n2w i)Named)V Run))).
intros E;apply(f_equal w2n)in E;destruct Cells as(Hi&_).
pose proof(proj1 Rec);change(w2n hp<=scratchStart)in Max.
pose proof(proj1(proj1(proj1 Prior)))as(h&_&_&_&Ph&_&_&_&_&_&Room&Top&_).
pose proof(eq_trans(eq_sym Ph)Ptr)as Fh;injection Fh as<-.
assert(i<=168)by(destruct Inside as[<-|[<-|[<-|[<-|[]]]]];lia).
repeat rewrite Yq in E by lia;lia.
*destruct q;try discriminate Frame;pose proof(YJ5 _ _ _ _ _ Run Good)as ->.
destruct(YbRG _ _ Frame)as(i&Inside& ->).
pose proof(proj2(Ybj _ _ _ _ Run))as Gl.
refine(Move s t Ms Prior hp hp 48 ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Ptr _ Al(conj(N.le_refl _)Max)
(fun k _=>f_equal(fun g=>FLOOKUP g k)Gl)Dom Byte _ _).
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
pose proof(proj1(proj1(proj1 Prior)))as(hp&os&fs&warm&Ptr&Al&Max&_).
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
ltac:(pose proof(Fit Max);lia)_ D B(fun a _ _=>f_equal(fun m=>m a)Mem) (f_equal(fun m=>m(ev+n2w 112)%w)Mem)).
intros k[<-|[<-|[<-|[<-|[<-|[]]]]]];apply G;discriminate. }
destruct(YbRP f Mut)as[Fee|Data].
+pose proof Enter as(vs&_&Look&_);rewrite(proj1 Mx)in Look.
pose proof(fee_globals f Fee vs body ls rt Look(set_locals ls(dec_clock x))y o(proj1 Mx)Run)as Eq.
change(globals y=globals x)in Eq.
assert(Top:Yo y hp)by(unfold Yo;now rewrite Eq).
refine(Move x y Mx Prior hp hp 48 ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Ptr Top Al(conj(N.le_refl _)Max)
(fun k _=>f_equal(fun g=>FLOOKUP g k)Eq)Dom Byte _ _).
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
pose proof(proj1(proj1(proj1 Prior)))as(h&old&fresh&warm&Ptr&Al&Max&_&_&_&_&FloorH&_).
destruct(Yepa s t h o Ms Ptr Max Run Good)
as(mid&last&Visit&Named&Tail&End&Top&Fit&G&Dom&Byte&Words).
assert(Before:P mid).
{ refine(Move s mid Ms Prior h(Yab h(n2w 24))48 ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Ptr Top(Ylo _ _)ltac:(lia)_ Dom Byte(fun a Bound _=>Words a(or_introl Bound))_).
2:{ unfold Yj;apply Words;right;rewrite Yq by(destruct Cells;lia).
change(w2n h<=scratchStart)in Max;pose proof(proj1 Rec);lia. }
intros k[<-|[<-|[<-|[<-|[<-|[]]]]]];apply G;discriminate. }
pose proof(Yn _ _ _ _ _ _ At Visit)as To.
pose proof(YQ _ _ _ _ Tail(path_mapped _ _ _ _ M To))as Ml.
apply(Same last t Ml(f_equal(@Yy _)End) (f_equal(@memaddrs _ _)End) (f_equal(@be _ _)End)).
set(top:=Yab h(n2w 24))in*.
set(R:=Yah owns h top).
assert(Expanded:Y7 mid bs tx msg fence first R).
{ refine(Y5Y s mid bs tx msg fence first h top owns _ _(proj1(proj1(proj1 Prior)))Ptr Top(Ylo _ _)ltac:(lia)
(G(strlit "bs")ltac:(discriminate)) (G(strlit "ts")ltac:(discriminate))Dom Byte(fun a Bound=>Words a(or_introl Bound))).
intros b len[Old|[-> ->]];[now left|right;lia]. }
assert(Stage:Live R mid).
{ destruct Before as(((_&Cat) &Sep) &Rest);exact(conj(conj(conj Expanded Cat)Sep)Rest). }
assert(Copied:Yfpn mid ev msg).
{ exact(Yfpq s mid ev msg bs tx fence first h owns(proj1(proj1(proj1 Prior)))
Ptr Rec Words ltac:(change(w2n h+24<=w2n top<=scratchStart)in Fit;lia) (Header s At Prior)). }
assert(Phase:forall site f x,reached Ykm mid site x ->YMg site f=true ->dispatch_phase en R site f x).
{ intros site f x V Mark;right;exists h,top,mid;exact(conj eq_refl(conj Mark(conj To(conj V(conj Named(conj Al(conj(proj1 Fit)Copied))))))). }
destruct(Check R mid Ykm(fun _=>false)YMg(or_introl Region)To Phase
ltac:(intros q Bad;discriminate) (proj2 dispatch_phase_plans)mid o last(reached_root _ _)Stage Tail Good)
as(((Rt&Cat) &Sep) &Rest).
exact(conj(conj(conj(Yd0 last bs tx msg fence first R owns(fun _ _ O=>or_introl O)Rt)Cat)Sep)Rest). }
assert(Plan:YdW YaI en P YaI).
{ refine(Check owns en YaI copy_leaf Y0Q Region(reached_root _ _)_ _(proj1 dispatch_phase_plans)).
{ intros site f x V Mark;left;auto. }
intros q Ex;apply andb_true_iff in Ex as[_ E];apply bool_decide_spec in E;now subst q. }
apply(Plan en r z(reached_root _ _)Initial Exec);destruct r;exact Flow||contradiction.
Qed.
End Dispatch.
End QRs.

Module QS9.
Import QbJv QAN Qce QaF Qbn Qrq QbJp QbJx QK0 QzG Qb3E QGY QRs Qb3G Qf8 QtT QEp QacF QbJu QR9 Qao.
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

Import QJ5 QiD Qb6 QcM Ql7 Qol QhF Qir Qr0 Qn7 QuL QfJ Qcq Qah QdC QbKu QqP QcL.
Import HostMemory.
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

Import QAF QCu Qchz Q30 Qb3J Qa8 Q9B QTd Qa5 Qap Qae QDn QOB QS7 QxU Qao Qbq Qcw Qb3f Qci0 Qb3k QaW Qbd.
Import extra.
Import Qc6 QaQ Qas QbJn QbJq Qgj QxU Qb2 Qcl QaW Qbd QcF Qbt QaH QoK Qak Qby Qah QbJr QbJo Qci1.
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
End QS9.

Module Qci4.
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

Import QJ5 QiD Qb6 QcM Ql7 Qol QhF Qir Qr0 Qn7 QuL QfJ Qcq Qah QdC QbKu QqP QcL.
Import HostMemory.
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

Import QAF QCu Qchr Qb9I QeH Qb3L Qa8 Qf8 QbHx QaF3 Qe3 Qdk Qap Qae Q9B Qb3k QZ Qd0.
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
End Qci4.

Module Qci5.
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

Import QJ5 QiD Qb6 QcM Ql7 Qol QhF Qir Qr0 Qn7 QuL QfJ Qcq Qah QdC QbKu QqP QcL.
Import HostMemory.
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

Import QAF QCu Qchz Q30 Qb3J Qa8 Q9B QTd Qa5 Qap Qae QDn QOB QS7 QxU Qao Qbq Qcw Qb3f.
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
destruct Reg as[(-> & ->)|Seg];[left;lia|destruct(Gap b len Seg);[left|right];lia]. }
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
End Qci5.

Module QTU.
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


Import QAF Qchz Qcht QiW Qf8 Qaa Qao Qak Qap QY Qbp Qbh.
Import HostMemory.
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
End QTU.

Module QP8.
Import Qag.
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
Import QaA Qgd Qar QY QT Qda QdC QbF8 QbAr QcGO QcR QbG Qjt Qan QZ Qap QcGa QcGc QjU Qak Qbh QaF Qaj QaC QbI QaU QQ Qe8 Qnc Qab Qai Qbn QdA Qbs QdW QdG Q4y Qaf Qao QJ QcGY Qac QCo Qchu Qchv QYg QcJ QiI QbAO Qh4 Q9B QcGZ QX7 Qaa QN Qaq QG Qad Qbp Qjy Qam QbAN Qd0 Qct.
Open Scope N_scope.
Local Abbreviation move:=(Yh guestFn_move_ether).
Import Parameters.

Import Qr0 Qchy Qn7 QqP QbKu Ql7 QaA QaR Qac.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate Yi guestAst.


Import QCu QTd QsI QE5 Qb2 Qbt Qb3k Qad Qae.
Import alignment.
Import lemmas.

Theorem Yirh(s en after:S)bs pl rows n bo arr tx log buf msg fence first packet stop h
frame sender target(owns:word 64->N->Prop):
Ym6 s bs pl rows n bo arr tx log buf msg fence first ->
Y85 s bs tx fence ->storage_before s tx fence ->
Yj s msg 16=Word sender ->aligned 3 sender ->owns sender 24 ->
Yj s msg 32=Word target ->sourceBase<=w2n target ->w2n target+20<=w2n bs ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
table_heap_frame s en packet stop ->Y7 en bs tx msg fence first owns ->
table_heap_frame en after h h ->Yj after frame 112=Word msg ->
transfer_fields after msg tx fence frame owns.
Proof.
intros(world&item&_&_&_&_&G)Cold Storage Sender Al Owned Dest Low High Sub Heap Tables HF Link.
pose proof(table_heap_before _ _ _ _ Heap)as Ptr.
assert(Rows:commit_rows s tx fence).
{ split;[exact Storage|exists packet;split;[exact Ptr|]].
exact(YN2 s bs tx msg fence first _ fence packet G Ptr
(Yeoh s bs tx fence Cold)). }
pose proof(Yka bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)as Prefix.
pose proof(YOb s en bs tx msg fence first _ packet stop G(or_introl Prefix)Heap Rows)as Next.
split;[exact(YOb en after bs tx msg fence first owns h h Tables(Sub _ _ Prefix)HF Next)|].
pose proof G as(h0&_&_&_&P&_&_&_&_&_&MG&FH&_).
pose proof(eq_trans(eq_sym P)Ptr)as E;injection E as ->.
pose proof Tables as(h1&_&_&_&P1&_&_&BT&_&_&MF&F1&_&_&_&_&_&_&_&Fit).
pose proof(eq_trans(eq_sym P1)(table_heap_before _ _ _ _ HF))as E1;injection E1 as ->.
assert(Keep:forall off,off<=32 ->Yj after msg off=Yj s msg off).
{ intros off Bound;unfold Yj;rewrite(table_older_words _ _ _ _ HF);[apply(table_older_words _ _ _ _ Heap)|];
rewrite Yq by(pose proof(w2n_lt h);lia);lia. }
split;[exact Link|split].
- exists sender;rewrite Keep by lia;split;[exact Sender|].
pose proof(Fit sender 24 Owned);pose proof(w2n_lt h).
split;[lia|intros a(j&J& ->);exists sender,24;split;[exact Owned|]].
unfold YB;rewrite(Yns sender 20 j)by lia.
apply aligned_w2n in Al;change(N.pow 2 3)with 8 in Al.
pose proof(N.div_mod(w2n sender)8 ltac:(lia))as Dh;rewrite Al in Dh.
pose proof(N.div_mod(w2n sender+j)8 ltac:(lia));pose proof(N.mod_lt(w2n sender+j)8 ltac:(lia));lia.
- exists target;rewrite Keep by lia;split;[exact Dest|].
pose proof(w2n_lt tx);split;[lia|intros a A].
destruct(Yxr bs pl rows n log bo arr(BuilderKeyBuffer buf)tx target 20
ltac:(unfold sourceBase in Low;lia)High ltac:(lia)a A)as(b&len&R&C).
exists b,len;exact(conj(Sub b len(or_introl R))C).
Qed.

Lemma Yiri(s t:S)bs tx msg fence first frame owns(extra:word 64->N->Prop):
Y7 s bs tx msg fence first extra ->extra(n2w 88)(w2n bs+80-88) ->
Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->
transfer_fields s msg tx fence frame owns ->transfer_fields t msg tx fence frame owns.
Proof.
intros Group Prefix Same Dom Byte(Rows&Link&Src&Dst).
pose proof(f_equal fst Same:memory t=memory s)as Mem.
pose proof(f_equal snd Same:globals t=globals s)as Gl.
pose proof Group as(h&_&_&_&Ptr&A&Cap&_).
split.
- refine(YOb s t bs tx msg fence first extra h h Group Prefix _ Rows).
constructor;[exact Ptr|unfold Yo;now rewrite Gl|exact A|lia|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros;now rewrite Mem].
- unfold Yj in*;rewrite Mem;auto.
Qed.
End QP8.

Module Qci6.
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
Import QFa QbVu QPp QeE QY QT Qah Qu4 Qa9 Qm5 QQ QJ Qag QoA QmS QN QdF Qkl Qad QaW Qab Qaj Qar Qbe7 Qbe8 Qb6 Qap QaU Qai QdG Qac Qao Qaa QG Qbh QaF QI0 QbWR QbWT Qjt Qa3 QwZ Qy0 Qbp QZ Qbe9 Qe2 QwJ Q48 Qj4 QX7 QkT QjU Qaf QcR QdW Qe8 Qci Qbw QcHP QdX QcHM Qas.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem Yirj input ctxt s0 k p z r child rec floor lower bs pl rows n bo arr tx log builder msg fence first(a b:table_instance):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start prologue p ->YH child ->
scratchStart<=w2n floor ->YgM p child floor ->
evaluate(prologue,p)=(r,z) ->lower<=clock z ->
(forall w,w2n floor<w2n w ->Ywz p w) ->
YhsU p lower child rec bs pl rows n bo arr tx log builder msg fence first a b(strlit "emit_transfer_log").
Proof.
intros D start Root Fr Lo Fresh Run Time Protect site args x body ls rt v y Here At Enter Body Good Low Prev.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
assert(F:YgM x child floor).
{ apply(Ytv p x child floor Fr Fresh).
intros w Later.
refine(YWB input ctxt s0 k p x site w lower D Root _ _ At(ex_intro _ args Here)).
- rewrite Run;exact Time.
- intros q u arg bd ls0 rt0 rr t R Call Entry E Fl _;exact(Protect w Later q u arg bd ls0 rt0 R Call Entry rr t E Fl). }
pose proof(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Root At))as C.
destruct(YcF x y(strlit "emit_transfer_log")args body ls rt v C ltac:(vm_compute;reflexivity)Enter Body Good)as(rv& ->).
assert(Fn:body=Yh guestFn_emit_transfer_log)by(rewrite(Qci.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst body.
pose proof(YbK _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.
exact(YhsW input ctxt s0 k(set_locals ls(dec_clock x))y child floor rv rec bs pl rows n bo arr tx log builder msg fence first a b D M
(Yn _ _ _ _ _ _ Root Visit)Fr Lo F
(Yil x(set_locals ls(dec_clock x))child rec bs pl rows n bo arr tx log builder msg fence first a b eq_refl Prev)Body).
Qed.
End Qci6.

Module Qci7.
Import Qcez QceY Qir QeG QbR QcJ QaA Qux Qdr.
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
Import QFa QbeE QxJ QI0 QbmP Qar Qcv Qah Qci Qau QcR Qan Qap QaF Qaj Qcs QaC QfQ QQ QgI QRx QdG Qaf Qao QJ Qbw QhH Qqy Qaa QN QdF QG QkT Qux Qdr.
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
Import QFa QbWR QbWT QxJ Qbe9 QI0 QbeB Qar Qe2 QT Qah Qci QcR Qjt QZ Qap QjU QaF Qaj QaC QaU QQ Qab QdW Qj4 QwJ QdG Q48 Qaf Qao QJ Qbw Qag QhH Qvu Qqy QX7 Qaa QN QdF QG QkT.
Open Scope N_scope.
Import QmR Qk6 Qas.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate Yi guestAst.
Import Qbp Qad Qae.
Theorem Yirk input ctxt s0 k(x y:S)child floor rv hp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start(Yh guestFn_emit_transfer_log)x ->
YH child ->YF x child ->scratchStart<=w2n floor ->YgM x child floor ->
Yo x hp ->aligned 3 hp ->w2n hp<=w2n Yz ->
evaluate(Yh guestFn_emit_transfer_log,x)=(Some(panSem.Return rv),y) ->
exists top,table_heap_frame x y hp top/\
(forall key,List.In key[strlit "ws";strlit "bal_accounts";Yag false] ->
FLOOKUP(globals y)key=FLOOKUP(globals x)key).
Proof.
intros D start M Reach Fr Ev Lo Fresh Ptr Al Lim Run.
pose proof(path_mapped _ _ _ _ M Reach)as Mx.
destruct(YgOV x y _ hp rv(or_introl eq_refl)Mx Ptr Al Lim Run)as(top&Stop&Align&Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Keep:forall a,w2n a+8<=w2n hp ->memory y a=memory x a).
{ intros a Below.
refine(YYS input ctxt s0 k x y child hp rv a D M Reach Fr Ev Ptr Lim Below _ Run).
destruct Fresh as(l&data&L&Fit&Hi&Slot&Data&Count&Cap).
exists l,data,0,4;refine(conj Slot(conj(conj Data(conj Count Cap))_)).
change(w2n hp<=scratchStart)in Lim.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(Off:w2n(child+n2w 88)%w=w2n child+88)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
split;[lia|split;[lia|split;[lia|split;[lia|split;[lia|]]]]].
intros q Q V.
assert(Range:w2n data<=w2n q<w2n child).
{ destruct V as[(i&I& ->)|Band];[rewrite Yq by(pose proof(w2n_lt child);cbn in I;lia);cbn in I;lia|lia]. }
destruct Q as[->| ->];lia.
}
assert(All:forall key,List.In key Yrn ->FLOOKUP(globals y)key=FLOOKUP(globals x)key)
by(intros key I0;pose proof(proj1(forallb_forall _ _)storage_global_check key I0)as Check;
apply andb_true_iff in Check as[Pair B];apply andb_true_iff in Pair as[Cl Em];
exact(Yap _ _ Cl(Yh guestFn_emit_transfer_log,x) (proj1 Mx)Em _ _ Run)).
exists top;split.
- constructor;try assumption;apply All;cbn;tauto.
- intros name[<-|[<-|[<-|[]]]].
+apply All;cbn;tauto.
+refine(Yap(strlit "bal_accounts")Yhh _(Yh guestFn_emit_transfer_log,x) (proj1 Mx)_ _ _ Run);vm_compute;reflexivity.
+refine(Yap(Yag false)Yhh _(Yh guestFn_emit_transfer_log,x) (proj1 Mx)_ _ _ Run);vm_compute;reflexivity.
Qed.
End Qci7.

Module QSO.
Import QbNp QkT QU.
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
Import Q8m QgI QgC QzC QvP QYD Q79 QbAy QbAz QbB1 Q96 QbBB QxC Qvq Qos Qce Qah Qap QG QJ Qao Qaf QN QT Qaa QiA QaO QmZ SiteEm.
Import QR2 Qpo QbPp QbPq QbPr QbPs QbPt Qns QZ QpQ Qp3 Qq5 QqQ Qj4 QmU Qjy QjU Qci6 QcHM QOE Qas Qar QdD Qci7 QUd QeC Qcf2 QX7 QkT Qci QaU Qbp Qad Qae QbR QcUg QcUh.
Import HostMemory.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem Yirl input ctxt s0 k cut x en r fin ev rec(Reg:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start cut ->YC QG.entry_call start cut ->
Yb1 start cut ->
cut<=clock x ->reached QG.entry_call start Ycg x ->
FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->
reached QG.entry_call start prologue en ->Yl en=Yl x ->
evaluate(prologue,en)=(r,fin) ->Yaf r ->cut<=clock fin ->
(forall s,Reg s ->exists hp,Yo s hp/\aligned 3 hp/\w2n hp<=w2n Yz) ->
(forall s t hp top,mapped s ->table_heap_frame s t hp top ->
(forall key,List.In key[strlit "ws";strlit "bal_accounts";Yag false] ->
FLOOKUP(globals t)key=FLOOKUP(globals s)key) ->Reg s ->Reg t) ->
YSJ Reg en cut(strlit "emit_transfer_log").
Proof.
intros D start U P Seeds Time At Evx Curx Site Frame Run Flow TimeFin Hp Heap.
destruct(Seeds cut(N.le_refl _))as(Setters&Auth&Raw&_).

assert(C0:code start=Yi)by exact(evaluate_decls_functions _ _ _ D).
destruct(YiSg input ctxt s0 k x cut D U P(YiT _ _ Setters) (proj1 Auth)Time At)
as(ev' &rec' &Root&Gap&Cells&Fr&Lo).
pose proof Root as(E1&E2&_).
rewrite Evx in E1;injection E1 as<-;rewrite Curx in E2;injection E2 as<-.
pose proof Fr as(FLo&FRoof&_);change scratchEnd with 2965299200 in FRoof;change(scratchStart<=w2n ev)in FLo.
assert(Ge:globals en=globals x)by exact(f_equal(@globals _ _)Frame).
assert(Even:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite Ge;exact Evx).
assert(Ce:code en=Yi)by exact(YP _ _ C0 _ _ Site).
destruct(YiSi input ctxt s0 k x cut D U P(YiT _ _ Setters) (proj1 Auth)Time At)as(e&cursor&E&R&Fresh).
rewrite Evx in E;injection E as<-;rewrite Curx in R;injection R as<-.
assert(Tag:w2n(rec+n2w 16)%w=w2n rec+16).
{ apply YvQ;change(dimword 64)with 18446744073709551616;lia. }
assert(FreshEn:YgM en ev(rec+n2w 16)%w).
{ apply(Ytv x en ev _ Fr Fresh);intros cell _;exact(f_equal(fun st=>memory st cell)Frame). }
destruct(Ye0H start x C0 At)as(saved&Current&Scratch).
rewrite Curx in Current;injection Current as<-.
destruct(Yj en ev 112)as[msg]eqn:Ptr.
assert(Protect:forall cell,w2n(rec+n2w 16)%w<w2n cell ->Ywz en cell).
{ intros cell Later.
destruct(classic(Yiw en msg))as[Quiet|Busy].
{ assert(NoErr:r<>Some Error)by(intro E;subst r;contradiction).
destruct(Yays en fin ev msg r Even Ptr Run NoErr)as(D1&D2).
intros q caller args body ls rt Hit Here.
exact(False_rect _(Yhsu en caller q args ev msg Ce Even D1 Ptr D2 Quiet Hit Here)). }
assert(Scopes:forall w,scratchStart<=w2n w ->Yd7(w2n w)(globals en) ->Ywz en w).
{ exact(Raw x en r fin ev rec msg Time At Site Frame Root Fr Lo Gap Run Flow TimeFin Ptr Busy). }
apply Scopes;[lia|].
rewrite Ge;destruct Scratch as(fp&sp&Fp&Sp&Range);exists fp,sp;repeat split;try assumption;lia.
}
intros site caller args body ls rt v y Hit Here Enter Visit Body Good Cut Init.
assert(F:YgM caller ev(rec+n2w 16)%w).
{ apply(Ytv en caller ev _ Fr FreshEn).
intros w Later.
refine(YWB input ctxt s0 k en caller site w cut D Site _ _ Hit(ex_intro _ args Here)).
- rewrite Run;exact TimeFin.
- intros q u a bd ls0 rt0 rr t R0 Call Entry E0 Fl _;exact(Protect w Later q u a bd ls0 rt0 R0 Call Entry rr t E0 Fl). }
pose proof(YP _ _ Ce _ _ Hit)as C.
assert(A:YF caller ev).
{ unfold YF;rewrite(proj2(Yak _ _(proj1 closed_active_frame)_ _ _ _ Ce(proj1 prologue_keeps_active)Hit));exact Even. }
destruct(YcF caller y(strlit "emit_transfer_log")args body ls rt v C ltac:(vm_compute;reflexivity)Enter Body Good)as(rv& ->).
assert(B:body=Yh guestFn_emit_transfer_log)by(rewrite(Qci.entry_body caller _ _ _ _ _ C Enter);reflexivity).
subst body.
assert(M:mapped start)by exact(conj C0(YR guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Site Visit)as Reach.
destruct(Hp _ Init)as(hp&PtrH&Al&Cap).
destruct(Yirk input ctxt s0 k _ y ev(rec+n2w 16)%w rv hp D M Reach Fr A
ltac:(lia)F PtrH Al Cap Body)as(top&Framed&Names).
exact(Heap _ _ hp top(path_mapped _ _ _ _ M Reach)Framed Names Init).
Qed.
End QSO.

Module QSa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QU QZ Qap QaF QQ QavR Qdk Qai QBD QJ QvV QoA QaR QG Qad Qct.
Open Scope N_scope.
Local Opaque evaluate.

Theorem Yirm {F}(start h t:state 64 F)lower child msg rv bs tx fence first owns:
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start(lower+1) ->
YC QG.entry_call start(lower+1) ->
reached QG.entry_call start Yj0 h ->lower<=clock h ->
YH child ->YF h child ->Ya h(strlit "msg")msg ->Yz0 h ->
evaluate(Yj0,h)=(Some(panSem.Return rv),t) ->
owns fence(w2n first-w2n fence) ->
Y7 h bs tx msg fence first owns ->
Yaw h ->Yaw t.
Proof.
intros M B U P At Time Fr Ev Msg Snap Run Region Heat.
destruct(YeGu start h t lower child msg rv Yx5 registered_handler_keys_checked
M B U P At Time Fr Ev Msg Snap Run)as(Keys&Words).
pose proof Heat as(hp&old&fresh&warm&Ptr&Al&High&_&_&Low&MsgEnd&End&_).
assert(Top:Yo t hp)by(unfold Yo;rewrite Keys by(now left);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(Yf3a h t bs tx msg fence first hp hp owns fence(w2n first-w2n fence)
Heat Ptr Top(N.le_refl _) (N.le_refl _) (or_introl Region)_ _ Dom Byte _).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros a Bound Off;apply Words.
+change(w2n hp<=scratchStart)in High;lia.
+intros ->;rewrite Yq in Off by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QSa.

Module QzT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qgd QbR QY Qks QU QbG QiC Qaj QfH QQ Qe3 QzG QPQ Qab Qai Qav3 QJ Q4X QvV QcJ QiI QbJh QeH Qh4 Qcf Qfc Qaa QaR QG QdQ Qad Qbp QEp Qct QE5.
Open Scope N_scope.

Definition Yirn {F}(after:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns:=
(registered_scan_tables after bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\Yby after msg) /\
w2n pl+64<=w2n msg/\w2n bo+72<=w2n msg/\(w2n arr+128<=w2n buf/\w2n buf+64<=w2n tx/\w2n arr+128<=floor) /\
YrF after msg bs/\YM8 after msg stop.

Definition Yiro {F}(start:state 64 F)lower bo arr pl rows n bs ws msg tx log buf dir floor fence first(base:word 64->N->Prop) :=
forall after last frame packet stop,
let owns:=Yah base packet stop in
let registered:=fun s=>Y7 s bs tx msg fence first owns/\
Yl8 s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)in
wrapper_packet_origin start lower Yax after msg packet ->
reached QG.entry_call start Yax after ->
evaluate(Yax,after)=(Some(panSem.Return(ValWord frame)),last) ->lower<=clock last ->
(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+24<dimword 64) ->
Ya after(strlit "child")frame ->Ya after(strlit "msg")msg ->
opened_child_layout after frame ->YlX after frame ->Yj after frame 112=panSem.Word msg ->
Ydc after frame msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->registered after ->
Yirn after bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ->
registered last ->Yaw after ->Yaw last.

Theorem Yirp input ctxt s0 k lower bo arr pl rows n bs ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
forall site ls msg tx log buf dir floor fence first base watch,
(w2n arr+128<=w2n buf/\w2n buf+64<=w2n tx/\w2n arr+128<=floor) ->YfpH site bs pl rows n bo arr tx log buf ws dir floor fence ->YLW site msg fence first ->YrF site msg bs ->

Yiro start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base ->
Yilb start lower bo arr pl rows n bs ws(set_locals ls(dec_clock site))msg tx log buf dir floor fence first base watch.
Proof.
intros D start U P site ls msg tx log buf dir floor fence first base watch ArrTx Seed Warm Recipient Tail en mid frame packet stop owns registered
Origin Root Run Cut Name MsgEnd Span Prefix SavedKeys(Group&Catalog)Final Links.
pose proof Group as(hp&old&fresh&warm&Ptr&Align&High&_&_&_&Room&First&
_&_&_&_&_&_&_&Fits).
destruct(Ycu _ _ _ U P)as(U' &P').
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(YeGN input ctxt s0 k lower en mid frame msg hp D U' P' Root Name
ltac:(change(w2n hp<=scratchStart)in High;lia)Ptr Align High Run Cut)
as(after&last&Visit&Exec&Time&Exit&Cur& (Child&Named) &Layout&Saved&Link&Low&Frame&Keys&Handles).
assert(OriginAfter:wrapper_packet_origin start lower Yax after msg packet).
{ destruct Origin as(originSite&originLs&ret&R&E&V&T&Local&Heap&To).
exists originSite,originLs,ret;exact(conj R(conj E(conj V(conj T(conj Local(conj Heap(Yn _ _ _ _ _ _ To Visit))))))). }
assert(PacketOwned:owns packet(w2n stop-w2n packet))by(right;auto).
assert(After:registered after).
{ refine(YgG en after _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp
(path_mapped _ _ _ _ M Root) (conj Group Catalog)PacketOwned MsgEnd Frame _ _);apply Keys;cbn;tauto. }
assert(AfterLinks:Yaw after).
{ destruct Frame as[H T A S B G Dom Byte Keep].
refine(Yf3b en after bs tx msg fence first hp hp owns hp 0 Group H T
(N.le_refl _)ltac:(lia) (or_intror eq_refl)B G Dom Byte _ Links).
intros x Bound _;exact(Keep x Bound). }
assert(SiteFrame:table_heap_frame site en packet stop)by(destruct Prefix;constructor;assumption).
assert(Names2:forall key,List.In key[strlit "bal_accounts";Yag false] ->FLOOKUP(globals after)key=FLOOKUP(globals en)key).
{ intros key[<-|[<-|[]]];apply Keys;cbn;tauto. }
destruct(YfpJ site en after bs pl rows n bo arr tx log buf ws dir floor fence msg first packet stop hp owns
Seed Warm SiteFrame Frame(fun key I=>SavedKeys key(or_intror(or_intror I)))Names2(proj1 After)PacketOwned)as(Scan&Pl&Bo).
pose proof(Yepf site en msg bs packet stop Recipient SiteFrame MsgEnd)as InEn.
pose proof(table_heap_after _ _ _ _ SiteFrame)as HpStop;pose proof(table_heap_before _ _ _ _ Frame)as Before.
unfold Yo in HpStop,Before;rewrite HpStop in Before;injection Before as<-.
pose proof(Yepf en after msg bs stop stop InEn Frame ltac:(lia))as InAfter.
pose proof(YfpK site msg fence first packet Warm(table_heap_before _ _ _ _ SiteFrame))as SeedHead.
pose proof(YfpL site en msg packet stop SeedHead SiteFrame)as EntryHead.
pose proof(YfpL en after msg stop stop EntryHead Frame)as AfterHead.
apply(Yce last mid Exit).
refine(Tail after last frame packet stop OriginAfter
(Yn _ _ _ _ _ _ Root Visit)Exec Time Cur Child Named Layout Saved Link
(Handles(Yfoy en bs tx msg fence first owns Group))MsgEnd Span After(conj Scan(conj Pl(conj Bo(conj ArrTx(conj InAfter AfterHead)))))_ AfterLinks).
exact(Yf9 mid last _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Exit)Final).
Qed.
End QzT.

Module QVO.
Import QceV QceY QlD Qab Qux Qdr.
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
Import Qir QT Qah QeZ Qf4 Qce QZ QbF Qap QaF QaC QbI QaU QQ QdG QJ Qac Qni QhH Qvu Qqy Qoy QN QbAB QlL Qxi Qad.
Open Scope N_scope.
Import QmR Qk6 Qas.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QFF Qa3 ProtectedGlobal.
Section Start.
Variable Step:S->Prop.
Hypothesis Yin4:forall x y,Yl y=Yl x ->Step x ->Step y.
Hypothesis Yirq:forall x y,mapped x ->memaddrs y=memaddrs x ->be y=be x ->
(forall k,List.In k(strlit "ws"::Yq3) ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->
(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Step x ->Step y.
Lemma Yirr(s t:S)ev rec ret:
mapped s ->Ybh s ->YF s ev ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
(forall en z r,reached(Yh guestFn_frame_start)s prologue en ->Yl en=Yl s ->
evaluate(prologue,en)=(r,z) ->Yaf r ->Step z) ->
evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->Step t.
Proof.
intros M Empty Ev Cur Fr Lo Gap Keep Run.
destruct(YS2 _ _ _(proj1 M)Run)as(en&z&before&last&Entry&C&Site&Path&Tail&End).
assert(Men:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Bind:forall r,evaluate(prologue,en)=(r,z) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\
FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec)).
{ intros r B;split.
- transitivity(FLOOKUP(globals en)(strlit "ev"));[exact(Yap _ _(proj1 active_writer_table)(prologue,en)C(proj1 prologue_keeps_active_pair)r z B)|].
rewrite(f_equal globals Entry:globals en=globals s);exact Ev.
- transitivity(FLOOKUP(globals en)(strlit "cur_cont"));[exact(Yap _ _(proj2 active_writer_table)(prologue,en)C(proj2 prologue_keeps_active_pair)r z B)|].
rewrite(f_equal globals Entry:globals en=globals s);exact Cur. }
assert(Pre:FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\Step before).
{ destruct Path as[(v&B&_&S0)|(v&handler&B&Err&S0&Ch&Catch)].
- split;[rewrite(f_equal globals S0:globals before=globals z);exact(proj2(Bind _ B))|].
exact(Yin4 z before S0(Keep en z _ Site Entry B Logic.I)).
- destruct(Yhs handler before v Ch Err Catch)as(err&ls&u&rv&_&Loc&Hand&Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:Yl st=Yl z)by exact S0.
assert(Mst:mapped st)by(change(mapped(Yl st));rewrite Hst;exact(YQ _ _ _ _ B Men)).
assert(Em:Ybh st).
{ change(Ybh(Yl st));rewrite Hst;change(YhL z(strlit "evm_empty")).
refine(Ytf _ en z _ _ _ B);change(Ybh(Yl en));rewrite Entry;exact Empty. }
destruct(Bind _ B)as(Ez&Cz).
assert(Gs:=f_equal globals Hst:globals st=globals z).
assert(V:FLOOKUP(globals st)(strlit "ev")=Some(ValWord ev))by(now rewrite Gs).
assert(R:FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec))by(now rewrite Gs).

destruct(Ytt st u ev rec err rv Mst Em V Fr R Lo Gap Loc Hand)as(Keys&Words).
destruct(YKF st u ev rec rv(proj1 Mst)V R Hand)as(_&Cu&_).
split;[rewrite(f_equal globals Res:globals before=globals u);exact Cu|].

destruct(evaluate_invariants _ _ _ _ Hand)as(D&_&Byte&_).
apply(Yin4 u before Res).
refine(Yirq st u Mst D Byte _(fun a Bound=>Words a ltac:(lia))
(Yin4 z st Hst(Keep en z _ Site Entry B eq_refl))).
intros k[<-|K].
+exact(YbG(strlit "ws")_(Ybx(strlit "ws")5)Ymy
ltac:(vm_compute;reflexivity)st u _(proj1 Mst)Hand).
+apply Keys;cbn in K|-*;tauto. }
destruct Pre as(R&Prev).
destruct(evaluate_invariants _ _ _ _ Tail)as(D&_&Byte&_).
destruct(YJD _ _ _ _ R Tail)as(G&W).
assert(Low:forall a,w2n a+8<=scratchStart ->memory last a=memory before a).
{ intros a Bound;destruct W as[->|(_&Safe)];[reflexivity|apply Safe].
intro E;subst a;rewrite Yq in Bound by(pose proof(w2n_lt ev);lia);lia.
}
apply(Yin4 last t End).
refine(Yirq before last _ D Byte _ Low Prev).
2:{ intros k _;now rewrite G. }
change(mapped(Yl before)).
destruct Path as[(v&B&_&S0)|(v&handler&B&Err&S0&Ch&Catch)].
- rewrite S0;exact(YQ _ _ _ _ B Men).
- destruct(Yhs handler before v Ch Err Catch)as(err&ls&u&rv&_&Loc&Hand&Res).
rewrite Res;apply(YQ _ _ _ _ Hand).
change(mapped(Yl handler));rewrite S0;exact(YQ _ _ _ _ B Men).
Qed.
End Start.
End QVO.

Module QUa.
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


Import Qchk Qchl Qbj QJ Qac Qab.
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


Import QuL QavR QcGf.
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
End QUa.

Module Qci8.
Import QLw QtT QzG QK0 QR9 QEp QDn QS9 Qgj QdA Qci4 QxU Qci5 QaA Qar Qaz QOB QTU Qyh Qe3 QiW Qau Qcf QZ QcR QRs Qrq Qqv QyC Qce Qam Qah Qao QAF QnK QeH QfH QnP QJ Qbw QbZ Qjs QvT Qf8 QP8 QqP QCu Qr0 Qchy QdC.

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


Import QMv QMA QuL Qn7.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QUd QVO QaU QdG QUa Qaq Qap.
Section Tail.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Done s:= (process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation live_child_cache:= (Qr0.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).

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
End Qci8.

Module Qci9.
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
Import Qci8 QuL Qr0 Qir QMv.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Driver.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qr0.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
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
End Qci9.

Module QZt.
Import Base.
Import words.
Import finite_map.
Import panLang.
Import panSem panProps.
Import QJ QG.

Open Scope N_scope.

 
Lemma Yirs {F} p(s:state 64 F)q(u:state 64 F)t:
child_run p s q u ->
evaluate(q,u) = (Some panSem.TimeOut,t) ->
fst(evaluate(p,s)) =Some panSem.TimeOut.
Proof.
intros Edge;destruct Edge;intro Timeout.
- rewrite(evaluate_eqn _ _)at 1. cbn[evaluate_body]. rewrite H,H0.
change(evaluate(p,set_locals(locals s|+ (x,val))s) =
(Some panSem.TimeOut,t))in Timeout.
rewrite(proj2(bool_decide_spec _)eq_refl). rewrite Timeout. reflexivity.
- rewrite(evaluate_eqn _ _)at 1. cbn[evaluate_body]. rewrite fix_clock_evaluate.
rewrite Timeout. reflexivity.
- rewrite(evaluate_eqn _ _)at 1. cbn[evaluate_body]. rewrite H.
assert(Fix:fix_clock s(None,u) = (None,u))by(rewrite<- H;apply fix_clock_evaluate).
rewrite Fix,Timeout. reflexivity.
- rewrite(evaluate_eqn _ _)at 1. cbn[evaluate_body]. rewrite H.
cbn[ValWord]in*.
change(evaluate(if negb(bool_decide(w=n2w 0))then p else q,s) =
(Some panSem.TimeOut,t))in Timeout.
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

Theorem Yirt {F} root(start:state 64 F)p(s:state 64 F) :
reached root start p s ->
forall t,evaluate(p,s) = (Some panSem.TimeOut,t) ->
fst(evaluate(root,start)) =Some panSem.TimeOut.
Proof.
intros Path;induction Path;intros t Timeout; [exact(f_equal fst Timeout)|].
pose proof(@Yirs F p s q u t H Timeout)as ParentTimeout.
destruct(evaluate(p,s))as[r z]eqn:Parent;cbn in ParentTimeout.
subst r. eapply IHPath. reflexivity.
Qed.

Lemma Yiru r out:
YTP r out ->r<>Some panSem.TimeOut.
Proof.
unfold YTP. destruct r as[[| | | |value|tag value|event] |];
simpl;intros Outcome Timeout;try contradiction;discriminate Timeout.
Qed.
End QZt.

Module QciA.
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

Import Qdg Qkn Qb3 Qd8 Qjv Qiv QcH QhB Qd1 Qdh Qag QbvS.


Import Qi2 QZt.

Import QbpB Q5R Qjo QaJ Qb4 Qak Qc4 Qxh QbB QmT.
Lemma Yirv {F}(head x b last:state 64 F)pc rv lower(Live:state 64 F->Prop):
let a:=Ybm(Ya5(dec_clock x))pc in
let z:=YjJ(dec_clock x)b pc in
evaluate(driver,head)=(Some(panSem.Return rv),last) ->lower<=clock last ->
QbB.driver_prefix head x ->live_history Live head x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,z) ->
evaluate(YA,a)=(None,b) ->
eval(dec_clock x)(Yba(strlit "ev")0)=Some pc ->
(forall j,~YbS(dec_clock x)z j) ->
YwL Live head a b lower.
Proof.
intros a z Driver Limit Past History On Step Call Pc NC.
assert(G:FLOOKUP(locals z)(strlit "go")=FLOOKUP(locals x)(strlit "go")).
{ unfold z,YjJ.
do 3(rewrite Yh4L by discriminate).
rewrite(YfRw(strlit "go")YA eq_refl _ _ _ Call Logic.I).
unfold a;cbn[Ybm Ya5 set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Guard:eval z Yar=eval x Yar)by(unfold Yar;cbn[eval];now rewrite G).

destruct(YeQ _ On)as(w&Test&NZ&Cl).
assert(Path:reached driver head Yca z).
{ eapply reached_child;[exact(Yck head x Past)|apply(while_next_run _ _ _ w None z Test NZ Cl Step(or_introl eq_refl))]. }
rewrite Test in Guard.
assert(Pos:clock z<>0).
{ intro Zero.
assert(Timeout:evaluate(Yca,z)=(Some panSem.TimeOut,empty_locals z)).
{ unfold Yca;rewrite evaluate_eqn;cbn[evaluate_body];rewrite Guard;cbn[ValWord].
destruct(bool_decide(w=n2w 0))eqn:Eq;[apply bool_decide_spec in Eq;contradiction|].
cbn[negb];rewrite Zero;reflexivity. }
pose proof(Yirt _ _ _ _ Path _ Timeout)as No;rewrite Driver in No;discriminate. }
pose proof(reached_child _ _ _ _ _ _ Path(while_body_run _ _ _ w Guard NZ Pos))as Next.
pose proof(YA5 _ _ _ _ Next)as Bound.
destruct(evaluate(YV,dec_clock z))as[r t]eqn:It;rewrite Driver in Bound;cbn[snd]in Bound.
pose proof(evaluate_clock _ _ _ _ It)as Time;change(clock t<=clock z-1)in Time.
assert(Again:Yao Yar z=true).
{ unfold Yao;rewrite Guard;cbn[ValWord].
destruct(bool_decide(w=n2w 0))eqn:Eq;[apply bool_decide_spec in Eq;contradiction|].
rewrite(proj2(N.eqb_neq _ _)Pos);reflexivity. }
assert(High:lower<clock z)by lia.
exists x,pc;exact(conj Past(conj History(conj On(conj Step(conj Again(conj High(conj eq_refl(conj Pc NC)))))))).
Qed.

Lemma Yirw {F}(Live:state 64 F->Prop)head a b lower:
YwL Live head a b lower ->lower+1<=clock b.
Proof.
intros(x&pc&_&_&_&_&_&High&_);change(lower<clock b)in High;lia.
Qed.
End QciA.

Module QciB.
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
Import Qci8 QuL Qr0 Qir QMv.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qci9.
Section Driver.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qr0.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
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
End QciB.

Module QciC.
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


Import Qchk Qchl Qbj QJ Qac Qab.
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


Import QuL QavR QcGf Qar QT QdC QSD QGX Qxs QaU QQ Qab QdW Qao QJ QcZB QcZ8 Qb8g QcJ QN Qaq Qad Qam QadN Qct.
Open Scope N_scope.

Import alignment.

Import Qb8f Qb4H Qb6 Qb4C QaS Qqp QQL Qchj.

Import Qcho Qbld QMA Qn7 Qir.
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
End QciC.

Module QciD.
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
Import Qci8 QuL Qr0 Qir QMv.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qci9 Qd1 Qb8j QwA Qh0 QhB QIe QciB QcI QkK.
Section Driver.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qr0.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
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
End QciD.

Module QciE.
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
Import Qci8 QuL Qr0 Qir QMv.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qci9 Qd1 Qb8j QwA Qh0 QhB QIe QciB QcI QkK QaA Qgd Qar QT QdC QbG QSD QGX Qxs QQ Qab QdW Qao QJ QfT QcZ9 QcYp QcYq Qp7 Qb8g QcJ QiI QN Qam QadN Qct.
Open Scope N_scope.

Import alignment.
Import QciC Qcho QciD QcZB.
Section Driver.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qr0.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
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
End QciE.

Module QciF.
Import Qct.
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
Import Qbfv Qb8f QY QdC Qxw QZ Qap QlS QmS QN Qas Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation T:=(state 64 HostMemory.HostMemory).


Import QOu QcZE QciE QCo Qcho Qn7 QcM QfJ Qb8g Qxs Qar Qgd QQ Qao QaI Qbp.

Lemma Yirx(x y:T)bs pl rows n bo arr tx log buf dir msg fence first floor:
mapped x ->YbM bs tx log bo arr floor ->
Yaw x ->Ym6 x bs pl rows n bo arr tx log buf msg fence first ->
cache_journal_clear x bs arr tx log ->
Yico bs pl rows n bo arr tx log buf dir msg fence first x ->
Yle x y ->
replay_data bo arr pl rows n bs msg tx log buf dir fence first y.
Proof.
intros M Bounds Links(world&item&_&Place&Cache&_&Tables)Clear Start Op.
destruct(Yicr bs pl rows n bo arr tx log buf dir msg fence first x y floor M Bounds Start Op)as(Limit&End).
destruct Op as(G&D&B&W).
destruct Bounds as(Before&After&Bo&Arr&_).
destruct Start as(_&address&prior&Prev&Fit).
pose proof(YTF x bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior Prev)as Live.
pose proof Live as(rn&_&_&N&Cap&_&_& (h&_&_&_&H&Al&Max&_&TL&MF&Fst&Limit0&_) &_).
assert(Keep:forall a,w2n a+8<=w2n h ->memory y a=memory x a).
{ intros a A;apply W;change(w2n h<=scratchStart)in Max;lia. }
split.
- refine(Yty x y bs tx msg fence first _ h h Tables _ Links).
constructor;[exact H|unfold Yo;now rewrite G|exact Al|split;[lia|exact Max]|
now rewrite G|now rewrite G|exact D|exact B|exact Keep].
- refine(conj Limit(conj _ End)).
assert(New:YaC y world item).
{ destruct Cache as(top&P&A&Top&Low&C).
exists top;refine(conj _(conj A(conj Top(conj Low _)))).
- unfold Yo;now rewrite G.
- refine(Yis x y top top world item C(N.le_refl _)_ D B _);[now rewrite G|].
intros b len a R(_&Hi);apply W.
pose proof(proj2(proj2(YkU x top world item Low C b len R))).
change(w2n top<=scratchStart)in Top;lia. }
intros w row Cy _ b len Seg Up Late.
destruct(live_cache_unique y world item w row New Cy)as(-> & ->).
pose proof(Clear world item Cache Place b len Seg Up Late)as Sep.
intros count i hp r J I Slot Hp Ready NotTx.
rewrite G,N in J;injection J as<-.
unfold Yo in Hp;rewrite G,H in Hp;injection Hp as<-.
rewrite(YeaA x y log tx h i 0 ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Keep)in Slot.
refine(Sep rn i h r N I Slot H _ _).
+pose proof Ready as(Base&Width&Wide&Content).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Yly y x h h _ _ _(table_lanes r)_ Content(N.le_refl _)Width eq_refl(eq_sym D)(eq_sym B)).
intros c k a Region(Lo&Hi);symmetry;apply Keep;pose proof(YPB y h r c k Ready Region);lia.
+intros(off&Io&S);apply NotTx;exists off;split;[exact Io|].
unfold Yj in S|-*;rewrite Keep;[exact S|].
rewrite Yq by(pose proof(w2n_lt h);cbn in Io;lia);cbn in Io;lia.
Qed.
End QciF.

Module QciG.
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
Import Qci8 QuL Qr0 Qir QMv.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qci9 Qd1 Qb8j QwA Qh0 QhB QIe QciB QcI QkK QaA Qgd Qar QT QdC QbG QSD QGX Qxs QQ Qab QdW Qao QJ QfT QcZ9 QcYp QcYq Qp7 Qb8g QcJ QiI QN Qam QadN Qct.
Open Scope N_scope.

Import alignment.
Import QciC Qcho QciD QcZB.

Import QYQ QhF QfT Qad Qn7 QcM Qb8f QvL Qchp QMA QuL QcZE Qgd.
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
End QciG.

Module QciH.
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
Import Qgd Qar Qd1 QdC QSD Qxs QQ Qac QcZ8 Qb8g Qia QN Qaq Qad Qct.
Open Scope N_scope.
Local Opaque Yi evaluate.


Import QlD QcZl QcZ6 QaS QbR Qa3 Qqp.

Import QbWX Qb8 Qb8h Qap QjB QY QcZm QcZE QJ ProtectedGlobal QU Qah QeG.
Import Qae QZ.
Lemma Yiry {F}(en sn mid:state 64 F)child
bs pl rows n bo arr tx log buf dir msg fence first floor(owns:word 64->N->Prop):
mapped en ->YbM bs tx log bo arr floor ->
Yaw en ->Ybg en child msg ->YH child ->
Yico bs pl rows n bo arr tx log buf dir msg fence first en ->
(forall b len,owns b len ->88<=w2n b/\24<=len) ->
Ye3 dir(w2n arr+128) (w2n tx)owns en ->
Yl sn=Yl en ->Ya sn(strlit "kind")(n2w 2) ->Ya sn(strlit "child")child ->
Yj sn child 160<>panSem.Word(n2w 0) ->evaluate(Ycr,sn)=(None,mid) ->
Yj mid child 160<>panSem.Word(n2w 0) /\
Ye3 dir(w2n arr+128) (w2n tx)owns mid/\Ybg mid child msg.
Proof.
intros M Bounds Links Child Fr(_&addr&prior&State&Floor)Sizes Read Eq K C NZ Run.
assert(Ms:mapped sn)by(change(mapped(Yl sn));now rewrite Eq).
destruct(YgOe sn mid child Ms K C NZ Run)as(e&last&Fe&W&Fl).
pose proof(eq_trans Fe Eq)as Frame.
assert(Me:mapped e)by(change(mapped(Yl e));now rewrite Frame).
pose proof(Yce en e Frame Links)as Le.
pose proof(YIL en e bs pl rows n bo arr tx first log(n2w 0)addr(BuilderKeyBuffer buf)msg fence first prior Frame State)as Live.
pose proof(YTF e bs pl rows n bo arr tx first log(n2w 0)addr(BuilderKeyBuffer buf)msg fence first prior Live)as Old.
destruct(YKS e last bs pl rows n bo arr tx log buf addr msg fence first floor Me Le Bounds Old W)
as(_&_&Protected&_&Pass).
split.
{ unfold Yj;rewrite(f_equal(@memory _ _)Fl:memory mid=memory last).
rewrite(proj1 Protected).
- rewrite(f_equal(@memory _ _)Fe:memory e=memory sn);exact NZ.
- change(w2n Yz)with scratchStart;destruct Fr as(L&Top&_).
rewrite Yq by(assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity);lia);lia. }
split.
2:{ exact(Ynu last mid child msg(f_equal memory Fl)
(Yf42 e last bs pl rows n bo arr tx log addr(BuilderKeyBuffer buf)msg fence first child
Old Protected Pass Fr(Ynu en e child msg(f_equal memory Frame)Child))). }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof Live as(_&_&_&_&_&_& (hp&_&_&_&H&_&Max&_&Tx&Fence&Msg&Fit&_) &_).
refine(YMb dir tx _ owns sn mid Ms(Ynv _ _ _ _ en sn Eq Read)_ Dom Byte _ _ _).
- intros h Ptr.
assert(He:Yo e h)by(change(Yo(Yl e)h);now rewrite Fe).
unfold Yo in He,H;rewrite H in He;injection He as<-.
destruct(proj2(proj2(proj2 Protected)) (w2n hp)(ex_intro _ hp(conj H(conj(N.le_refl _)Max))))as(top&Stop&G&_).
exists top;split;[change(Yo(Yl mid)top);now rewrite Fl|exact G].
- refine(Yap(strlit "bal_accounts")Yhh _(Ycr,sn)(proj1 Ms)_ _ _ Run);vm_compute;reflexivity.
- refine(Yap(Yag false)Yhh _(Ycr,sn)(proj1 Ms)_ _ _ Run);vm_compute;reflexivity.
- intros b len O _ End p Cell;destruct(Sizes b len O)as(L&Size).
assert(Below:forall q,Yo e q ->w2n b+len<=w2n q).
{ intros q Q;unfold Yo in H,Q;rewrite H in Q;injection Q as<-;lia. }
pose proof(journal_before_transaction e bs pl rows n bo arr tx log addr(BuilderKeyBuffer buf)msg fence first prior b len
Live Floor Le End)as Group.
exact(eq_trans(f_equal(fun x=>memory x p)Fl)
(eq_trans(proj2(Pass b len(fun _=>False)L Size Below Group)p Cell)(f_equal(fun x=>memory x p)Fe))).
Qed.
End QciH.

Module QciI.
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


Import Qah Qir.
Theorem Yirz {F}(en z:state 64 F)child hp err:
mapped en ->YF en child ->YH child ->
Yo en hp ->aligned 3 hp ->w2n hp<=w2n Yz ->
evaluate(Yh guestFn_create_finish,en)=(Some(Exception(strlit "EvmErr")err),z) ->
table_heap_frame en z hp hp/\
FLOOKUP(globals z)(strlit "bal_accounts")=FLOOKUP(globals en)(strlit "bal_accounts") /\
FLOOKUP(globals z)(strlit "bal_idx_accts")=FLOOKUP(globals en)(strlit "bal_idx_accts") /\
FLOOKUP(globals z)(strlit "ws")=FLOOKUP(globals en)(strlit "ws").
Proof.
intros M Active Fr Ptr Al Max Run.
set(P:=fun x:state 64 F=>table_heap_frame en x hp hp/\
FLOOKUP(globals x)(strlit "bal_accounts")=FLOOKUP(globals en)(strlit "bal_accounts") /\
FLOOKUP(globals x)(strlit "bal_idx_accts")=FLOOKUP(globals en)(strlit "bal_idx_accts")).
assert(Init:P en).
{ split;[constructor;auto;lia|auto]. }
assert(Heap:forall x,P x ->exists p,Yo x p/\aligned 3 p/\w2n p<=w2n Yz).
{ intros x(Frame&_);destruct Frame;exists hp;auto. }
assert(Transfer:forall x y p,mapped x ->table_heap_frame x y p p ->
FLOOKUP(globals y)(strlit "bal_accounts")=FLOOKUP(globals x)(strlit "bal_accounts") ->
FLOOKUP(globals y)(strlit "bal_idx_accts")=FLOOKUP(globals x)(strlit "bal_idx_accts") ->P x ->P y).
{ intros x y p Mx[X Y Ay By B T D E Keep]A I([U V _ _ B0 T0 D0 E0 Prior] &A0&I0).
assert(Eq:p=hp)by(unfold Yo in X,V;rewrite X in V;now injection V).
subst p;split;[|exact(conj(eq_trans A A0)(eq_trans I I0))].
constructor;try assumption;try congruence.
intros a End;rewrite Keep,Prior by assumption;reflexivity. }
assert(Move:forall x y,mapped x ->Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Mx Eq D E Px.
pose proof(f_equal fst Eq:memory y=memory x)as Mem;pose proof(f_equal snd Eq:globals y=globals x)as Gl.
pose proof Px as([_ Top _ _ _ _ _ _ _] &_).
apply(Transfer x y hp Mx);[constructor;[exact Top|unfold Yo;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|
now rewrite Gl|now rewrite Gl|exact D|exact E|intros a _;now rewrite Mem]|now rewrite Gl|now rewrite Gl|exact Px]. }
destruct(Yg8Y P child Fr Move Heap Transfer en z err M(conj Init Active)Run)as(Frame&A&I).
exact(conj Frame(conj A(conj I(Yap _ _(proj1 ws_pointer_after_init)
(Yh guestFn_create_finish,en)(proj1 M)eq_refl _ _ Run)))).
Qed.
End QciI.

Module QciJ.
Import Qad QuL QoA QZ Qan Qae Qap Qat QaE QhE Qb8.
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
Import Qci8 QuL Qr0 Qir QMv Qah Qbp QoA.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qci9 Qd1 Qb8j QwA Qh0 QhB QIe QciB QcI QkK.
Section Driver.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qr0.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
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
End QciJ.

Module QciK.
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

Import QciI QMf QciJ Qr0 QMv Qah Qir.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Driver.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qr0.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).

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
End QciK.

Module QciL.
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


Import Qchk Qchl Qbj QJ Qac Qab.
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


Import QuL QavR QcGf Qar QT QdC QSD QGX Qxs QaU QQ Qab QdW Qao QJ QcZB QcZ8 Qb8g QcJ QN Qaq Qad Qam QadN Qct.
Open Scope N_scope.

Import alignment.

Import Qb8f Qb4H Qb6 Qb4C QaS Qqp QQL Qchj.

Import Qcho Qbld QMA Qn7 Qir QbDE QhE Qb8 QfJ QaA.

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
End QciL.

Module QciM.
Import QU Qap QhE Qb8 Qae QlD QcZV QaC.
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
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(lo ceiling:N).
Local Abbreviation reg s:=(Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).

Theorem Yis0 z rv ch h ac sk:
mapped call ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
Ya call(strlit "child")ch ->YH ch ->
YeT call h ch ac sk ->Ybg call ch msg ->
Ye3 dir lo ceiling owns call ->
evaluate(Yh guestFn_rollback_child_access,call)=(Some(panSem.Return rv),z) ->
reg call ->reg z.
Proof.
intros M Bs Tx Msg Ch Fr Access Links(p&parts&records&zones&ix&Ptr&Frozen&Span)Run(Tables&Catalog).
destruct(YaN YI(Yh guestFn_rollback_child_access)call)as(k&Work).
destruct(YfSY call z bs tx msg fence first owns ch h ac sk rv k M Ch Fr Access Links Tables Bs Tx Msg Run Work)
as(_&Post&Keep&_&hp&old&fresh&Layout&Cold).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Keys:forall key,FLOOKUP(globals z)key=FLOOKUP(globals call)key).
{ intro key;refine(YbG key _(Ybx key 12)_ _ call z _(proj1 M)Run);vm_compute;reflexivity. }
split;[exact Post|].
pose proof(proj1 Layout)as HP;unfold Yo in Ptr,HP;rewrite HP in Ptr;injection Ptr as<-.
refine(Yidg call z bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes hp hp old fresh[ac;sk]
ceiling parts records zones ix M Catalog Layout Cold _(N.le_refl _) (Keys _) (Keys _)Dom Byte Frozen _).
- unfold Yo;rewrite Keys;exact HP.
- intros b len P a;exact(Keep b len a(proj1(Span b len P))).
Qed.
End Rollback.
End QciM.

Module QciN.
Import Qad QuL QoA QZ Qan Qae Qap Qat QaE QhE Qb8.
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
Import Qci8 QuL Qr0 Qir QMv Qah Qbp QoA.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qci9 Qd1 Qb8j QwA Qh0 QhB QIe QciB QcI QkK QT Qog QU QcR QbF Qap QakE QakF Qak QaF QaU QQ QTG Qhz QaE QdW QbD QJ QcTh QvV Q7s QcJ Qb5A Q8f QayZ Qbj QN Qaq QvN Qat Qad Qct.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import alignment.
Import QciJ.
Section Driver.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qr0.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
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
End QciN.

Module QciO.
Import Qad QuL QoA QZ Qan Qae Qap Qat QaE QhE Qb8.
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
Import Qci8 QuL Qr0 Qir QMv Qah Qbp QoA.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qci9 Qd1 Qb8j QwA Qh0 QhB QIe QciB QcI QkK QciJ QciN.
Section Driver.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qr0.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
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
End QciO.

Module QciP.
Import QlD Qgd Qct Que QciK QcK5 QadN QGX Qam QciE QdC Qar QaA QbG QciL QciM QcZU Qb8 QmF QfT QcR Qdg QbB Qbe Qag Qeo Qao Qbq Qhz Q7y QdW Q0K QMu QAA QQF Qa2 Q7s QcVf QcVd Q78 Q7T QcVe QAs QOz.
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
Import QciO QciN Qr0 QRK.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Driver.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qr0.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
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
End QciP.

Module QciQ.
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
Import QOe QwB QQ5 QQF Qa2 QC0 Qel QDz QdZ Qpt QjB QvX Qrj Qxx Qm0 QyU QBj QY QpO Qap QaF Qao Qd4 Qeo QQ Qcg QbF Qad QN QT QJ Qpe QU Qab Qaa QcX Qbz Qd8.
Open Scope N_scope.
Import QSR QhE QAs Q93 QDO QS2 QLD Qay Qat QaE Qcp Qas Qkk.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import Qk8.
Lemma Yis1 {F}(e sn:state 64 F)rec kind pm:
FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->
Yj e rec 16=panSem.Word kind ->Yj e rec 40=panSem.Word pm ->
lreach(Yh guestFn_finish_child)e Ycr sn ->
Ya sn(strlit "kind")kind/\Ya sn(strlit "msg")pm.
Proof.
intros Cur Tag Field R.
pose proof(Qa2.lr0(Yh guestFn_finish_child)e)as P.
unfold Yh in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(Yh guestFn_finish_child)e bd e)in P end.
do 11 d1 P R.
destruct(tseq _ _ _ _ _ _ _ P R)as[(E&_)|[Rl|(w&_&_&Rr)]].
- exfalso;szdiff E.
- assert(NW:forall g b,Ycr<>While g b)by(intros g b X;vm_compute in X;discriminate X).
pose proof(Yfu3 _ _ _ NW Rl)as ->.

change(FLOOKUP(globals e)(strlit "cur_cont")=Some v)in Ev;rewrite Cur in Ev;injection Ev as<-.
lazymatch type of Ev2 with eval ?s _=Some ?a=>
assert(T:a=ValWord kind)by(apply(YEn s rec 16 kind a);[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact Tag|exact Ev2])end.
subst v2.
lazymatch type of Ev3 with eval ?s _=Some ?a=>
assert(T:a=ValWord pm)by(apply(YEn s rec 40 pm a);[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact Field|exact Ev3])end.
subst v3.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity.
- exfalso;refine(Yfu1 _ _ _ _ _ Rr);vm_compute;reflexivity.
Qed.
End QciQ.

Module QciR.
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
Import QaA Qgd Qbfv QbWX Qbfw Qbfx Q3a Qbrf Qbrg Q5J Q7a Qb6 Qqp Qar QY QT QU QN5 QdC Q7V QBF QUw QjB Qcx Qxw QZ Qap Qt7 QbY QaF Qpe QkU QQ Qbn QJ Qac Qag QcZg Q7b QcZL QcZd Qb8g Q5n QcQk QcQo QeN Qjh QN Qba Qgn Qct.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Import Qgd Qar Qd1 QdC QSD Qxs QQ Qac QcZ8 Qb8g Qia QN Qaq Qad Qct.
Open Scope N_scope.
Local Opaque Yi evaluate.


Import QlD QcZl QcZ6 QaS QbR Qa3 Qqp.

Import QbWX Qb8 Qb8h Qap QjB QY QcZm QcZE QJ ProtectedGlobal QU Qah QeG.

Import QR1 QaR QOu.
Lemma Yis2(s sn en z h last t:T)child err empty
bs pl rows n bo arr tx log buf dir msg fence first floor(owns:word 64->N->Prop):
mapped s ->YH child ->YF s child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
Yaw s ->YbM bs tx log bo arr floor ->
Ybg s child msg ->
Yico bs pl rows n bo arr tx log buf dir msg fence first s ->
Y7 s bs tx msg fence first owns ->
Ye3 dir(w2n arr+128) (w2n tx)owns s ->
Yl sn=Yl s ->evaluate(Ycr,sn)=(None,t) ->
Yl en=Yl s ->
evaluate(Yh guestFn_create_finish,en)=(Some(Exception(strlit "EvmErr")(ValWord err)),z) ->
Yl h=Yl z ->Ya h(strlit "err")err ->
evaluate(Yf3T,h)=(None,last) ->Yl t=Yl last ->
Yj t child 160<>panSem.Word(n2w 0) /\
Ye3 dir(w2n arr+128) (w2n tx)owns t/\Ybg t child msg.
Proof.
intros M Fr Act Empty Links Bounds Child Start Rt Read Eq Whole Pre Run Caught Err Handler End.
destruct(Yglr s en z h child err M Act Pre Run Caught)as(NZ&Fee).
destruct(YiJG s h child bs tx msg fence first owns Fr Fee Rt)as(Rh&First&Lh&Chh).
assert(Mh:mapped h).
{ change(mapped(Yl h));rewrite Caught;apply(YQ _ _ _ _ Run).
change(mapped(Yl en));rewrite Pre;exact M. }
rewrite deposit_exception_shape in Handler.
destruct(YK6 _ _ _ _ Handler)as(u&Restore&Tail).
assert(Op:Yle s h).
{ pose proof Fee as(G&D&B&W0);exact(conj G(conj D(conj B(Y74 _ _ _ Fr Fee)))). }
destruct(Yicr bs pl rows n bo arr tx log buf dir msg fence first s h floor M Bounds Start Op)
as(_&addr&prior&State&Floor).
destruct(Ygls h u Mh Restore)as(e&w&Fe&W&Fl).
assert(Me:mapped e)by(change(mapped(Yl e));now rewrite Fe).
pose proof(Yce h e Fe(Lh Links))as Le.
pose proof(YIL h e bs pl rows n bo arr tx first log(n2w 0)addr(BuilderKeyBuffer buf)msg fence first prior Fe State)as Live.
pose proof(YTF e bs pl rows n bo arr tx first log(n2w 0)addr(BuilderKeyBuffer buf)msg fence first prior Live)as Old.
destruct(YKS e w bs pl rows n bo arr tx log buf addr msg fence first floor Me Le Bounds Old W)
as(_&_&Protected&Reserve&Pass).
pose proof(Yoy h e u(Ymx h e Fe)
(Yoy e w u Protected(Ymx w u Fl)))as High.
pose proof(YQ _ _ _ _ Restore Mh)as Mu.
pose proof(proj1 Fee)as Keys;pose proof(proj1(proj2 High))as K.
assert(Au:YF u child)by(unfold YF;rewrite K by(cbn;tauto);now rewrite Keys).
assert(Eu:FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord empty))by(rewrite K by(cbn;tauto);now rewrite Keys).
assert(Erru:Ya u(strlit "err")err)by(unfold Ya;rewrite(Ylt _ YYX eq_refl _ _ _ Restore Logic.I);exact Err).
destruct(Yglq u last child err empty Mu Fr Au Erru Eu Tail)as(G0&Flag&Keep).
split.
{ rewrite(f_equal(fun st=>Yj st child 160)End:Yj t child 160=Yj last child 160),Flag.
intro Bad;injection Bad as Eq0;exact(NZ Eq0). }
destruct(evaluate_invariants _ _ _ _ Tail)as(D&_&B&_).
assert(Change:YMH u t child).
{ refine(conj(eq_trans(f_equal(@globals _ _)End)G0)(conj(eq_trans(f_equal(@memaddrs _ _)End)D)
(conj(eq_trans(f_equal(@be _ _)End)B)_))).
intros a A;rewrite(f_equal(@memory _ _)End:memory t=memory last);exact(Keep a A). }


pose proof(Yg7 w u bs tx msg fence first owns Fl
(Reserve owns(Yg7 h e bs tx msg fence first owns Fe Rh)))as Ru.
destruct(YiJG u t child bs tx msg fence first owns Fr Change Ru)as(_&Final&_&Transfer).
split.
2:{ apply Transfer;exact(Ynu w u child msg(f_equal memory Fl)
(Yf42 e w bs pl rows n bo arr tx log addr(BuilderKeyBuffer buf)msg fence first child
Old Protected Pass Fr(Ynu h e child msg(f_equal memory Fe) (Chh Child)))). }
assert(Ms:mapped sn)by(change(mapped(Yl sn));now rewrite Eq).
destruct(evaluate_invariants _ _ _ _ Whole)as(Dom&_&Byte&_).
pose proof Live as(_&_&_&_&_&_& (hp&_&_&_&H&_&Max&_&Tx&Fence&Msg&Fit&_) &_).
refine(YMb dir tx _ owns sn t Ms(Ynv _ _ _ _ s sn Eq Read)_ Dom Byte _ _ _).
- intros low Ptr.
assert(He:Yo e low).
{ change(Yo(Yl e)low);rewrite Fe;change(Yo h low).
unfold Yo;rewrite Keys;change(Yo(Yl s)low);now rewrite<-Eq. }
unfold Yo in He,H;rewrite H in He;injection He as<-.
destruct(proj2(proj2(proj2 High)) (w2n hp)(ex_intro _ hp(conj(eq_trans(f_equal(fun g=>FLOOKUP g(strlit "heap_ptr")) (f_equal(@globals 64 _) (eq_sym Fe)))H)(conj(N.le_refl _)Max))))as(top&Stop&G&_).
exists top;split;[unfold Yo;rewrite(proj1 Change);exact Stop|exact G].
- refine(Yap(strlit "bal_accounts")Yhh _(Ycr,sn)(proj1 Ms)_ _ _ Whole);vm_compute;reflexivity.
- refine(Yap(Yag false)Yhh _(Ycr,sn)(proj1 Ms)_ _ _ Whole);vm_compute;reflexivity.
- intros b len O _ Bound p Cell.
pose proof Rt as(top&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Sizes).
destruct(Sizes b len O)as(L&Size&_).
assert(Below:forall q,Yo e q ->w2n b+len<=w2n q).
{ intros q Q;unfold Yo in H,Q;rewrite H in Q;injection Q as<-;lia. }
pose proof(journal_before_transaction e bs pl rows n bo arr tx log addr(BuilderKeyBuffer buf)msg fence first prior b len
Live Floor Le Bound)as Group.
exact(eq_trans(Final b len O p Cell)(eq_trans(f_equal(fun a=>memory a p)Fl)
(eq_trans(proj2(Pass b len(fun _=>False)L Size Below Group)p Cell)
(eq_trans(f_equal(fun a=>memory a p)Fe)(eq_trans(First b len O p Cell)(f_equal(fun a=>memory a p)(eq_sym Eq))))))).
Qed.
End QciR.

Module QciS.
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
Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Import Qb2 QbiR QbiQ QbiS QbQQ QY QT QU QZ Qap Qbh QaF QaU QQ Qu1 Qab QdA QJ QaV Qag QCo QcJ Qaa QaR Qaq QmE Qad Qbp Qct Qae.

Import Q6Q QcZS.
Lemma Yis3(en mid last:T)child message result lower
bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop):
mapped en ->YF en child ->YH child ->Y04 en child ->
Yaw en ->owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->
Ybs en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
YjI bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower Yqx ->
evaluate(Qcx.finish_body,en)=(result,last) ->lower<=clock last ->
returned_deposit en en mid child message ->
(exists target,Yj en message 32=panSem.Word target/\
w2n child+280<=w2n(message+n2w 32)%w/\YiF en bs tx msg fence first target) ->
Yj mid child 160=panSem.Word(n2w 0).
Proof.
intros M A Fr(fp&top&Fp&Sp&Le&Top)Links Owned Room Reg Publish Run Time Ret(target&Read&Above0&Held).
pose proof(proj1 Reg)as R.
pose proof R as(hp&os&fs&ws0&H&Al&Cap&_).
destruct(Yh8x en en mid child message hp Fr M A H Cap Ret)
as(c&x&y&rv&len&key&At&Debit&Mc&Mx&Fee&Size&Small&Code&Len&Addr&Cell&Bound&Heap&Gl&High&Body&Back).
pose proof(YYY en c x child _ _ Fr Fee Heap)as Step.
destruct(YgrJ en c x child _ Fee Gl High)as(Safe&W).
assert(Ax:YF x child)by(unfold YF;rewrite(proj2 Safe)by(cbn;tauto);exact A).
assert(Zero:Yj x child 160=panSem.Word(n2w 0)).
{ unfold Yj;rewrite W;[exact(proj1 Ret)| |].
all:destruct Fr as(L&Roof&_);assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity).
- rewrite Yq by lia;lia.
- intros i I Eq;apply(f_equal w2n)in Eq;cbn in I;rewrite !Yq in Eq by lia;lia. }

destruct Back as(MG&D&B).
assert(Msg:w2n child+280<=w2n(message+n2w 32)%w ->Yj x message 32=Yj en message 32).
{ intro Above;unfold Yj;apply W.
- pose proof(proj1 Fr);lia.
- intros i I Eq;apply(f_equal w2n)in Eq.
destruct Fr as(_&Roof&_);assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity).
cbn in I;rewrite(Yq child i)in Eq by lia;lia. }
assert(Tgt:YXQ bs tx msg fence first x).
{ rewrite(Msg Above0),Read in Cell;injection Cell as ->.

destruct(Yhzz en bs tx msg fence first key Held)as(wide&Tables&Query).
exists key,wide;split;[exact Addr|split;[|exact Query]].
destruct Step as[Ptr Hp Align Fit BG TG Dom Byte Older].
exact(YFz en x bs tx msg fence first _ _ wide Tables Ptr Hp Align Fit BG TG Dom Byte Older). }
assert(Rx:Ybs x bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)).
{ refine(YgG en x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M Reg Owned Room Step _ _);
rewrite Gl,(proj1 Fee),FLOOKUP_UPDATE;reflexivity. }
pose proof(YaO _ _ _ _ At)as Clock;rewrite Run,Body in Clock;cbn[snd]in Clock.
assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity).
assert(Low:scratchStart<=w2n(child+n2w 160)%w).
{ destruct Fr as(L&Roof&_);rewrite Yq by lia;lia. }
assert(Order:Y04 x(child+n2w 160)%w).
{ exists fp,top;split;[rewrite(proj2 Safe)by(cbn;tauto);exact Fp|].
split;[rewrite(proj2 Safe)by(cbn;tauto);exact Sp|].
destruct Fr as(L&Roof&_);rewrite Yq by lia;lia. }
pose proof(Publish x y hp len rv At Tgt Code Len Small Bound Body ltac:(lia)
(conj Rx(Yty en x bs tx msg fence first owns _ _ R Step Links))
_ Low Order)as(_&Keep).
unfold Yj;rewrite(f_equal fst MG:memory mid=memory y),Keep;exact Zero.
Qed.
End QciS.

Module QciT.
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
Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Import Qb2 QbiR QbiQ QbiS QbQQ QY QT QU QZ Qap Qbh QaF QaU QQ Qu1 Qab QdA QJ QaV Qag QCo QcJ Qaa QaR Qaq QmE Qad Qbp Qct Qae.

Import Q6Q QcZS.

Import QciQ QciR QciS QcZE QlD Qa2 QcK5 Qbfw Qb8 QwT.

Lemma Yis4(en sn mid last:T)child rec parent prev result lower
bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop):
YEK en child rec parent prev ->
Yi06 en bs tx msg fence first ->Y04 en child ->
YbM bs tx log bo arr floor ->
Yaw en ->Ybg en child msg ->
Yico bs pl rows n bo arr tx log buf dir msg fence first en ->
owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->
Ybs en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
Ye3 dir(w2n arr+128) (w2n tx)owns en ->
YjI bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower Yqx ->
evaluate(Qcx.finish_body,en)=(result,last) ->lower<=clock last ->
lreach Qcx.finish_body en Ycr sn ->
Yl sn=Yl en ->Ya sn(strlit "kind")(n2w 2) ->
Yj sn child 160=panSem.Word(n2w 0) ->Ya sn(strlit "child")child ->
evaluate(Ycr,sn)=(None,mid) ->Yj mid child 160<>panSem.Word(n2w 0) ->
Ye3 dir(w2n arr+128) (w2n tx)owns mid/\Ybg mid child msg.
Proof.
intros Facts(ev&slot&p&Ev&Slot&_&_&_&kind&pm&Tag&Field&Target)
Order Bounds Links Child Seed Owned Room Reg Read Publish Body Cut Lex Eq K Zero Ch Run Fail.
destruct Facts as(_&_&_&empty&_&_&_&_&_&M&A&Cur&_&_&Fr&
_&_&_&_&_&_&_&_&_&_&Empty&_).
unfold YF in Ev;rewrite A in Ev;injection Ev as<-.
rewrite Cur in Slot;injection Slot as<-.
destruct(Yis1 en sn rec kind pm Cur Tag Field Lex)as(Kind&Msg).
unfold Ya in Kind;rewrite K in Kind;injection Kind as<-.
destruct(Ygm0 _ _ _ _ _ _(Yac _ _ _ _ Lex) (proj1 M)K Ch Msg Zero Run)
as(d&done&Site&C&N&Same& [(rv&Exec&End)|(err&h&final&Exec&_&Err&H&Handler&End)]).
- exfalso;apply Fail.
assert(Z:Yj en child 160=panSem.Word(n2w 0))by(exact(eq_trans(f_equal(fun a=>Yj a child 160)(eq_sym Eq))Zero)).
refine(Yis3 en mid last child pm result lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
M A Fr Order Links Owned Room Reg Publish Body Cut _(Target eq_refl Z)).
split;[exact Z|exists d,done,rv;exact(conj Site(conj C(conj N(conj(eq_trans Same Eq)(conj Exec End))))) ].
- exact(proj2(Yis2 en sn d done h final mid child err empty bs pl rows n bo arr tx log buf dir msg fence first floor owns
M Fr A Empty Links Bounds Child Seed(proj1 Reg)Read Eq Run(eq_trans Same Eq)Exec H Err Handler End)).
Qed.
End QciT.

Module QciU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy Qir QcM QGb QbS5 Qsf QbS6 Qrf QY Qah QT7 Qet QcA QaJ QbAY QfN QaF QbM Qd5 QQ QbP Qbm Qab QJ Qac Q8O QN Qaq QG Qad Qav.
Import Qw3 QhF QHg Qfy Qia Qjg QnZ.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Local Opaque dispatcher.



Import ListNotations.

Import QEl QfJ QeN.

 
Definition Yis5 {F}(s:state 64 F) (bs a:word 64):=
w2n a+8<=w2n bs \/
exists world item b len,YaC s world item/\YnP world item b len/\YB b len a.

Lemma Yis6 {F}(s:state 64 F)bs tx msg fence first frames parent previous ws item hp:
Yo s hp ->w2n bs<=w2n msg ->w2n msg+176<=w2n hp ->
YaC s ws item ->Ycd s ws bs ->Ytb bs tx msg item ->
Ycp s bs tx msg fence first frames ->List.In(parent,previous)frames ->
YjH s bs tx msg fence first parent ->YZC msg s frames ->
(forall a,Yis5 s bs a ->w2n a+8<=w2n hp) /\
(forall base size,YcI s parent base size ->
forall a,Yis5 s bs a ->w2n a+8<=w2n base \/w2n base+size<=w2n a).
Proof.
intros Hp Bs End Live Placed Loc(owns&Reg&Held)In Log Gap.
pose proof(proj2(Yk2 s ws bs item Live Placed))as Floor.
split.
- intros a[Early|(w&q&b&len&L&R&W)];[lia|].
destruct L as(h&H&_&_&Ws&C).
unfold Yo in H,Hp;rewrite Hp in H;injection H as<-.
pose proof(proj2(proj2(YkU s hp w q Ws C b len R)))as Fit.
unfold YB in W;lia.
- intros base size Alloc a A.
assert(Above:w2n msg+176<=w2n base).
{ destruct Alloc as[Seg|(l&cap&Slot&D&K&Sm&Low&_)].
- exact(proj2(Held parent previous In base size Seg)).
- exact(proj1(Log l base cap Slot D K Sm Low)). }
destruct A as[Early|(w&q&b&len&L&R&W)];[lia|].
destruct(live_cache_unique s ws item w q Live L)as[-> ->].
unfold YB in W;destruct R as[(-> & ->)|Seg];[lia|].
destruct(proj2(proj2(Loc b len Seg)))as[High|Before];[|lia].
specialize(Gap ws item Live parent previous In base size Alloc b len Seg High).
unfold YU in Gap;lia.
Qed.
End QciU.

Module QciV.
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

Import QaA Qgd Qb6 Qar QbF Qd4 Qkz QRv QiD QaI Qaz QaQ QciU Qia Qn7 QnZ QPV.
Section Body.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.

Lemma Yis7(u z:state 64 F)child parent ls rv hp old fresh warm:
let en:=set_locals ls(dec_clock u)in
mapped u ->YH parent ->w2n child+280<=w2n parent ->
Ya u(strlit "child")child ->Ya en(strlit "child")child ->
YF u parent ->Ybh u ->Yet u bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
Yid5 bs tx msg fence first u parent ->
(forall previous,YZC msg u[(parent,previous)]) ->
Ym6 en bs pl rows n bo arr tx log buf msg fence first ->
YF8 en bs tx msg fence first hp old fresh warm owns ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
reached Ydd u(Yh guestFn_incorporate_child_on_success)en ->
evaluate(Yh guestFn_incorporate_child_on_success,en)=(Some(panSem.Return rv),z) ->
forall watch,Yg0h bs tx msg((old++fresh)++warm)parent fence watch \/Yis5 en bs watch ->memory z watch=memory en watch.
Proof.
intros en M Fr Gap Ch Ch' Ev Empty Handles(previous&rest&Pl&Cur&Pk&C&Logs)Clear(world&item&Loc&Placed&Live&_)Rows Cover Visit Run.
assert(Stack:Ya3 u parent previous)by exact(conj Ev(conj Cur(conj Empty Pl))).
assert(I:Yed u parent previous bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(conj Stack Handles).
assert(L:YV5 u bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm).
{ split;[|exact Handles].
pose proof Rows as(Ptr&Al&Max&_).
refine(YqN en u bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp hp old fresh warm
_ Ptr Al(conj(N.le_refl _)Max)eq_refl eq_refl eq_refl eq_refl(fun _ _=>eq_refl)).
destruct Rows as(H&A&Limit&BsEnd&TxEnd&Fence&Msg&Top&Bs&Ts&Bl&Tr&W&Gr&ND&Bounds).
unfold Ygl;do 13(split;[assumption|]).
split;[split;[|exact(proj2 Gr)]|exact(conj ND(fun b len S=>Bounds b len(Cover b len S)))].
intros r I0;destruct(proj1 Gr r I0)as(Ready&Sep);split;[exact Ready|].
intros b len d size S Reg;exact(Sep b len d size(Cover b len S)Reg). }
pose proof(proj1 L)as Layout;pose proof Layout as(Ptr&Al&Limit&_&Tx&FM&MF&FH&_).
destruct(Yg0l u bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first parent previous Fr Pk FM
ltac:(change(w2n hp<=scratchStart)in Limit;lia)Logs)as(Own&Floor).
pose proof Layout as(_&_&_&BsEnd&_).
assert(Single:Ycp u bs tx msg fence first[(parent,previous)]).
{ destruct C as(other&Tabs&Frames);exists other;split;[exact Tabs|].
intros p r[Eq|[]];apply(Frames p r);left;exact Eq. }
destruct(Yis6 u bs tx msg fence first[(parent,previous)]parent previous world item hp Ptr
ltac:(lia)ltac:(lia)Live Placed Loc Single(or_introl eq_refl)Logs(Clear previous))as(Fit&ApartPacket).
set(R:=fun a=>Yg0h bs tx msg((old++fresh)++warm)parent fence a \/Yis5 en bs a).
assert(Sites:YiX u parent R/\YuL u R).
{ refine(Yg0k u child parent previous bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
((parent,previous)::rest)C(or_introl eq_refl)Pk M Fr Gap Ch I Own Floor hp old fresh warm L
(Yis5 en bs)R(fun a A=>A)Fit _ _).
- intros l d cap Slot D K Sm H;apply ApartPacket;right;exists l,cap;auto 8.
- intros b len Seg;apply ApartPacket;now left. }
destruct Sites as(Log&Union).
assert(Entry:YiX en parent R).
{ destruct Log as(l&data&count&cap&Slot&Vec&Rest).
exists l,data,count,cap;exact(conj Slot(conj Vec Rest)). }
pose proof(Yf8O u bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm parent Layout Fr)as Apart.
assert(Band:forall a,R a ->w2n a+8<=w2n hp \/w2n parent<=w2n a).
{ intros a[[B|B]|A];[|left;lia|left;exact(Fit a A)].
exact(Yf8W u bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm parent Layout Fr a B). }
assert(Away:forall a,R a ->YAM parent a/\a<>(parent+n2w 96)%w).
{ intros a[[[Read| ->]|Early]|A].
{ exact(Apart a Read). }
{ split;[intros i J Eq|intro Eq];apply WORD_EQ_ADD_LCANCEL in Eq;try destruct J as[<-|[<-|[<-|[<-|[]]]]];discriminate. }
all:try pose proof(Fit a A).
all:change(w2n hp<=scratchStart)in Limit;
split;[intros i J;apply Yp5;[exact Fr|cbn in J;intuition lia|lia]|
apply Yp5;[exact Fr|lia|lia]]. }

exact(Yf8r u en z parent child hp rv R M Visit Fr Gap(proj1(proj1 I)) (proj1(proj1 I))Ch'
Ptr Limit Band(or_introl(or_introl(or_intror eq_refl)))Away Entry Union Run).
Qed.


End Body.
End QciV.

Module QciW.
Import Qbd QaI QaW Qbb Qaq Qas QaQ QU Qad QsI QTd Qb9 Qbt Qcj QbA Qa5 Q9B.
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
Import QaA Qgd Qar QY QT Qda QdC QbF8 QbAr QcGO QcR QbG Qjt Qan QZ Qap QcGa QcGc QjU Qak Qbh QaF Qaj QaC QbI QaU QQ Qe8 Qnc Qab Qai Qbn QdA Qbs QdW QdG Q4y Qaf Qao QJ QcGY Qac QCo Qchu Qchv QYg QcJ QiI QbAO Qh4 Q9B QcGZ QX7 Qaa QN Qaq QG Qad Qbp Qjy Qam QbAN Qd0 Qct.
Open Scope N_scope.
Local Abbreviation move:=(Yh guestFn_move_ether).
Import Parameters.

Import Qr0 Qchy Qn7 QqP QbKu Ql7 QaA QaR Qac.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate Yi guestAst.

Import Q9B Qb3k QCu QcGf.


Import Qd5 QRc QcCd QiD QIw Qad.

Definition Yis8(s t:S)bs tx msg(owns:word 64->N->Prop):= (forall h old fresh warm,Yo s h ->List.Forall2(YaR s bs)(block_rows++[YaF])old ->
List.Forall2(YaR s tx)tx_rows fresh ->List.Forall2(YaR s msg)message_access_rows warm ->
YcY s h owns((old++fresh)++warm) ->forall a,Yh9 bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).

Lemma Yis9(s t:S)bs tx msg fence first owns h top:
Y7 s bs tx msg fence first owns ->
Yo s h ->Yo t top ->w2n h<=w2n top ->
memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
(forall a,w2n a+8<=w2n fence ->memory t a=memory s a) ->
Yis8 s t bs tx msg owns ->
commit_rows s tx fence ->commit_rows t tx fence.
Proof.
intros R Ptr Top Span D B Ts Keep Read(Storage&bound&Hb&Seed).
destruct(Yzg s bs tx msg fence first h owns R Ptr)as(os&fs&ws&Bl&Tx&Warm&Gr&_).
pose proof(Read h os fs ws Ptr Bl Tx Warm Gr)as Rows.
pose proof R as(h0&_&_&_&H&_&_&Bt&Tf&_).
unfold Yo in Ptr,H,Hb;rewrite Ptr in H,Hb;injection H as<-;injection Hb as<-.
split.
{ refine(YC3 s t tx fence Storage D Ts _);intros;apply Keep;lia. }
exists top;split;[exact Top|refine(Yhqg t tx h top _ Span)].
apply(YUo s t tx h Seed D B).
- unfold Yj;apply Keep;rewrite Yq by(pose proof(w2n_lt h);pose proof(w2n_lt fence);lia);lia.
- intros r Cell Ready b len a Seg[Lo Hi].
assert(Member:List.In Yvy tx_rows)by(unfold Yvy,tx_rows;cbn[List.In];tauto).
destruct(Ybl s tx _ fs _ Tx Member)as(xs&q&ys&Eq& (_&Field) &_).
assert(Iq:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Gr q Iq)as(Rq&Apart).
assert(Same:q=r).
{ apply(Ya7 s h h q r Rq(YaQ s h r Ready)).
change(Yj s tx 16=Word(Yx q))in Field;congruence. }
subst q;apply Rows;right;right;right;exists r,b,len;exact(conj Iq(conj Seg(conj Lo Hi))).
Qed.

Theorem YisA(s t:S)bs tx msg fence first addresses h top frame(reg:word 64->N->Prop):
Y7 s bs tx msg fence first reg ->
Yo s h ->Yo t top ->w2n h<=w2n top ->
memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
(forall a,w2n a+8<=w2n fence ->memory t a=memory s a) ->
Yis8 s t bs tx msg reg ->Yj t frame 112=Yj s frame 112 ->
transfer_fields s msg tx fence frame addresses ->transfer_fields t msg tx fence frame addresses.
Proof.
intros R H T Span D B Ts Low Read Link(C&Slot&Src&Dst).
split;[exact(Yis9 s t bs tx msg fence first reg h top R H T Span D B Ts Low Read C)|].
split;[now rewrite Link|].
destruct(Yzg s bs tx msg fence first h reg R H)as(os&fs&ws&Bl&Tx&Warm&Gr&_).
pose proof(Read h os fs ws H Bl Tx Warm Gr)as Rows.
pose proof R as(h0&_&_&_&_&_&_&_&_&_&Bound&_).
assert(Word:forall i,i<=168 ->Yj t msg i=Yj s msg i).
{ intros i Hi;unfold Yj;apply Rows;right;right;left;unfold YB.
rewrite Yq by(pose proof(w2n_lt first);lia);lia. }
rewrite(Word 16 ltac:(lia)),(Word 32 ltac:(lia));auto.
Qed.
End QciW.

Module QciX.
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
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qas QOK QcM Ql7 Qn7 QuL Qol QhF QNQ QZT QcL.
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
End QciX.

Module QciY.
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

Import QaA Qgd Qb6 Qar QbF Qd4 Qkz QRv QiD Qaz QaQ QciV QciX Qia Qn7 QuL Qir QbR Qb56 QbAU QbAV Qb47 QbAW QcJ QaI Qas Qaq QQ QG QN QJ Qaf Qaa Qab Qao Qa2 QU QcR QY Qap Qae QaO Qad QT.
Open Scope N_scope.
Import Qb47 Qb9g QbK Qll QaF Qm0 Qah QYq QbAa Qb9p QPV QLD QZ Qax QbAX.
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
End QciY.

Module QciZ.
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
Import QOe QQF Qa2 QC0 Qel QDz QdZ Qpt QjB QvX Qxx Qm0 QBj QY QpO Qap QaF Qao Qd4 Qeo QQ Qcg QbF Qad QN QT QJ Qpe QU Qab Qaa QcX Qbz Qd8 QSR Qa0 QwB Qk8 Qac.


Import QbQG QQ5 Q29 QyU Qrj.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Lemma YisB {F}(e u:state 64 F)q args child:
FLOOKUP(globals e)(strlit "ev")=Some(ValWord child) ->
lreach(Yh guestFn_finish_child)e q u ->YN q(strlit "incorporate_child_on_success")args ->
(exists ds w,lreach(Yh guestFn_finish_child)e Yd4 ds/\
eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) ->
Yj u child 160=panSem.Word(n2w 0).
Proof.
intros Active R Here(ds0&w0z&D0&T0&C0).
pose proof(Qa2.lr0(Yh guestFn_finish_child)e)as P.
unfold Yh in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(Yh guestFn_finish_child)e bd e)in P end.
do 11 adv P R Here.
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pcr.
keepseq P R Here Create. keepseq P R Here SetEv. keepseq P R Here SetRec.
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> &_)|[Rl|(wz&_&_&Rr)]];[notsite Here| |].
2:{ exfalso;pose proof(YfB _ _ _ _ _ _ Rr Here)as I;vm_compute in I;exact I. }
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pi.
destruct(tif _ _ _ _ _ _ _ _ Pi Rl)as[(-> &_)|(gwz&Test&Pb&Rb)];[notsite Here|].
lazymatch type of P with lreach _ _ _ ?d=>pose proof(Yftu e ds0 d D0 P)as Same0;subst ds0 end.
rewrite Test in T0;injection T0 as<-;rewrite C0 in Rb,Pb.

lazymatch type of P with lreach _ _ _ ?d=>
assert(Kid:FLOOKUP(locals d)(strlit "child")=Some(ValWord child))by(rewrite(YSX e d P);exact Active)
end.
adv Pb Rb Here.
destruct(tif _ _ _ _ _ _ _ _ Pb Rb)as[(-> &_)|(aw&ATest&Pa&Ra)];[notsite Here|].
destruct(negb(bool_decide(aw=n2w 0)))eqn:Failed.
- destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> &_)|[Rx|(a&Ea&Pa1&Ra1)]];[notsite Here|exfalso;pose proof(YfB _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|exfalso;pose proof(YfB _ _ _ _ _ _ Ra1 Here)as I;vm_compute in I;exact I].
- destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> &_)|[Rx|(a&Ea&Pa1&Ra1)]];[notsite Here| |exfalso;pose proof(YfB _ _ _ _ _ _ Ra1 Here)as I;vm_compute in I;exact I].
destruct(call_leaf _ _ _ _ _ _ Rx Logic.I)as(Eq& ->).
lazymatch type of ATest with eval ?y _=_=>
assert(K:Ya y(strlit "child")child)by
(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[X|_];[vm_compute in X;discriminate X|exact Kid]);
change(eval y(Cmp asm.NotEqual(YkV 160)(panLang.Const(n2w 0)))=Some(ValWord aw))in ATest;
cbn[eval]in ATest;
destruct(eval y(YkV 160))as[[[err]| | ]|]eqn:E;try discriminate ATest;
pose proof(Ymk _ _ _ _(QU.Ybd y _ _(n2w 160)K)E)as W
end.
injection ATest as<-;cbn[word_cmp]in Failed.
destruct(bool_decide(err=n2w 0))eqn:Z.
+apply bool_decide_spec in Z;subst err;exact W.
+vm_compute in Failed;discriminate.
Qed.
End QciZ.

Module Qcia.
Import Qao.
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
Import Qgd Qar Qd1 QdC QSD Qxs QQ Qac QcZ8 Qb8g Qia QN Qaq Qad Qct.
Open Scope N_scope.
Local Opaque Yi evaluate.


Import QlD QcZm QbR Qab Qaa Qa2 QQF Qcx QjB QbQe QbQc Qbh QJa QcZn Qee QY Qcp QlF Qg6 QciZ.
Section Switch.
Context {F:Type}(dir tx:word 64)(lo:N)(owns:word 64->N->Prop).
Local Abbreviation covered:= (Ye3 dir lo(w2n tx)owns).


Lemma YisC(s t:state 64 F):
mapped s ->mapped t ->be t=be s ->memory t=memory s ->
(forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
Yaw s ->Yaw t.
Proof.
intros M X Byte Mem Keys Links bs0 tx0 B T.
pose proof(eq_trans(proj2 X)(eq_sym(proj2 M)))as Dom.
rewrite Keys in B,T by discriminate.
destruct(Links bs0 tx0 B T)as(Fl&Fields&hp&r&H& (D&Cell) &R&W).
split;[apply(YhD s t tx0 Fl);intros;unfold Yj;now rewrite Mem|split].
- intros spec I;destruct(Fields spec I)as(h&q&P&G&Ready).
exists h,q;split;[unfold Yo;rewrite Keys by discriminate;exact P|].
split;[unfold Yj;now rewrite Mem|exact(YhG s t h q Mem Dom Byte Ready)].
- exists hp,r;split;[unfold Yo;rewrite Keys by discriminate;exact H|].
split;[split;[now rewrite Dom|unfold Yj;now rewrite Mem]|exact(conj(YhG s t hp r Mem Dom Byte R)W)].
Qed.

Lemma YisD(en x:state 64 F)site args:
mapped en ->covered en ->Yaw en ->
lreach Qcx.finish_body en site x ->YN site(strlit "incorporate_child_on_success")args ->
(forall sn mid,lreach Qcx.finish_body en Ycr sn ->
Yl sn=Yl en ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals en)(strlit "ev") ->
evaluate(Ycr,sn)=(None,mid) ->memory x=memory mid ->
(forall kid,FLOOKUP(globals en)(strlit "ev")=Some(ValWord kid) ->Yj mid kid 160=panSem.Word(n2w 0)) ->
Yaw mid/\covered mid) ->
Yaw x/\covered x.
Proof.
intros M C Links At Here Pre.
pose proof(Yac _ _ _ _ At)as Path.
pose proof(path_mapped _ _ _ _ M Path)as X.
pose proof(Qbh.reached_byte_order _ _ _ _ Path)as Byte.
destruct(Yg99 en x site args At Here)as[Arm|(ds&_&Mem&_&Keys& -> &_)].
- assert(Clean:forall kid,FLOOKUP(globals en)(strlit "ev")=Some(ValWord kid) ->Yj x kid 160=panSem.Word(n2w 0)).
{ intros kid A;exact(YisB en x site args kid A At Here Arm). }
destruct(Yg9A en x site args At Here Arm)as(sn&mid&ds&v&Lex&E&Ch&Run&_&Mem&_&Keys& -> &_).
unfold Yj in Clean;cbn[set_var set_locals memory globals]in Clean;rewrite Mem in Clean.
destruct(Pre sn mid Lex E Ch Run Mem Clean)as(L&Cov).
assert(S:mapped sn)by(change(mapped(Yl sn));now rewrite E).
pose proof(YQ _ _ _ _ Run S)as Y.
assert(B:be(set_var(strlit "empty")v ds)=be mid).
{ rewrite Byte,(QJa.evaluated_byte_order _ _ _ _ Run).
exact(f_equal(@be _ _)(eq_sym E)). }
exact(conj(YisC mid(set_var(strlit "empty")v ds)Y X B Mem Keys L)(YieC dir tx lo owns mid(set_var(strlit "empty")v ds)Y X B Mem Keys Cov)).
- exact(conj(YisC en ds M X Byte Mem Keys Links)(YieC dir tx lo owns en ds M X Byte Mem Keys C)).
Qed.
End Switch.
End Qcia.

Module Qcib.
Import Qao.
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
Import Qgd Qar Qd1 QdC QSD Qxs QQ Qac QcZ8 Qb8g Qia QN Qaq Qad Qct.
Open Scope N_scope.
Local Opaque Yi evaluate.


Import QlD QcZm QbR Qab Qaa Qa2 QQF Qcx QjB QbQe QbQc Qbh QJa QcZn Qee QY Qcp QlF Qg6 QcM Qkm QnZ.
Import ListNotations.
Lemma switch_gap {F}(s t:state 64 F)msg frames:
mapped s ->mapped t ->be t=be s ->memory t=memory s ->
(forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
YZC msg s frames ->YZC msg t frames.
Proof.
intros M X Byte Mem Keys Gap w item Live p q In b len Alloc.
assert(Old:YaC s w item).
{ destruct Live as(h&H&A&Cap&Low&Ready).
exists h;split;[unfold Yo;rewrite<-Keys by discriminate;exact H|].
refine(conj A(conj Cap(conj Low(Yis t s h h w item Ready(N.le_refl _)_
(eq_trans(proj2 M)(eq_sym(proj2 X))) (eq_sym Byte)_)))).
- symmetry;apply Keys;discriminate.
- intros;now rewrite Mem. }
refine(Gap w item Old p q In b len _).
unfold YcI,Yev,Yj in*;now rewrite Mem in Alloc.
Qed.

Import QciZ.
Lemma YisE {F}(en x:state 64 F)site args rec parent msg:
mapped en ->FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) ->
Yj en rec 0=panSem.Word parent ->(forall prev,YZC msg en[(parent,prev)]) ->
lreach Qcx.finish_body en site x ->YN site(strlit "incorporate_child_on_success")args ->
(forall sn mid,lreach Qcx.finish_body en Ycr sn ->
Yl sn=Yl en ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals en)(strlit "ev") ->
evaluate(Ycr,sn)=(None,mid) ->memory x=memory mid ->
(forall kid,FLOOKUP(globals en)(strlit "ev")=Some(ValWord kid) ->Yj mid kid 160=panSem.Word(n2w 0)) ->
forall prev,YZC msg mid[(parent,prev)]) ->
forall e,FLOOKUP(globals x)(strlit "ev")=Some(ValWord e) ->forall prev,YZC msg x[(e,prev)].
Proof.
intros M Cur Slot Old At Here Pre e Active prev.
pose proof(Yac _ _ _ _ At)as Path.
pose proof(path_mapped _ _ _ _ M Path)as X.
pose proof(Qbh.reached_byte_order _ _ _ _ Path)as Byte.
destruct(Yg99 en x site args At Here)as[Arm|(ds&_&Mem&Switch&Keys& -> &_)].
- assert(Clean:forall kid,FLOOKUP(globals en)(strlit "ev")=Some(ValWord kid) ->Yj x kid 160=panSem.Word(n2w 0)).
{ intros kid A;exact(YisB en x site args kid A At Here Arm). }
destruct(Yg9A en x site args At Here Arm)as(sn&mid&ds&v&Lex&E&Ch&Run&_&Mem&Switch&Keys& -> &_).
change(FLOOKUP(globals ds)(strlit "ev")=Some(ValWord e))in Active.
rewrite(Switch rec parent Cur Slot)in Active;injection Active as<-.
unfold Yj in Clean;cbn[set_var set_locals memory globals]in Clean;rewrite Mem in Clean.
assert(S:mapped sn)by(change(mapped(Yl sn));now rewrite E).
refine(switch_gap mid _ msg _(YQ _ _ _ _ Run S)X _ Mem Keys(Pre sn mid Lex E Ch Run Mem Clean prev)).
rewrite Byte,(QJa.evaluated_byte_order _ _ _ _ Run).
exact(f_equal(@be _ _)(eq_sym E)).
- rewrite(Switch rec parent Cur Slot)in Active;injection Active as<-.
exact(switch_gap en ds msg _ M X Byte Mem Keys(Old prev)).
Qed.
End Qcib.

Module Qcic.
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
Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Import Qb2 QbiR QbiQ QbiS QbQQ QY QT QU QZ Qap Qbh QaF QaU QQ Qu1 Qab QdA QJ QaV Qag QCo QcJ Qaa QaR Qaq QmE Qad Qbp Qct Qae.

Import Q6Q QcZS.

Import QciQ QciR QciS QcZE QlD Qa2 QcK5 Qbfw Qb8 QwT.

Import QciH Qbfx.

Lemma YisF(en sn mid:T)child rec parent prev
bs pl rows n bo arr tx log buf dir floor msg fence first(owns:word 64->N->Prop):
YEK en child rec parent prev ->
Yi06 en bs tx msg fence first ->
YbM bs tx log bo arr floor ->
Yaw en ->Ybg en child msg ->
Yico bs pl rows n bo arr tx log buf dir msg fence first en ->
Y7 en bs tx msg fence first owns ->
(forall b len,owns b len ->88<=w2n b/\24<=len) ->
Ye3 dir(w2n arr+128) (w2n tx)owns en ->
lreach Qcx.finish_body en Ycr sn ->
Yl sn=Yl en ->Ya sn(strlit "kind")(n2w 2) ->
Ya sn(strlit "child")child ->
evaluate(Ycr,sn)=(None,mid) ->Yj mid child 160=panSem.Word(n2w 0) ->
exists message,returned_deposit en en mid child message/\
(exists target,Yj en message 32=panSem.Word target/\
w2n child+280<=w2n(message+n2w 32)%w/\YiF en bs tx msg fence first target).
Proof.
intros Facts(ev&slot&p&Ev&Slot&_&_&_&kind&pm&Tag&Field&Target)
Bounds Links Child Seed Tables Sizes Read Lex Eq K Ch Run Clean.
destruct Facts as(_&_&_&empty&_&_&_&_&_&M&A&Cur&_&_&Fr&
_&_&_&_&_&_&_&_&_&_&Empty&_).
unfold YF in Ev;rewrite A in Ev;injection Ev as<-.
rewrite Cur in Slot;injection Slot as<-.
destruct(Yis1 en sn rec kind pm Cur Tag Field Lex)as(Kind&Msg).
unfold Ya in Kind;rewrite K in Kind;injection Kind as<-.
destruct(classic(Yj sn child 160=panSem.Word(n2w 0)))as[Zero|Dirty].
2:{ exfalso;exact(proj1(Yiry en sn mid child bs pl rows n bo arr tx log buf dir msg fence first floor owns
M Bounds Links Child Fr Seed Sizes Read Eq K Ch Dirty Run)Clean). }
destruct(Ygm0 _ _ _ _ _ _(Yac _ _ _ _ Lex) (proj1 M)K Ch Msg Zero Run)
as(d&done&Site&C&N&Same& [(rv&Exec&End)|(err&h&final&Exec&_&Err&H&Handler&End)]).
- assert(Z:Yj en child 160=panSem.Word(n2w 0))by(exact(eq_trans(f_equal(fun a=>Yj a child 160)(eq_sym Eq))Zero)).
exists pm;split;[|exact(Target eq_refl Z)].
split;[exact Z|exists d,done,rv;exact(conj Site(conj C(conj N(conj(eq_trans Same Eq)(conj Exec End))))) ].
- exfalso;exact(proj1(Yis2 en sn d done h final mid child err empty bs pl rows n bo arr tx log buf dir msg fence first floor owns
M Fr A Empty Links Bounds Child Seed Tables Read Eq Run(eq_trans Same Eq)Exec H Err Handler End)Clean).
Qed.
End Qcic.

Module Qcid.
Import QcZO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA Qgd Qar QT QU QdC QbG Qjd QQ Qab QbLC QdA QJ QaV QcZN QCo Q12 QcGI QcJ QiI Qaa QN Qaq Qbp QaW Qct.
Open Scope N_scope.

Import alignment.
Local Opaque evaluate Yi guestAst.

Section Updates.
Context {F:Type}(root:prog 64)(entry:state 64 F)(lower:N)
(bs pl rows count bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet stop:word 64)
(owns:word 64->N->Prop) (watch:word 64).
Let bytes:=w2n stop-w2n packet.
Local Abbreviation Good o s:=(Ybs s bs pl rows count bo arr tx log buf ws dir floor msg fence first o packet bytes/\Yaw s).

Lemma YisG:
mapped entry ->
(forall b n,Yah(YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b n ->owns b n) ->
YbM bs tx log bo arr floor ->Ybt entry log ->
YUG root ->w2n msg+176<=w2n packet ->
forall b l,owns b l ->w2n watch+8<=w2n bs ->YB b l watch ->
YXo root entry lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop owns watch ->
YidM root entry lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet bytes owns watch.
Proof.
intros M Base Geo J Stable Room base len0 Owned0 Low Cell Accounts.
intros call site fin hash ptr len value At(key&Address&OwnedKey)Path H Hash Al Code Len Addr Small Bound top Fit Hp Exec End Init Links.
set(wide:=Yah owns hash top).
set(reg:=fun st:state 64 F=>Ybs st bs pl rows count bo arr tx log buf ws dir floor msg fence first wide packet bytes).
set(P:=fun x=> (reg x/\Yaw x) /\memory x watch=memory site watch).
assert(Ms:mapped site)by exact(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ At Path)).
assert(Owned:wide packet bytes)by(left;apply Base;right;auto).
assert(Query:Yb5 20 wide key).
{ destruct OwnedKey as(BoundKey&Words);split;[exact BoundKey|].
intros a Read;destruct(Words a Read)as(b&n&O&FitW);exists b,n;exact(conj(or_introl O)FitW). }
assert(SiteAddress:Ya site(strlit "addr")key)by(unfold Ya;rewrite Addr;exact Address).
refine(proj2(Yfsm site P tx ptr len hash Ms _ _ _ _ _ fin value _ Hash Code Len Exec(conj(conj Init Links)eq_refl))).
- intros x y E((R&W) &Prev);split;[|now rewrite(f_equal memory E:memory y=memory x)];split;[exact(Yf9 x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(Yce x y E W).
- intros x((((hp&os&fs&ws0&Ptr&Ali&Max&_) &_) &_) &_);exists hp;auto.
- intros x y hp next Mx Frame Keys((R&W) &Prev);split.
2:{ pose proof(proj1 R)as(h&os&fs&ws0&Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
pose proof(eq_trans(eq_sym Ptr)(table_heap_before _ _ _ _ Frame))as Eq;injection Eq as<-.
rewrite(table_older_words _ _ _ _ Frame);[exact Prev|pose proof(Fits base len0(or_introl Owned0));destruct Cell;lia]. }
split.
+refine(YgG x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp next Mx R Owned Room Frame _ _);apply Keys;cbn;tauto.
+exact(Yty x y bs tx msg fence first wide hp next(proj1 R)Frame W).
- intros x out v tab desc Visit Tab Key Val Slot((R&Prev) &Word0)Run.
pose proof(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Path Visit))as To.
assert(Q:Yb5 32 wide hash).
{ split;[pose proof(w2n_lt top);lia|intros a W;exists hash,(w2n top-w2n hash);split;[right;auto|]].
apply(YXV hash top hash 32 Al(Ylo _ _) (N.le_refl _)Fit a W). }
pose proof(Ymb root entry _ x log(proj1 M)Stable To J)as Names.
destruct(YidO x out bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide Y4N tab hash desc v
(path_mapped _ _ _ _ M To) (fun b n B=>or_introl(Base b n B))Names Geo ltac:(unfold tx_rows,Y4N;cbn[List.In];tauto)
ltac:(unfold Y4N;cbn;lia)Slot ltac:(vm_compute;intuition discriminate)Q Tab Key Val R Run Prev)as(Rt&L&Cells).
split;[exact(conj Rt L)|].
rewrite(Cells base len0 watch(or_introl Owned0)Cell);[exact Word0|destruct Geo as(BL&_);lia].
- intros body x out v Kind Visit K(R&Word0)Run;pose proof(YaO _ _ _ _ Visit)as T;rewrite Exec,Run in T;cbn[snd]in T.
pose proof(K key SiteAddress)as Name.
destruct(Accounts wide(fun b n O=>or_introl O)body x out v key Kind
(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Path Visit))Name Query R Run ltac:(lia))as(New&Keep).
exact(conj New(eq_trans Keep Word0)).
- destruct(proj1 Init)as(h&os&fs&ws0&_&_&_&_&_&_&_&_&_&Ts&_);exact Ts.
Qed.
End Updates.
End Qcid.

Module Qcie.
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
Import QaA QgG Qgd QgZ Qar QY QT QSg QdC QbG QdI QZ QQ QXM Qab QaV Qac QCo Q3J QvV Q3U QcJ Q3x QiI QXE Qaq Qaz QaQ Qad Qbp QaW QB9 Qct QbKq QbLW QaR QiD Qae.
Open Scope N_scope.
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).

Local Abbreviation mark:=(Yh guestFn_htab_set).
Local Abbreviation make_key:=(Yh guestFn_sk_make).
Local Abbreviation del:=(Yh guestFn_jdel).
Theorem YisH {F}(en t:state 64 F)lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ret:
let base:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>Ybs st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
let key:=YE bs in
mapped en ->(forall b len,base b len ->owns b len) ->w2n msg+176<=w2n packet ->
Ybt en log ->YbM bs tx log bo arr floor ->
FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord key) ->w2n key+64<=w2n arr+128 ->
forall watch,w2n watch+8<=w2n bs ->
(exists region size,owns region size/\YB region size watch) ->
reg en ->evaluate(clear_storage,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
Yaw en ->(reg t/\Yaw t) /\memory t watch=memory en watch.
Proof.
intros base reg key Map Base Room(J&Cap)Geo Buf End watch Below(region&size&Held&Piece)Init Run Cut Links.
pose proof(proj1 Map)as Code.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Base;right;auto).
assert(OwnTx:owns tx 72)by(apply Base;left;left;right;auto).
assert(OwnKey:owns key 64)by(apply Base;left;left;apply QgG.active_key_region).
pose proof Geo as(Lo&Hi&Arr&Tx&Floor).
pose proof(proj1 Init)as(h&os&fs&ws0&Ptr&_&Max&BL&TL&MF&Ff&Fh&_&Ts&_).
assert(Fit:w2n(tx+n2w 32)%w=w2n tx+32)by(rewrite Yq by(pose proof(w2n_lt h);lia);reflexivity).
assert(Low:w2n bs+80<=w2n key)by(apply YlF;lia).

set(P:=fun s:state 64 F=>reg s/\Yaw s/\Yj s tx 32=Yj en tx 32/\memory s watch=memory en watch).
enough(Result:P t)by(destruct Result as(A0&B0&_&C0);exact(conj(conj A0 B0)C0)).
refine(Yhpr en t P ret Map Run _ _ _(conj Init(conj Links(conj eq_refl eq_refl)))).
- intros s z E(R&W&Cell&Kept);split;[exact(Yf9 s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
split;[exact(Yce s z E W)|split;[|now rewrite(f_equal memory E:memory z=memory s)];change(Yj(Yl z)tx 32=Yj en tx 32);now rewrite E].
- intros s z Ms Data Dom Byte(R&W&Cell&Kept).
clear h os fs ws0 Ptr Max BL TL MF Ff Fh.
pose proof(f_equal fst Data:memory z=memory s)as Mem;pose proof(f_equal snd Data:globals z=globals s)as Gl.
pose proof(proj1 R)as(h&os&fs&ws0&Ptr&Al&Max&_).
assert(Fr:table_heap_frame s z h h).
{ constructor;[exact Ptr|unfold Yo;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros;now rewrite Mem]. }
split;[refine(YgG s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr _ _);now rewrite Gl|].
split;[exact(Yty s z bs tx msg fence first owns h h(proj1 R)Fr W)|unfold Yj;rewrite Mem;auto].
- intros b u v value Kind At Eval(R&W&Cell&Kept).
pose proof(path_mapped _ _ _ _ Map At)as Mu.
pose proof(Ym3 en u clear_storage b(or_intror(or_introl eq_refl))Code At)as Bind.
pose proof(Yp3 u bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet stop
(Yd0 u bs tx msg fence first owns base Base(proj1 R)))as Layout.
destruct Kind as[->|[->| ->]].
+destruct(Yhpv en u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns value Map Base Buf At R Eval)as(Rt&Cells).
split;[exact Rt|split;[exact(YidQ en u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns value Map Base Buf At R Eval W)|]].
split.
2:{ now rewrite(Cells region size watch Held Piece). }
unfold Yj;rewrite(Cells tx 72 _ OwnTx);[exact Cell|unfold YB;lia].
+assert(KeyName:FLOOKUP(globals u)(strlit "sk_buf")=Some(ValWord key))by(rewrite Bind;[exact Buf|cbn[transfer_table_bindings List.map List.In];tauto]).
destruct(Yjp u v key value(proj1 Mu)KeyName ltac:(pose proof(w2n_lt tx);lia)Eval)as(G&Cells).
destruct(evaluate_invariants _ _ _ _ Eval)as(D&_&B&_);split.
*assert(End52:w2n key+52<=w2n arr+128)by lia.
exact(Yhpu u v bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns key 52 Mu R
(or_intror(conj eq_refl(conj eq_refl End52)))Low ltac:(lia)OwnKey G D B Cells).
*split.
{ pose proof(proj1 R)as(hp&o&f&w&H&_).
assert(Next:Yo v hp)by(unfold Yo;now rewrite G).
refine(YMA u v bs tx msg fence first hp hp owns key 64 0(proj1 R)H Next(N.le_refl _)
ltac:(right;split;lia) (or_introl OwnKey)_ _ D B(N.le_0_l _) (or_introl eq_refl)_ W).
- now rewrite G.
- now rewrite G.
- intros a _ _ Off;apply Cells;lia. }
split;[|rewrite Cells;[exact Kept|left;lia]].
unfold Yj;rewrite Cells;[exact Cell|right;lia].
+destruct(YW7 en u tx Code At Ts)as(tab&arg&_&Slot&Tab&Arg).
assert(Field:Yj u tx 32=Word tab)by(now rewrite Cell).
assert(Names:Ybt u log)by(split;rewrite Bind;first[exact J|exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
pose proof(YaO _ _ _ _ At)as Time;rewrite Run,Eval in Time;cbn[snd]in Time.
set(spec:=Build_record_table 32 20 24 8).
destruct(YidP u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns spec tab arg value Mu Base Names Geo Room
ltac:(unfold tx_rows,spec;cbn[List.In];tauto)ltac:(vm_compute;intuition discriminate)Field
Tab Arg R Eval W)as(Rt&L&Cells).
split;[exact Rt|split;[exact L|]].
split.
2:{ rewrite(Cells region size watch Held Piece);[exact Kept|lia]. }
unfold Yj;rewrite(Cells tx 72 _ OwnTx);[exact Cell|unfold YB;lia|lia].
Qed.
End Qcie.

Module Qcif.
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
Import QaA Qgd Qar QT QFr QEP QU QdC QbG QQ Qab QdA QJ QaV QCo Q12 QcJ QiI QYR QJ5 Qad Qbp QaW QB9 Qct Qaq Qac QbKq QbLW QaR QiD Qae.
Open Scope N_scope.

Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation jset:=(Yh guestFn_jset).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Theorem YisI {F}(en t:state 64 F)lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key ret:
let base:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>Ybs st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
mapped en ->Ya en(strlit "addr")key ->Yb5 20 owns key ->
(forall b len,base b len ->owns b len) ->w2n msg+176<=w2n packet ->
Ybt en log ->YbM bs tx log bo arr floor ->
forall watch,w2n watch+8<=w2n bs ->
(exists region size,owns region size/\YB region size watch) ->
(forall u v value,reached commit en clear_storage u ->reg u ->Yaw u ->
evaluate(clear_storage,u)=(Some(panSem.Return value),v) ->lower<=clock v ->
(reg v/\Yaw v) /\memory v watch=memory u watch) ->
reg en ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
Yaw en ->(reg t/\Yaw t) /\memory t watch=memory en watch.
Proof.
intros base reg Map Key Q Base Room(J&Cap)Geo watch Below(region&size&Held&Piece)Clear Init Run Cut Links.
pose proof(proj1 Map)as Code.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Base;right;auto).
set(P:=fun s:state 64 F=>(reg s/\Yaw s) /\memory s watch=memory en watch).
refine(YZx en t P ret Map Run _ _ _(conj(conj Init Links)eq_refl)).
- intros s z E((R&W) &Kept);split;[|now rewrite(f_equal memory E:memory z=memory s)];split;[exact(Yf9 s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(Yce s z E W).
- intros s z Ms Data Dom Byte((R&W) &Kept).
pose proof(f_equal fst Data:memory z=memory s)as Mem;pose proof(f_equal snd Data:globals z=globals s)as Gl.
pose proof(proj1 R)as(h&os&fs&ws0&Ptr&Al&Max&_).
assert(Fr:table_heap_frame s z h h).
{ constructor;[exact Ptr|unfold Yo;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros;now rewrite Mem]. }
split;[|now rewrite Mem].
split;[refine(YgG s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr _ _);now rewrite Gl|].
exact(Yty s z bs tx msg fence first owns h h(proj1 R)Fr W).
- intros b u v value Kind At Eval((R&W) &Kept).
pose proof(YaO _ _ _ _ At)as Time;rewrite Run,Eval in Time;cbn[snd]in Time.
pose proof(Yp3 u bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet stop
(Yd0 u bs tx msg fence first owns base Base(proj1 R)))as Layout.
destruct Kind as[->| ->].
+pose proof(proj1 R)as(h&os&fs&ws0&Ptr&_&Max&BL&TL&MF&Ff&Fh&_&Ts&_).
destruct(YyE en u tx Code At Ts)as(tab&arg&val&_&Slot&Tab&Key0&Value).
pose proof(Yx1 en u key Code Key At)as Ku.
change(Ya u(strlit "key")key)in Ku.
pose proof(Ym3 en u commit jset(or_introl eq_refl)Code At)as Bind.
assert(Names:Ybt u log).
{ split;rewrite Bind;first[exact J|exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]. }
destruct(YidO u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns YW8 tab key val value
(path_mapped _ _ _ _ Map At)Base Names Geo ltac:(unfold tx_rows,YW8;cbn[List.In];tauto)
ltac:(unfold YW8;cbn;lia)Slot ltac:(vm_compute;intuition discriminate)
Q Tab Ku Value R Eval W)as(Rt&L&Cells).
split;[exact(conj Rt L)|].
rewrite(Cells region size watch Held Piece);[exact Kept|destruct Geo as(Above&_);lia].
+destruct(Clear u v value At R W Eval ltac:(lia))as(New&Keep);exact(conj New(eq_trans Keep Kept)).
Qed.
End Qcif.

Module Qcig.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qb3N QaA Qar QU QcG9 Qb3j QbG Qan Qaj QQ Qab Qai QdA Qaf QJ Qwy Q1e QcJ QcGA Qaa QN Qaq QG Qb3M Qd0 Qf7 Qgg Qbp Qad Qae.
Open Scope N_scope.

Import SourceSemantics.
Import panProps.

Local Opaque evaluate Yi guestAst.
Section ReadLinks.
Variable deploy:prog 64.

Theorem YisJ(Choice:YUs deploy)input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop)en mid val(watch:word 64->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=floor ->w2n pl<=w2n arr+128 ->
Ygm start deploy en ->reached QG.entry_call start deploy en ->
evaluate(deploy,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
(exists key,Ya en(strlit "addr")key/\Yb5 20 owns key) ->
(forall a,watch a ->w2n YG<=w2n a/\Ybc start a) ->
(forall a,watch a ->exists b len,owns b len/\YB b len a) ->
Ybs en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
Ybs mid bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\(forall a,watch a ->memory mid a=memory en a).
Proof.
intros D start U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included Key Bounds Cover Init.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Included;left;left;left;right;right;right;right;right;auto).
set(Q:=fun st:state 64 HostMemory.HostMemory=>forall a,watch a ->memory st a=memory en a).
assert(Updates:Yeqx en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet)owns watch deploy).
{ split.
- exact(Y6R deploy en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
watch Choice Me Included Cover Key).
- intros child x z v Kind At Ev Cut Reg.
destruct(Y0k input ctxt s0 k _ en child x pl D Origin At Nib)as(nib&Bound&Gap).
pose proof(Yn _ _ _ _ _ _ Root At)as To.
pose proof(YP _ _(proj1 M)_ _ To)as C.
split.
+exact(account_witness_mode false child input ctxt s0 k x z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ nib v owns
Kind Prefix D To Bound ltac:(lia)ltac:(lia)ltac:(lia)U P Reg Ev Cut).
+destruct(proj1 Reg)as(h&old&fresh&warm&Ptr&Align&Max&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
intros a W;destruct(Bounds a W)as(L&Order).
destruct(Y0k input ctxt s0 k _ en child x a D Origin At Order)as(nib2&Key2&Gap2).
rewrite Bound in Key2;injection Key2 as<-.
destruct(Cover a W)as(b&size&O& (Lo&Hi));pose proof(Fits _ _ O)as Fit.
pose proof(Fits packet(w2n stop-w2n packet)ltac:(apply Included;right;auto)).
destruct Kind as[->| ->].
*apply(YjQ x z a v C);[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia)Bound);try assumption;lia.
*apply(YDq x z a v C);[|exact Ev].
apply(YDG input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia)Bound);try assumption;lia.
}
destruct Updates as(Sets&Wit).
enough(Both:Q mid/\Ybs mid bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\
forall a,False ->memory mid a=memory en a)by exact(conj(proj1(proj2 Both))(proj1 Both)).
refine(Yer1 en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet)owns(fun _=>False)Room(Included _ _(or_intror(conj eq_refl eq_refl))) (fun _ H=>False_rect _ H)
deploy ltac:(destruct Choice as[->|[->| ->]];[exact deployable_body_checked|exact nonce_getter_checked|exact ProofBatch0118.QcGA.pre_getter_checked])
Q mid val _ _ _ Me Run Time _ Init(fun _ _=>eq_refl)).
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
End Qcig.

Module Qcih.
Import Qcie Qcif Qcig Qwy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA Qgd Qar QT QU QdC QbG Qjd Qan Qaj QQ QcI Qab Qai QbLC QdA QJ QaV QWr QXh QcbV QCo Q12 QcGI QcJ QiI QcG7 Qh4 QcGA Qaa QHJ QG Qad QaW Qd0 Qct Qae QDn Q35 Q3V Qaz QnS.
Open Scope N_scope.

Import alignment.
Import QZ QY.

Import QcZP QcZQ QcZO Qcc1 Qaq QN.
Local Opaque evaluate Yi guestAst.

Theorem YisK input ctxt s0 k lower root entry bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=w2n arr+128 ->w2n pl<=floor ->
(forall b n,Yah(YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b n ->owns b n) ->
w2n(YE bs)+64<=w2n arr+128 ->YbM bs tx log bo arr floor ->Ybt entry log ->
YUG root ->Ygm start root entry ->
reached QG.entry_call start root entry ->w2n msg+176<=w2n packet ->
forall region size watch,owns region size ->YB region size watch ->
w2n watch+8<=w2n bs ->w2n YG<=w2n watch ->Ybc start watch ->
YXo root entry lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop owns watch.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Base KeyEnd Geo J Stable Packet Root Room region size watch Held Cell Low Early Order.
intros wide More body x out v key Kind Get Name Query(R&Prev)Run Time.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M0 Root)as M.
assert(Sub:forall b n,Yah(YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b n ->wide b n)
by(intros b n B;apply More;exact(Base _ _ B)).
destruct Kind as[->| ->].
2:{ pose proof Get as To.
pose proof(Ymb root entry _ x log(proj1 M)Stable To J)as Names.
refine(YisI x out lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide key v
(path_mapped _ _ _ _ M To)Name Query Sub Room Names Geo watch Low(ex_intro _ region(ex_intro _ size(conj(More _ _ Held)Cell)))_ R Run Time Prev).
intros u z rv ClearAt Ru Lu ClearRun ClearTime.
pose proof(Yn _ _ _ _ _ _ To ClearAt)as AtU.
destruct Packet as(out0&Out&Sub0).
destruct(Yo0 input ctxt s0 k out0 _ u D Out(Yn _ _ _ _ _ _ Sub0 AtU))as(bs0&Bs0&Buf0).
pose proof(proj1 Ru)as(h0&os&fs&ws0&Ptr&_&_&_&_&_&_&_&Bs&_).
rewrite Bs in Bs0;injection Bs0 as<-.
pose proof(Ymb root entry _ u log(proj1 M)Stable AtU J)as Ju.
exact(YisH u z lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide rv
(path_mapped _ _ _ _ M AtU)Sub Room Ju Geo Buf0 KeyEnd watch Low(ex_intro _ region(ex_intro _ size(conj(More _ _ Held)Cell)))Ru ClearRun ClearTime Lu). }
pose proof(Yn _ _ _ _ _ _ Root Get)as To.
assert(O:Ygm start(Yh guestFn_get_account)x).
{ destruct Packet as(out0&Out&Sub0);exists out0;exact(conj Out(Yn _ _ _ _ _ _ Sub0 Get)). }
split.
- exact(YiV3 _(or_intror(or_introl eq_refl))input ctxt s0 k lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide x out v
D U P Nib Sponge Bl Floor Arr O To Run ltac:(lia)Room Sub(ex_intro _ key(conj Name Query))
(Y98 _(or_intror(or_introl eq_refl))x lower bs tx msg fence first wide key(path_mapped _ _ _ _ M0 To)
ltac:(apply Sub;left;left;left;left;auto)ltac:(apply Sub;left;left;right;auto)Name Query)R Prev).
- pose proof(proj1 R)as(h&os&fs&ws0&Ptr&_&_&_&TF&FM&_).
destruct(YisJ _(or_intror(or_introl eq_refl))input ctxt s0 k lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide x out v(fun a=>a=watch)
D U P Nib Sponge Bl Floor Arr O To Run Time Room Sub(ex_intro _ key(conj Name Query))
ltac:(intros q ->;exact(conj Early Order))ltac:(intros q ->;exists region,size;split;[apply More;exact Held|exact Cell])R)as(_&Keep).
exact(Keep watch eq_refl).
Qed.
End Qcih.

Module Qcii.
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
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qas QOK QcM Ql7 Qn7 QuL Qol QhF QNQ QZT QcL.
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
- destruct(Gap b len Seg)as[Early|Late].
+pose proof(Yda s h item b len Ready Seg).
apply Below;unfold YB in C;lia.
+exact(Upper _ Group b len a(or_intror(or_intror Seg))Late C). }
split.
+exists world,item;exact(conj Gaps(conj P(conj New(conj Journal(Frame _ Group))))).
+exists world,item,owns,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Owned(conj End(conj Work(conj P(conj New(conj Gap(conj Apart(Frame _ Tables)))))))).
Qed.
End Qcii.

Module Qcij.
Import Qcid Qcih Qchr Qir.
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


Import Qcii QciK Qr0 Qcc8 Qir Qcd Qah Qaa Qac.
Import finite_map.
Import HostMemory.

Import Q6Q Qcx Qcd Qct.
Definition YisL(start:state 64 HostMemory.HostMemory) (bs:word 64) (x y:state 64 HostMemory.HostMemory):=
Yaw y/\
FLOOKUP(globals y)(strlit "ws")=FLOOKUP(globals x)(strlit "ws") /\
(forall world,Ya9 start world ->forall a,w2n world<=w2n a ->w2n a+8<=w2n bs ->
memory y a=memory x a).

Theorem YisM input ctxt s0 k lower en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(protected:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=w2n arr+128 ->w2n pl<=floor ->
(forall b size,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b size ->protected b size) ->
w2n(YE bs)+64<=w2n arr+128 ->YbM bs tx log bo arr floor ->Ybt en log ->

Ygm start Qcx.finish_body en ->
reached QG.entry_call start Qcx.finish_body en ->w2n msg+176<=w2n packet ->
YjI bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected en lower
(YisL start bs).
Proof.
intros D start U P Nib Sponge Bl Arr Floor Protect KeyEnd Geo Names Origin Root Room
x y hp len rv At Target Code Len Small Range Exec Cut(Reg&Links).
assert(J:YUG Qcx.finish_body)by(split;reflexivity).
pose proof(YHj input ctxt s0 k lower _ en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected
D U P Nib Sponge Bl Arr Floor Protect KeyEnd Geo Names J Origin Root Room
x y hp len rv At Target Code Len Small Range Exec Cut(conj Reg Links))as(_&New).
split;[exact New|].
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root At))as Mx.
split;[exact(Yap _ _(proj1 ws_pointer_after_init)(Yh guestFn_set_code,x)(proj1 Mx)eq_refl _ _ Exec)|].
intros world(Front&_&_&nib&K&Bound)a Lo Hi.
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
End Qcij.

Module Qcik.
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
Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Import Qb2 QbiR QbiQ QbiS QbQQ QY QT QU QZ Qap Qbh QaF QaU QQ Qu1 Qab QdA QJ QaV Qag QCo QcJ Qaa QaR Qaq QmE Qad Qbp Qct Qae.

Import Q6Q QcZS Qcij Qcd QcQF.
Lemma YisN(start en mid last:T)child message result lower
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
Yaw mid/\
(forall world,Ya9 start world ->forall a,w2n world<=w2n a ->w2n a+8<=w2n bs ->
memory mid a=memory en a) /\
(forall b len,owns b len ->w2n arr+128<=w2n b ->w2n b+len<=w2n tx ->
forall a,YB b len a ->memory mid a=memory en a) /\
(forall a,w2n child+280<=w2n a ->memory mid a=memory en a).
Proof.
intros M A Fr(fp&top&Fp&Sp&Le&Top)Links Owned Room Reg Publish Upper LowKeep Run Time Ret(target&Read&Above0&Held).
pose proof(proj1 Reg)as R.
pose proof R as(hp&os&fs&ws0&H&Al&Cap&_).
destruct(Yh8x en en mid child message hp Fr M A H Cap Ret)
as(c&x&y&rv&len&key&At&Debit&Mc&Mx&Fee&Size&Small&Code&Len&Addr&Cell&Bound&Heap&Gl&High&Body&Back).
pose proof(YYY en c x child _ _ Fr Fee Heap)as Step.
destruct(YgrJ en c x child _ Fee Gl High)as(Safe&W).
assert(Ax:YF x child)by(unfold YF;rewrite(proj2 Safe)by(cbn;tauto);exact A).
destruct Back as(MG&D&B).
assert(Msg:w2n child+280<=w2n(message+n2w 32)%w ->Yj x message 32=Yj en message 32).
{ intro Above;unfold Yj;apply W.
- pose proof(proj1 Fr);lia.
- intros i I Eq;apply(f_equal w2n)in Eq.
destruct Fr as(_&Roof&_);assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity).
cbn in I;rewrite(Yq child i)in Eq by lia;lia. }
assert(Tgt:YXQ bs tx msg fence first x).
{ rewrite(Msg Above0),Read in Cell;injection Cell as ->.

destruct(Yhzz en bs tx msg fence first key Held)as(wide&Tables&Query).
exists key,wide;split;[exact Addr|split;[|exact Query]].
destruct Step as[Ptr Hp Align Fit BG TG Dom Byte Older].
exact(YFz en x bs tx msg fence first _ _ wide Tables Ptr Hp Align Fit BG TG Dom Byte Older). }
assert(Rx:Ybs x bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)).
{ refine(YgG en x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M Reg Owned Room Step _ _);
rewrite Gl,(proj1 Fee),FLOOKUP_UPDATE;reflexivity. }
pose proof(YaO _ _ _ _ At)as Clock;rewrite Run,Body in Clock;cbn[snd]in Clock.
pose proof(Yty en x bs tx msg fence first owns _ _ R Step Links)as Lx.
destruct(LowKeep x y hp len rv At Tgt Code Len Small Bound Body ltac:(lia)(conj Rx Lx))as(Ly&_&Low).
destruct(Upper x y hp len rv At Tgt Code Len Small Bound Body ltac:(lia)(conj Rx Lx))as(_&Above).
pose proof R as(h0&_&_&_&H0&_&_&BT&TF&FM&MF&FH&_).
unfold Yo in H,H0;rewrite H in H0;injection H0 as<-.
split;[exact(YG3 y mid MG D B Ly)|].
split.
- intros world Space a Lo Hi;rewrite(f_equal fst MG:memory mid=memory y), (Low world Space a Lo Hi).
exact(table_older_words _ _ _ _ Step a ltac:(lia)).
- split.
+intros b k O Early End a Fit;rewrite(f_equal fst MG:memory mid=memory y), (Above owns(proj1 Rx)b k a O Early Fit).
unfold YB in Fit;exact(table_older_words _ _ _ _ Step a ltac:(lia)).
+intros a AboveChild.
pose proof(proj1 Fr)as Base.
assert(Order:Y04 x a).
{ exists fp,top;split;[rewrite(proj2 Safe)by(cbn;tauto);exact Fp|].
split;[rewrite(proj2 Safe)by(cbn;tauto);exact Sp|lia]. }
pose proof(Publish x y hp len rv At Tgt Code Len Small Bound Body ltac:(lia)(conj Rx Lx)a ltac:(lia)Order)as(_&Keep).
rewrite(f_equal fst MG:memory mid=memory y),Keep.
apply W;[lia|].
intros i I Eq;apply(f_equal w2n)in Eq.
destruct Fr as(_&Roof&_);assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity).
cbn in I;rewrite(Yq child i)in Eq by lia;lia.
Qed.
End Qcik.

Module Qcil.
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
Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Import Qb2 QbiR QbiQ QbiS QbQQ QY QT QU QZ Qap Qbh QaF QaU QQ Qu1 Qab QdA QJ QaV Qag QCo QcJ Qaa QaR Qaq QmE Qad Qbp Qct Qae.

Import Q6Q QcZS Qcij Qcd QcQF.
Import Qcik QcQU QlD QcZm Qbld QcM QuL Qia QhF Qir QbR ProtectedGlobal Qah QjB QeG.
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
End Qcil.

Module Qcim.
Import QciH Q6n QcZE QlD QcZn QcZY QbQc Qbh QJa QciP Qgd Qct Que QciK QcK5 QadN QGX Qam QciE QdC Qar QaA QbG QciL QciM QcZU Qb8 QmF QfT QcR Qdg QbB Qbe Qag Qeo Qao Qbq Qhz Q7y QdW Q0K QMu QAA QQF Qa2 Q7s QcVf QcVd Q78 Q7T QcVe QAs QOz.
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
Import QciO QciN Qr0 QRK.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QciT Q6Q QciY QcZH Qia Qar QaA Qaz Qcia QcZI Qcib Qcic Qbfx QcK5 QmE Qcil Qcij QuL QcM.
Section Driver.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qr0.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).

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
End Qcim.

Module Qcin.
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

Example checked_stack_ws:forallb(preserves_key(strlit "ws")7)Y2M=true.
Proof. vm_compute;reflexivity. Qed.

Theorem YisO {F} stmt(s t:state 64 F)fuel r:
Yef(effect_function YcH fuel)stmt=true ->mapped s ->
evaluate(stmt,s)=(r,t) ->YaW r ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws").
Proof.
intros Static M Run Flow.
set(P:=fun x:state 64 F=>FLOOKUP(globals x)(strlit "ws")=FLOOKUP(globals s)(strlit "ws")).
assert(Transport:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Eq D B K;unfold P;rewrite(f_equal snd Eq:globals y=globals x);exact K. }
refine(Yup stmt s P Transport _(YoW stmt s P Transport YcH _ M fuel)M stmt Static s r t(reached_root _ _)eq_refl Run Flow).
intros site f args Check Here x p ls rt o z Visit Kx Enter Body Good.
pose proof(path_mapped _ _ _ _ M Visit)as Mx.
pose proof Enter as(vs&_&L&_);rewrite(proj1 Mx)in L.
exact(eq_trans(Ybx(strlit "ws")7 f((proj1(forallb_forall _ _))checked_stack_ws f(YA3 f Check))vs p ls rt L(set_locals ls(dec_clock x))z o(proj1 Mx)Body)Kx).
Qed.
End Qcin.

Module Qcio.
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

Import Qmq QlD QceT QcJ Qct Qoy Qaq Qad Qcin QciJ Qcii Qci8 Qr0 QcgO Qcd Qah Qb6 QoA.
Section Account.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(stop:word 64)(owns:word 64->N->Prop).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Variable initial:S.
Let bytes:=w2n stop-w2n packet.
Let G:=Qr0.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns initial.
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
End Qcio.

Module Qcip.
Import Qaf Qaq Qb3M Qf7 Qgg Qad.
Import HostMemory.
Import Qb8a QZ QY Qae Qcec Qcee Qwy.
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

Theorem YisP(Choice:YUs deploy)input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop)en mid val key(watch:word 64->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=floor ->w2n pl<=w2n arr+128 ->
Ygm start deploy en ->reached QG.entry_call start deploy en ->
evaluate(deploy,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
Ya en(strlit "addr")key ->
(forall(call:state 64 HostMemory.HostMemory)dst,Y7 call bs tx msg fence first owns ->Yaw call ->
(Yj call tx 8=Word dst \/Yj call bs 72=Word dst) ->Y7X call dst key) ->
(forall a,watch a ->w2n YG<=w2n a/\Ybc start a) ->
(forall a,watch a ->exists b len,owns b len/\YB b len a) ->
(forall a,watch a ->w2n a+8<=w2n packet) ->
Ybs en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
Yaw en ->Ybs mid bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yaw mid/\
(forall a,watch a ->memory mid a=memory en a).
Proof.
intros D start U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included Key Resolve Bounds Cover Before Init Links.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Included;left;left;left;right;right;right;right;right;auto).
refine((fun result=>conj(proj1(proj2 result))(conj(proj1 result)(proj2(proj2 result))))(YimS en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet)owns watch Room(Included _ _(or_intror(conj eq_refl eq_refl)))Before
deploy ltac:(destruct Choice as[->|[->| ->]];[exact deployable_body_checked|exact nonce_getter_checked|exact ProofBatch0118.QcGA.pre_getter_checked])Yaw mid val _ _ _ Me Run Time _ Init Links)).
- intros s t h top Reg Frame _ Q.
pose proof(proj1 Reg)as(h0&os&fs&ws0&Ptr&_&_&_&_&Fm&Ff&Fh&_).
pose proof(eq_trans(eq_sym Ptr)(table_heap_before _ _ _ _ Frame))as E;injection E as ->.
destruct Frame as[H T A S B G Dom Byte Keep].
exact(Yf3b s t bs tx msg fence first h top owns h 0(proj1 Reg)H T
(proj1 S)ltac:(lia) (or_intror eq_refl)B G Dom Byte(fun a Bound _=>Keep a Bound)Q).
- intros site f args x body ls rt r z ->Site Args Enter call Body Flow Cut Reg Q.
destruct(YimV deploy Choice en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key Me Included Key Resolve
site args x body ls rt r z Site Args Enter Body Flow Cut Reg Q)as(L&R&Kept).
split;[exact L|split;[exact R|]].
intros a A;destruct(Cover a A)as(b&len&O&Fit);exact(Kept b len a O Fit).
- intros child x z v Kind At Ev Cut Reg Q.
destruct(Y0k input ctxt s0 k _ en child x pl D Origin At Nib)as(nib&Bound&Gap).
exact(YiV0 child input ctxt s0 k x z lower bs tx msg fence first nib v owns Kind Prefix D
(Yn _ _ _ _ _ _ Root At)Bound ltac:(lia)U P(proj1 Reg)Ev Cut Q).
- intros child x z v Kind At Ev Cut Reg.
destruct(Y0k input ctxt s0 k _ en child x pl D Origin At Nib)as(nib&Bound&Gap).
pose proof(Yn _ _ _ _ _ _ Root At)as To.
pose proof(YP _ _(proj1 M)_ _ To)as C.
split.
+exact(account_witness_mode false child input ctxt s0 k x z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ nib v owns
Kind Prefix D To Bound ltac:(lia)ltac:(lia)ltac:(lia)U P Reg Ev Cut).
+destruct(proj1 Reg)as(h&old&fresh&warm&Ptr&Align&Max&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
intros a W;destruct(Bounds a W)as(L&Order).
destruct(Y0k input ctxt s0 k _ en child x a D Origin At Order)as(nib2&Key2&Gap2).
rewrite Bound in Key2;injection Key2 as<-.
destruct(Cover a W)as(b&size&O& (Lo&Hi));pose proof(Fits _ _ O)as Fit.
pose proof(Fits packet(w2n stop-w2n packet)ltac:(apply Included;right;auto)).
destruct Kind as[->| ->].
*apply(YjQ x z a v C);[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia)Bound);try assumption;lia.
*apply(YDq x z a v C);[|exact Ev].
apply(YDG input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia)Bound);try assumption;lia.
Qed.
End ReadLinks.
End Qcip.

Module Qciq.
Import Qcid Qcih Qchr Qir.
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


Import Qcii QciK Qr0 Qcc8 Qir Qcd Qah Qaa Qac.
Import finite_map.
Import HostMemory.

Import Qcip Qcig Q1s Qceg Qef Qfn QgL Q9q QayZ.
Theorem YisQ input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop)en mid val key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=floor ->w2n pl<=w2n arr+128 ->
Ygm start(Yh guestFn_get_account)en ->reached QG.entry_call start(Yh guestFn_get_account)en ->
evaluate((Yh guestFn_get_account),en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->

Ya en(strlit "addr")key ->w2n(YE bs)+59<=w2n tx ->Ycv bs tx msg fence first en key ->
Ybs en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
Yaw en ->Ybs mid bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yaw mid/\
(forall world,Ya9 start world ->forall a,w2n world<=w2n a ->w2n a+8<=w2n bs ->
memory mid a=memory en a).
Proof.
intros D start U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included Arg Gap Query Reg Links.
set(watch:=fun a:word 64=>exists world,Ya9 start world/\w2n world<=w2n a/\w2n a+8<=w2n bs).
assert(Bounds:forall a,watch a ->w2n YG<=w2n a/\Ybc start a).
{ intros a(world& (Front&_&_&nib&K&Bound) &Lo&Hi).
split;[lia|intros q Q;rewrite K in Q;injection Q as<-;lia]. }
assert(Cover:forall a,watch a ->exists b len,owns b len/\YB b len a).
{ intros a(world& (Front&_) &Lo&Hi).
exists(n2w 88),(w2n bs+80-88);split;[apply Included;left;left;left;right;right;right;right;right;auto|].
unfold YB;change(w2n(n2w 88:word 64))with 88.
change(2701132496<=w2n world)in Front;lia. }
assert(Before:forall a,watch a ->w2n a+8<=w2n packet).
{ intros a(world&_&_&Hi).
destruct(proj1 Reg)as(h&o&f&w&_&_&_&B&T&F&_);lia. }
destruct Query as[Sep|Created].
- destruct(YisP _(or_intror(or_introl eq_refl))input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val key watch
D U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included Arg
(fun call dst R L Slot=>YimY call bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first dst key
(Yej call bs tx msg fence first _ owns R(fun p len H=>Included p len(or_introl H)))L Gap Slot Sep)
Bounds Cover Before Reg Links)as(R&L&Keep).
split;[exact R|split;[exact L|intros world W a Lo Hi;apply Keep;exists world;auto]].
- destruct(Yima input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val key
D U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included Arg Created Reg Links)as(R&L).
split;[exact R|split;[exact L|]].
destruct Created as(Al&_&X&RX&Address).
set(wide:=fun p len=>owns p len \/X p len).
pose proof(Yid en bs tx msg fence first owns X(proj1 Reg)RX)as Both.
pose proof(YimZ en bs tx msg fence first key wide Both(or_intror Address)Al)as Held.
assert(C:forall a,watch a ->exists b len,wide b len/\YB b len a).
{ intros a W;destruct(Cover a W)as(b&l&O&Fit);exists b,l;exact(conj(or_introl O)Fit). }
intros world W a Lo Hi.
refine(proj2(YisJ _(or_intror(or_introl eq_refl))input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide en mid val watch
D U P Nib Sponge Pl Floor Arr Origin Root Run Time Room(fun p l Q=>or_introl(Included p l Q))
(ex_intro _ key(conj Arg Held))Bounds C(conj Both(proj2 Reg)))a _).
exists world;auto.
Qed.
End Qciq.

Module Qcir.
Import Qaf Qciq Qcid Qcih Qchr Qir.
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


Import Qcii QciK Qr0 Qcc8 Qir Qcd Qah Qaa Qac.
Import finite_map.
Import HostMemory.

Import Qcip Qcig Q1s Qceg Qef Qfn QgL Q9q QayZ.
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
End Qcir.

Module Qcis.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qb2z QeH QYf Q1x QaR QQ QG Qaa Qac Qab QN QT Qaf QJ QnS QbV Qaz QxE QEt Qeu QdT QAx Qjw Qak Qa8 Qaj.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import QaH Qaan Qar QaA QaI Qbj Qarz Qc6 Qgj Qb32 Qoh Qaq Qas QaW Qbb QbA Qb9 Qad QY Qa5 QZ QaQ QU QbG QlP Qbt QbQ QaO.
Import lemmas.
Import Qb6y Qau3 QqK QwF Q30 QJc QVL Qau5 QgG Qbs Qcl Qb2 Qb1 Qar QZ Qeb.
Import alignment.

Import QceR Qcem QceV QdC QcJ Qct QgZ.
Section Lookup.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 F=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let base:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Hypothesis Cover:forall b len,base b len ->owns b len.
Hypothesis Room:w2n msg+176<=w2n packet.
Hypothesis Bounds:YbM bs tx log bo arr floor.

Theorem YisR(s t:state 64 F)rv:
let key:=YE bs in
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord key) ->
w2n key+64<=w2n arr+128 ->G s ->
evaluate(body,s)=(Some(panSem.Return rv),t) ->G t/\
forall p len a,owns p len ->YB p len a ->
(w2n a+8<=w2n bs \/w2n arr+128<=w2n a) ->memory t a=memory s a.
Proof.
intros key M Sk Early Inv Run.
assert(Sub:forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len)
by(intros;apply Cover;now left).
assert(Frame:forall u v:state 64 F,mapped u ->G u ->
memory v=memory u ->globals v=globals u ->memaddrs v=memaddrs u ->be v=be u ->G v).
{ intros u v Mu T Mem Gl D B;refine(YimC u v bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes
Mu Gl D B _ Sub Early Bounds T);intros;now rewrite Mem. }
assert(Fit:w2n key+52<=dimword 64)by(destruct Bounds as(_&_&_&E&_);pose proof(w2n_lt tx);lia).
destruct(YeDU s t key rv M Sk Fit Run)
as[(Same&Dom&Byte)|(u&mid&At&K&Gl&D&B&Write&Mark&Final&Dom&Byte)].
- split;[exact(Frame s t M Inv(f_equal fst Same)(f_equal snd Same)Dom Byte)|].
intros;now rewrite(f_equal fst Same:memory t=memory s).
- pose proof(YimC s u bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes
M Gl D B Write Sub Early Bounds Inv)as Iu.
pose proof(path_mapped _ _ _ _ M At)as Mu.
destruct(proj1(proj1 Iu))as(h&os&fs&warm&_&_&_&_&_&_&_&_&_&Ts&_&Rows&_).
set(spec:=Build_record_table 40 52 56 8).
assert(Member:List.In spec tx_rows)by(cbn;tauto).
destruct(Ybl u tx _ _ spec Rows Member)as(xs&q&ys&Eq&Slot&Width&Str).
destruct(Yk9 u mid 40 "k" tx(Yx q)key(proj1 Mu)Ts Slot K Mark)
as(en&fin&r&Tab&Key&Val&Entry&Ev&Exit).
pose proof(Ytm bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns u en Entry Iu)as Ie.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Mu).
assert(Bound:Yj en tx(record_offset spec)=Word(Yx q)).
{ change(Yj(Yl en)tx 40=Word(Yx q));rewrite Entry;exact(proj2 Slot). }

pose proof(YimI bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Cover Room en Ie)as Query.
destruct(Yimk en fin bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(Yx q)key(n2w 1)r owns spec
Cover Me(proj1 Ie)(proj2 Ie)Member ltac:(cbn;tauto)Bound Query Tab Key Val Ev)as(Done&Keep).
pose proof(Ytm bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns fin mid Exit Done)as End.
assert(Mid:mapped mid).
{ destruct(evaluate_invariants _ _ _ _ Mark)as(Domain&_&_&_&_&_&Code&_);split;[rewrite Code;exact(proj1 Mu)|rewrite Domain;exact(proj2 Mu)]. }
split;[exact(Frame mid t Mid End(f_equal fst Final)(f_equal snd Final)Dom Byte)|].
intros p len a O Cell Outside.
rewrite(f_equal fst Final:memory t=memory mid),(f_equal memory Exit:memory mid=memory fin),
(Keep p len a O Cell),(f_equal memory Entry:memory en=memory u).
pose proof(proj1(proj1 Inv))as(hp&os0&fs0&wm&Ptr&_&Max&BT&TF&FM&MF&Fh&_).
pose proof(YlF bs ltac:(lia))as Above.
apply Write;unfold key in*;lia.
Qed.
End Lookup.
End Qcis.

Module Qcit.
Import Qaf Qciq Qcid Qcih Qchr Qir.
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


Import Qcii QciK Qr0 Qcc8 Qir Qcd Qah Qaa Qac.
Import finite_map.
Import HostMemory.

Import Qcip Qcig Q1s Qceg Qef Qfn QgL Q9q QayZ.

Import Qcis.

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
End Qcit.

Module Qciu.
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


Import Qcef Qcen QceR QceV QdC QcJ Qct Qwy QbG QaA Qd0 Qcir Qcit Qr0 Qci8 Qgd QRv Qfn.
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
let Live:=fun x=>Yaw x/\Qr0.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start x in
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
End Qciu.

Module Qciv.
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

Import QcgO Qmq QlD QceT QcJ Qct Qoy Qaq Qad Qcio QciJ Qcii Qr0 Qcd Qah Qb6 QoA QaI Qir Qcbd.
Section Account.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(stop:word 64)(owns:word 64->N->Prop).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Variable initial:S.
Let bytes:=w2n stop-w2n packet.
Let G:=Qr0.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns initial.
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
End Qciv.

Module Qciw.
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

Import QcgO Qcg QeG QbR Qmq QlD QceT QcJ Qct Qoy Qaq Qad Qcio QciJ Qcii Qr0 Qcd Qah Qb6 QoA QaI Qir Qcbd.
Section Account.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(stop:word 64)(owns:word 64->N->Prop).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Variable initial:S.
Let bytes:=w2n stop-w2n packet.
Let G:=Qr0.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns initial.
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
End Qciw.

Module Qcix.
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
Import QcgO Qcg QbMw QhT Qa2 QdP Qbw Qmq QlD QceT QcJ Qct Qoy Qaq Qad Qcio QciJ Qcii Qr0 Qcd Qah Qb6 QoA QaI Qir Qcbd.
Section Account.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(stop:word 64)(owns:word 64->N->Prop).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Variable initial:S.
Let bytes:=w2n stop-w2n packet.
Let CacheLive:=Qr0.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns initial.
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
End Qcix.

Module Qciy.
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

Import Qcef QSs Qg7 Qa3 QaA QbG Qd0 Qh4 Qan Qaj QT QcgT QcgO QbSC Qcio Qciu Qr0 Qciv Qciw Qcix.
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
let G:=Qr0.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in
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
End Qciy.

Module Qciz.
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
Import Qci8 QuL Qr0 Qir QMv.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QciJ QbT.
Section Driver.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qr0.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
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
End Qciz.

Module Qcj0.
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
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qcef Qceg Q1s Qwy QaA QbG Qar QcJ Qct Qd0 QceV Qmq Qoy QEo Qaz Qfn Qcg QaU QdC Qac Qb3.

Import Qcin QciJ Qcir Qr0 Qci8 QoA.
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
let CacheLive:=Qr0.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in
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
End Qcj0.

Module Qcj1.
Import Qciu QgZ QcgS QVE QdC Qa8 Qaz Qwy Qag QdB QbR.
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

Import Qcef QSs Qg7 Qa3 QaA QbG Qd0 Qh4 Qan Qaj QT QcgT QcgO QbSC Qcio Qcir Qr0.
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
End Qcj1.

Module Qcj2.
Import Qciy BBCopy QbM QgZ Qa8.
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
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qcef Qceg Q1s Qwy QaA QbG Qar QcJ Qct Qd0 QceV Qmq Qoy QEo Qaz Qfn Qcg QaU QdC Qac Qb3.

Import Qcin QciJ Qcir Qr0 Qci8 QoA.

Import Qdg QbP Qciz Qcj0 QRv QGL.


Import QjA Qcj1 QlD.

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
let G:=Qr0.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in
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
End Qcj2.

Module Qcj3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qb6 QdC Qbe QbM QcO QaL QbP QJ Qgr Qac QqW QcVR Qkm QaI QN QcWP QkC Qmh Qj1 Qkt QRv Qct Quo Qaz Qef Qan QaR Qai.
Open Scope N_scope.

Import HostMemory.
Import Qcj2 QaF Qjf QlD QlZ Qkz QbY QbB.
Local Opaque evaluate Yi guestAst.

 
Lemma YisS(start head pre:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf dir msg fence first owns(Live:state 64 HostMemory.HostMemory->Prop):
QbB.driver_prefix head pre ->Live pre ->
Yhf start head bs pl rows n bo arr tx log buf msg fence first Live pre ->
Yi4 head msg owns ->
Y7 pre bs tx msg fence first owns ->
Ye3 dir(w2n arr+128) (w2n tx)owns pre ->
(Yaw pre/\forall ev,YF pre ev ->YcB bs tx msg fence first pre ev) /\
ordinary_balance_entry pre bs pl rows n bo arr tx log buf dir msg fence first owns.
Proof.
intros Prefix LiveHere(((ev&rec&tail&root&stack&X&Nest&Spill&_) &Keys) &
(Full&Pack&Owned&_) &Targets&Journal)Query Rt Covered.
destruct(Journal Prefix LiveHere pre eq_refl)as(_&_&_&_& (e&r&aa&ak&_&_&_&Links) &Core&Caller&_).
pose proof Links as((EvA&CurA&_) &T&_).
pose proof(proj1 X)as(Ev&Cur&_).
unfold YF in EvA,Ev;rewrite Ev in EvA;injection EvA as<-.
rewrite Cur in CurA;injection CurA as<-.
assert(Chain:YaK pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
split.
- split;[exact Caller|].
intros child H;unfold YF in H;rewrite Ev in H;injection H as<-.
destruct(classic(YsM pre ev rec tail))as[Saved|Fresh].
+exact(YtT pre bs tx msg fence first ev rec tail Chain Keys Saved).
+exact(Yt7 head pre bs tx msg fence first ev owns Query Rt
(Yt8 head bs msg pre ev rec tail(proj1 Targets)Chain Fresh)).
- split;[exact Caller|split;[exact Covered|]].
destruct(proj2 Full ev rec tail Chain)as((l&Xi) &_).
pose proof(proj1(Yia start pre bs tx msg fence first Full Pack Owned))as AllRes.
exists root,stack,ev,rec,tail,l,aa,ak.
exact(conj Nest(conj(conj Xi(conj(proj2 AllRes ev rec tail Chain)(fun _ _=>eq_refl)))
(conj Links(Yh7 pre _ _ _ _ _ _ _ _ _ _ _ _ T Core)))).
Qed.
End Qcj3.

Module Qcj4.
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


Import Q6Z Qn7 QuL Qchj Ql7 Qb6 QaR Qas Qaq Qaz QaC QiD.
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
(world&item&owns&bytes&Fence&_&Owned&Size&Work&_&Live&Gap&Old&Group)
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
- intros b len Seg.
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
End Qcj4.

Module Qcj5.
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


Import Q6Z Qn7 QuL Qchj Ql7 Qb6 QaR Qas Qaq Qaz QaC QiD.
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
End Qcj5.

Module Qcj6.
Import QjT QcXE Qpu QnI QcgF QcgG QcgH Qf5 QcgI Q0o QjZ Qto QcgJ Qia QcgM Qm7 Quo QcgN Qmh Qef QdA QcgU QbM QgZ Qa8 QaU.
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

Import Qcj4 Qid Qfb Qb6 QbY Qb3 Qr0 Qci8 QcWS QcWN QcVM QcWH QcWv QcWu Qru Qir Qah QlZ Q6Z QqW QrS QkP Qs6 Qkm QeN Qet QbR7 QbP Qm7 QcRp QcPX.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import QiI QcXG Qcj5 QcUt Qc4 Qat QaE Qjo Qb4 Qak.
Definition YisT(head pre a b:S)lower:=
exists pc,let y:=YjJ(dec_clock pre)b pc in
evaluate(YV,dec_clock pre)=(None,y) /\Yao Yar y=true/\
lower+1<=clock y/\a=Ybm(Ya5(dec_clock pre))pc/\
eval(dec_clock pre)(Yba(strlit "ev")0)=Some pc/\
forall j,~YbS(dec_clock pre)y j.

Lemma YisU input ctxt s0 k lower(head pre a b:S)bs pl rows n bo arr tx log buf msg fence first owns(Live:S->Prop) (op:word 8):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start driver head ->
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
Yi4 head msg owns ->
YZk start(lower+1) ->
(forall p len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first p len ->owns p len) ->
QbB.driver_prefix head pre ->Yao Yar pre=true ->
YisT head pre a b lower ->
Live pre ->Yhf start head bs pl rows n bo arr tx log buf msg fence first Live pre ->
YhP bs pl rows n bo arr tx log buf msg fence first pre ->
reached QG.entry_call start YA a ->
eval a Yaq=Some(ValWord(w2w op)) ->
evaluate(YA,a)=(None,b) ->
~YeJ a op ->List.In(w2n op)Yfw ->List.In(w2n op)YnS ->
Y7 pre bs tx msg fence first owns ->
Y7 b bs tx msg fence first owns ->Yaw b ->
YiYJ a b bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros D start Init U P Query Launch Base Prefix On(pc&Iter&Again&High& -> &Pc&NC)
AtHead Head Storage Site Fetch Run No Writer Byte Pre Post Links.
set(y:=YjJ(dec_clock pre)b pc)in*.
destruct(YaN YI YV(dec_clock pre))as(j&W).
set(R:=fun x:S=>Y7 x bs tx msg fence first owns/\Yaw x).
assert(Tables:forall x,R x ->Y7 x bs tx msg fence first owns/\
Yam x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\Yaw x).
{ intros x(T&L);exact(conj T(conj(Yej x bs tx msg fence first _ _ T Base)L)). }
destruct Head as(Bank&Packet&Targets&Journal).
destruct(Journal Prefix AtHead pre eq_refl)as(_&_&_&_&_&_&Caller&_).
assert(Old:Yrk start bs pl rows n bo arr tx log buf msg fence first pre).
{ destruct Packet as(F&B&O&Order);exact(conj F(conj B(conj O(conj Order Storage)))). }
assert(H:Yhf start head bs pl rows n bo arr tx log buf msg fence first R pre).
{ exact(conj Bank(conj Packet(conj Targets(fun p _=>Journal p AtHead)))). }
assert(Final:R y)by(exact(conj(Ya1 b y bs tx msg fence first eq_refl owns Post)
(Yce b y eq_refl Links))).
exact(proj2(proj2(YiZl input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first owns R
D Init U P Query Tables Launch pre y j Prefix On Iter Again High W(conj Pre Caller)Final Old H
pc b op(NC j)Pc Site Fetch Run eq_refl No Writer Byte))).
Qed.
End Qcj6.

Module Qcj7.
Import Qcj5 QcXG QjT QcXE Qpu QnI QcgF QcgG QcgH Qf5 QcgI Q0o QjZ Qto QcgJ Qia QcgM Qm7 Quo QcgN Qmh Qef QdA QcgU QbM QgZ Qa8 QaU.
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

Import Qcj4 Qid Qfb Qb6 QbY Qb3 Qr0 Qci8 QcWS QcWN QcVM QcWH QcWv QcWu Qru Qir Qah QlZ Q6Z QqW QrS QkP Qs6 Qkm QeN Qet QbR7 QbP Qm7 QcRp QcPX.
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
let G:=Qr0.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in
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
End Qcj7.

Module Qcj8.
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
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import QbNn Qto Qdg QcR Qb3 Qap QaF QfT QvL QcgX QcgV Qbm.
Import lemmas.
Import asm.
Import list.
Import extra.


Import QcgY QcPX Qr0 Qia QcWI Qfy Qn7 Ql7 Qjg QV5 QhF Qfn QuL Qmq QcJ QaI Qar Qaz QaA Qaq Qad Qae Qcii QvV Qct.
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
End Qcj8.

Module Qcj9.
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
Import QaA QY QT Q1X QU QZ QaC QgO QQ Qab QJ Qac Qb2w Qkk QiX Qoh Qazx QaI QaR QN Qaq Qas QaQ Qad Qbt QaW Qae Qaz.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

 
Definition YisV {F}(s:state 64 F)bs tx(log:word 64)msg fence first addr:=
exists owns b len,Y7 s bs tx msg fence first owns/\
owns b len/\((w2n addr+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n addr) /\
~(w2n log<=w2n addr<w2n log+YJ)) /\YB b len addr.

Lemma YisW {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop addr:
Yam s bs pl rows n bo arr tx log builder msg fence first ->
Yo s hp ->Yo t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yz ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->YQA s t hp stop log ->
YisV s bs tx log msg fence first addr ->
YisV t bs tx log msg fence first addr/\memory t addr=memory s addr.
Proof.
intros R Hp Ht Al Span Before After Bs Ts Dom Byte W(owns&b&len&Rt&O&L&Cell).
pose proof(Yqu s bs tx msg fence first owns _ Rt R)as Both.
assert(Reg:YS bs pl rows n bo arr tx log builder fence first log YJ)
by(left;left;right;right;right;left;right;split;reflexivity).
split.
- exists(fun p k=>owns p k \/YS bs pl rows n bo arr tx log builder fence first p k),b,len;split.
+exact(YU4 s t bs tx msg fence first hp stop _ log Both Hp Ht Al Span Before After
(or_intror Reg)Bs Ts Dom Byte(fun a K A=>W a(or_introl K)A)).
+exact(conj(or_introl O)(conj L Cell)).
- destruct Rt as(h&_&_&_&H&_&_&_&Gap&Fm&_&_&_&_&_&_&_&_&_&Bounds).
unfold Yo in H,Hp;rewrite Hp in H;injection H as<-.
pose proof(proj2(proj2(Bounds b len O)))as End.
unfold YB in Cell;apply W;[left;lia|].
exact(proj2 L).
Qed.

Lemma YisX {F}(s t:state 64 F)bs tx log msg fence first spec tab ret addr:
YisV s bs tx log msg fence first addr ->
List.In spec tx_rows ->Yj s tx(record_offset spec)=Word tab ->
mapped s ->Ya s(strlit "t")tab ->
((exists key value,Ya s(strlit "key")key/\Ya s(strlit "value")value/\
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t)) \/
evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t)) ->
memory t addr=memory s addr.
Proof.
intros(owns&base&len&R&Own&Above&Cell)Member Field M T Body.
pose proof R as(hp&old&fresh&warm&Hp&_&Hi&_&_&_&_&_&_&_&_&Tx&_&Group&_&Bounds).
destruct(Ybl s tx tx_rows fresh spec Tx Member)as(pre&row&post&Rows&Binding).
pose proof Binding as((_&Actual) &_&_).
rewrite Field in Actual;injection Actual as Address;subst tab.
assert(Found:List.In row((old++fresh)++warm))
by(apply in_or_app;left;apply in_or_app;right;rewrite Rows;apply in_elt).
destruct(proj1 Group row Found)as(Ready&Apart).
destruct(Bounds _ _ Own)as(Lo&Size&End).
destruct Body as[(key&value&K&V&Run)|Run].
- exact(Ykj s t hp row key value ret Ready Hp Hi M T K V Run base _ _ Lo Size End
(proj1(Yfg _ _)Apart _ _ Own)Cell).
- apply(YvG s t row hp ret Ready(proj1 M)T Run).
intros(x&k&Seg&C);pose proof(Apart _ _ x k Own Seg);unfold YB,YU in*;lia.
Qed.

Lemma YisY {F} root(start s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first spec tab key ret value addr
(Map:mapped start)
(Layout:Yam s bs pl rows n bo arr tx log builder msg fence first)
(Before:w2n bs+80<=w2n log) (After:w2n log+YJ<=w2n tx)
(Log:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))
(Cap:FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbE)))
(Member:List.In spec tx_rows) (Field:Yj s tx(record_offset spec)=Word tab)
(T:Ya s(strlit "t")tab) (K:Ya s(strlit "key")key):
Ya s(strlit "value")value ->
reached root start(Yh guestFn_jset)s ->
evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->
YisV s bs tx log msg fence first addr ->memory t addr=memory s addr.
Proof.
intros Value Visit Run Item.
pose proof Layout as Tables.
pose proof Log as J.
pose proof T as Tab;pose proof K as Key.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
pose proof Tables as(hp&old&fresh&warm&Ptr&Align&Hi&_).
destruct(YDf root start s t hp log tab key value ret Ms Ptr Hi
ltac:(pose proof(w2n_lt tx);lia)J Cap Tab Key Value Visit Run)
as(en&last&v&stop&count&At&Eval&End&_&Te&Ke&V&Al&Span&_
&Names&Domain&Byte&Frame).
assert(Stop:Yo en stop)by(unfold Yo;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
destruct(YisW s en bs pl rows n bo arr tx log builder msg fence first hp stop addr
Tables Ptr Stop Al Span Before After ltac:(rewrite Names,!FLOOKUP_UPDATE;reflexivity)
ltac:(rewrite Names,!FLOOKUP_UPDATE;reflexivity)Domain Byte Frame Item)as(Next&Keep).
assert(TxEnd:w2n tx+72<=w2n hp).
{ pose proof Tables as(h&xs&ys&zs&H&A&L&Bst&TxFence&Fence&Msg&First&_).
unfold Yo in H,Ptr;rewrite Ptr in H;injection H as<-;lia. }
assert(Slot:Yj en tx(record_offset spec)=Word tab).
{ rewrite<-Field;unfold Yj;pose proof(transaction_field_fits _ Member).
apply Frame;[left|];rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
change(memory(Yl t)addr=memory s addr);rewrite End.
exact(eq_trans(YisX en last bs tx log msg fence first spec tab v addr
Next Member Slot(path_mapped _ _ _ _ Map At)Te(or_introl(ex_intro _ key(ex_intro _ value(conj Ke(conj V Eval))))))Keep).
Qed.

Lemma YisZ {F} root(start s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first spec tab key ret addr
(Map:mapped start)
(Layout:Yam s bs pl rows n bo arr tx log builder msg fence first)
(Before:w2n bs+80<=w2n log) (After:w2n log+YJ<=w2n tx)
(Log:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))
(Cap:FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbE)))
(Member:List.In spec tx_rows) (Field:Yj s tx(record_offset spec)=Word tab)
(T:Ya s(strlit "t")tab) (K:Ya s(strlit "key")key):
reached root start(Yh guestFn_jdel)s ->
evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
YisV s bs tx log msg fence first addr ->memory t addr=memory s addr.
Proof.
intros Visit Run Item.
destruct(Yect root start s t bs pl rows n bo arr tx log builder msg fence first
tab key ret Map Layout Before After Log Cap T K Visit Run)
as[Early|(en&last&v&Seen&Eval&End&Live&Table&Key&Old&_&hp&top&Ptr&Stop&Al&Span&Bs&Ts&Dom&Byte&Frame)].
- exact(f_equal(fun z=>fst z addr)Early).
- change(memory(Yl t)addr=memory s addr);rewrite End.
destruct(YisW s en bs pl rows n bo arr tx log builder msg fence first hp top addr
Layout Ptr Stop Al Span Before After Bs Ts Dom Byte Frame Item)as(Next&Keep).
exact(eq_trans(YisX en last bs tx log msg fence first spec tab v addr
Next Member(eq_trans(Old _(transaction_field_fits spec Member))Field)
(path_mapped _ _ _ _ Map Seen)Table(or_intror Eval))Keep).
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

Lemma Yisa {F}(x y:state 64 F)bs tx log msg fence first addr:
Yl y=Yl x ->YisV x bs tx log msg fence first addr ->YisV y bs tx log msg fence first addr.
Proof.
intros Eq(owns&b&n&R&Rest).
exists owns,b,n;exact(conj(Ya1 x y bs tx msg fence first Eq owns R)Rest).
Qed.

Theorem Yisb {F}(u t:state 64 F)g args b ls rt bs pl rows n bo arr tx log builder msg fence first ret addr:
YeXZ u args bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
g=strlit "jset" \/g=strlit "jdel" ->
QJ.entry_call u g args b ls rt ->
evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return ret),t) ->
YisV u bs tx log msg fence first addr ->memory t addr=memory u addr.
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
exact(YisY _ s s t bs pl rows n bo arr tx log builder msg fence first row tab key ret value addr
Ms Rs Before After J Cap Row Slot T K V(reached_root _ s)Run(Yisa u s bs tx log msg fence first addr eq_refl Item)).
- pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _(proj1 M)En QIz.YeXX)as ->.
destruct(So _ _ Dk)as([[key]| |] &K&Sh);try discriminate Sh.
exact(YisZ _ s s t bs pl rows n bo arr tx log builder msg fence first row tab key ret addr
Ms Rs Before After J Cap Row Slot T K(reached_root _ s)Run(Yisa u s bs tx log msg fence first addr eq_refl Item)).
Qed.
Theorem Yisc {F}(e u:state 64 F)q g args bs pl rows n bo arr tx log builder msg fence first b ls rt r t addr:
mapped e ->Yam e bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals e)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
FLOOKUP(globals e)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx ->
sok(params(strlit "set_transient_storage"))e ->
lreach(Yh guestFn_set_transient_storage)e q u ->YN q g args ->g=strlit "jset" \/g=strlit "jdel" ->
QJ.entry_call u g args b ls rt ->
evaluate(b,set_locals ls(dec_clock u))=(r,t) ->Yaf r ->
YisV u bs tx log msg fence first addr ->memory t addr=memory u addr.
Proof.
intros M R Before After J Cap Sk Order So L Here Kind Enter Run Flow Item.
pose proof(YeXb e u q g args bs pl rows n bo arr tx log builder msg fence first
M R Before After J Cap Sk Order So L Here Kind)as Owner.
assert(Quiet:YeH g=true)by(destruct Kind as[->| ->];vm_compute;reflexivity).
destruct(YcF u t g args b ls rt r(proj1(proj1 Owner))Quiet Enter Run Flow)
as(ret& ->).
exact(Yisb u t g args b ls rt bs pl rows n bo arr tx log builder msg fence first ret addr
Owner Before After Kind Enter Run Item).
Qed.
Definition Yisd {F}(e:state 64 F)bs tx log msg fence first addr:=
forall u t g args ret,
lreach Yz4 e(panLang.Call(Some(None,None))g args)u ->
g=strlit "jset" \/g=strlit "jdel" ->
evaluate(Seq(panLang.Call(Some(None,None))g args)(panLang.Return(panLang.Const(n2w 0))),u)=(Some(panSem.Return ret),t) ->
YisV u bs tx log msg fence first addr ->memory t addr=memory u addr.

Lemma Yise {F}(e:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr:
mapped e ->Yam e bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals e)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
FLOOKUP(globals e)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx ->
sok(params(strlit "set_transient_storage"))e ->Yisd e bs tx log msg fence first addr.
Proof.
intros M R Before After J Cap Sk Order So u t g args ret L Kind Run Item.
destruct(seq_call_ret _ _ _ _ _ _ Run)as(mid&Call&End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _<-.
destruct(YbC _ _ u mid None Call Logic.I)as(vs&b&ls&rt&v&z&A&D&Body&_& ->).
assert(En:QJ.entry_call u g args b ls rt).
{ exists vs;exact(conj A(conj D(Y2u _ _ _ _ _ Call))). }
exact(Yisc e u _ g args bs pl rows n bo arr tx log builder msg fence first b ls rt _ z addr
M R Before After J Cap Sk Order So L(conj eq_refl eq_refl)Kind En Body Logic.I Item).
Qed.

Theorem Yisf {F}(e t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret a:
mapped e ->Yam e bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals e)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
FLOOKUP(globals e)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx ->
sok(params(strlit "set_transient_storage"))e ->
evaluate(Yz4,e)=(Some(panSem.Return ret),t) ->
YisV e bs tx log msg fence first a ->memory t a=memory e a.
Proof.
intros M R Before After J Cap Sk Order So Run Item.
change(memory t a=memory e a).
pose proof(Yise e bs pl rows n bo arr tx log builder msg fence first a M R Before After J Cap Sk Order So)as Tail.
pose proof(proj1 M)as C.
destruct(So(strlit "value")(Comb[One;One;One;One])ltac:(vm_compute;reflexivity))as(vv&Lv&Sv).
destruct(shape4 vv Sv)as(w1&w2&w3&w4& ->).
pose proof R as(h&_&_&_&Hp&_&Hi&_&TxF&FM&MF&FH&_).
destruct Item as(owns&base&len&Rt&O&High&Cell).
pose proof Rt as(hh&_&_&_&Ph&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bnd).
assert(E:hh=h)by(unfold Yo in Hp,Ph;rewrite Hp in Ph;now injection Ph);subst hh.
assert(Off:w2n a+8<=w2n h).
{ pose proof(proj2(proj2(Bnd base len O)))as End;unfold YB in Cell;lia. }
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
{ change(memory z2 a=memory e a);rewrite W2;exact(W1 a(proj1 High)). }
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
assert(Item2:YisV x2 bs tx log msg fence first a).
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
assert(Item5:YisV x5 bs tx log msg fence first a).
{ exists wide,base,len;exact(conj R5(conj(or_introl O)(conj High Cell))). }
exact(eq_trans(Tail _ _ _ _ _(lrs _ _ _ _ _ _ L5(l_seql _ _ _))(or_introl eq_refl)Rest Item5)(Keep a(Off))).
- rewrite evaluate_eqn in Bad;cbn[evaluate_body]in Bad;rewrite fix_clock_evaluate in Bad.
destruct(evaluate _)as[[o|]z]in Bad;[discriminate|rewrite evaluate_eqn in Bad;discriminate].
Qed.
Theorem Yisg {F}(h y t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev kb p args b ls rt r addr:
mapped h ->rfq h bs pl rows n bo arr tx log builder msg fence first(YEv ev kb) ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=dimword 64 ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
FLOOKUP(globals h)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals h)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
FLOOKUP(globals h)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx ->
lreach(Yh guestFn_op_tstore)h p y ->YN p(strlit "set_transient_storage")args ->
QJ.entry_call y(strlit "set_transient_storage")args b ls rt ->
evaluate(b,set_locals ls(dec_clock y))=(r,t) ->Yaf r ->
YisV y bs tx log msg fence first addr ->memory t addr=memory y addr.
Proof.
intros M Rh Ev Fr Kb Fit Before After J Cap Sk Order L Here En Run Flow Item.
destruct(YeXj h y bs pl rows n bo arr tx log builder msg fence first ev kb p args b ls rt
M Rh Ev Fr Kb Fit L Here En)as(Rq&Mc&Gc).
pose proof(Yc2 _ _ _ _(proj1 M)L)as C.
assert(Quiet:YeH(strlit "set_transient_storage")=true)by(vm_compute;reflexivity).
destruct(YcF _ _ _ _ _ _ _ _ C Quiet En Run Flow)as(ret& ->).
pose proof(QvN.entry_sok _ _ _ _ _ _ C En)as So.
pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _ C En YeXk)as ->.
exact(Yisf _ t bs pl rows n bo arr tx log builder msg fence first ret addr
Mc(rfq_R _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rq)Before After
ltac:(rewrite Gc;exact J)ltac:(rewrite Gc;exact Cap)ltac:(rewrite Gc;exact Sk)Order So Run(Yisa y(set_locals ls(dec_clock y))bs tx log msg fence first addr eq_refl Item)).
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
Import QaA QbEu QT Qzu QAT QZ Qap QlI QQ QjV Qao QJ QcJg Qjh QN Qa2 Qad Qzw.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import extra.
Import ListNotations.

Import lemmas.

Theorem Yish {F}(h y:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev kb p args b ls rt addr:
mapped h ->rfq h bs pl rows n bo arr tx log builder msg fence first(YEv ev kb) ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=dimword 64 ->
lreach(Yh guestFn_op_tstore)h p y ->YN p(strlit "set_transient_storage")args ->
QJ.entry_call y(strlit "set_transient_storage")args b ls rt ->
w2n kb+32<=w2n bs ->YisV h bs tx log msg fence first addr ->
YisV y bs tx log msg fence first addr.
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

Theorem Yisi {F}(h t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb r addr:
mapped h ->rfq h bs pl rows n bo arr tx log builder msg fence first(YEv ev kb) ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
FLOOKUP(globals h)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals h)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
FLOOKUP(globals h)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx ->
scratchStart<=w2n rec ->Yay h ev rec ->
evaluate(Yh guestFn_op_tstore,h)=(r,t) ->Yaf r ->
w2n kb+32<=w2n bs ->
w2n kb+32<=w2n addr ->YlN ev rec addr ->cellP h ev rec addr(memory h addr) ->
YisV h bs tx log msg fence first addr ->
cellP t ev rec addr(memory h addr).
Proof.
intros M Rh Ev Fr Gap Kb Fit Before After J Cap Sk Order Lo St Run Good.
intros Kgap Past Clear Live Mode.
pose proof(rfq_R _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rh)as R.
pose proof R as(hp&_&_&_&_&_&_&BT&TF&FM&Top&FitM&_).
assert(Bounds:w2n kb+32<=w2n addr/\w2n addr+8<=scratchStart).
{ destruct Mode as(owns&base&len& (top&_&_&_&_&_&Lim&_&_&_&_&_&_&_&_&_&_&_&_&Bounds) &O&High&Cell).
pose proof(proj2(proj2(Bounds base len O)))as End.
change(w2n top<=scratchStart)in Lim;unfold YB in Cell;lia. }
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
(eq_trans(Yisg h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt o addr
M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow
(Yish h x bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt addr M Rh Ev Fr Kb Fit64 At Here En Kgap Mode))(proj2(proj2 Current)))).
Qed.
End Qcj9.

Module QcjA.
Import Qciy BBCopy QbM QgZ Qa8.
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
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qcef Qceg Q1s Qwy QaA QbG Qar QcJ Qct Qd0 QceV Qmq Qoy QEo Qaz Qfn Qcg QaU QdC Qac Qb3.

Import Qcin QciJ Qcir Qci8 QoA.

Import Qdg QbP Qciz Qcj0 QRv QGL.


Import QjA Qcj1 QlD.


Import Qcj9 QcgW QcJX Qcii Qcd Qah QGW QGa QwN QEe Qkv Qb6 QbHm QaI Qaq QaC QiD Qir QAT Qoo QkM Qr0.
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
End QcjA.

Module QcjB.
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
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qcef Qceg Q1s Qwy QaA QbG Qar QcJ Qct Qd0 QceV Qmq Qoy QEo Qaz Qfn Qcg QaU QdC Qac Qb3.

Import Qcin QciJ Qcir Qr0 Qci8 QoA.

Import Qdg QbP Qciz Qcj0 QRv QGL.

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
let G:=Qr0.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in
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
End QcjB.

Module QcjC.
Import Qcid Qcih Qchr Qir.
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


Import Qcii QciK Qr0 Qcc8 Qir Qcd Qah Qaa Qac.
Import finite_map.
Import HostMemory.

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
End QcjC.

Module QcjD.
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

Import Qr0 Qchr QuL QcVh Qi4 Qdg QbB Qai Qir Qaa Qac QaL Qbe QaF Qan Qae QU Qao.
Local Opaque evaluate Yi guestAst.

 
Lemma ordinary_dispatch_interval input ctxt s0 k s t bs pl rows n bo arr tx log buf cell dir floor msg fence first(owns:word 64->N->Prop)packet stop:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start YA s ->
(forall world hp,Ya9 start world ->Yo s hp ->w2n hp<=w2n Yz ->
(forall key,List.In key Yiy ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\
forall a,w2n world<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
evaluate(YA,s)=(None,t) ->
(forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->
YbM bs tx log bo arr floor ->
let Live:=Qr0.live_child_cache bo arr pl rows n bs cell msg tx log buf dir floor fence first packet stop owns start in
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
let Live:=Qr0.live_child_cache bo arr pl rows n bs cell msg tx log buf dir floor fence first packet stop owns start in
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
let Live:=Qr0.live_child_cache bo arr pl rows n bs cell msg tx log buf dir floor fence first packet stop owns start in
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
End QcjD.

Module QcjE.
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
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qas QOK QcM Ql7 Qn7 QuL Qol QhF QNQ QZT QcL.
Import Parameters.


Import QciW QcCd Qb6 QiD Qb47.

Import QTS QbUq QcPT QdC QaJ Qr0 Qir Qah Qao Qcu QbA QG.
Local Opaque evaluate Yi.
Lemma ordinary_blockhash start(s t:S)bs pl rows n bo arr tx log buf cell dir floor msg fence first(other:word 64->N->Prop)packet stop:
mapped start ->reached QG.entry_call start YA s ->
Ycj s ->eval s Yaq=Some(ValWord(n2w 64)) ->evaluate(YA,s)=(None,t) ->
(forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->other x len) ->
YbM bs tx log bo arr floor ->
let Live:=Qr0.live_child_cache bo arr pl rows n bs cell msg tx log buf dir floor fence first packet stop other start in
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
pose proof(Gap b len Seg);destruct Geo as(Bl&Lb&Ba&_).
apply W;unfold YOB;lia. }
split.
+exists world,item;exact(conj Gaps(conj P(conj New(conj Journal(Frame _ Group))))).
+exists world,item,owns,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Owned(conj End(conj Work(conj P(conj New(conj Gap(conj Apart(Frame _ Tables)))))))).
Qed.
End QcjE.

Module QcjF.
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
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qas QOK QcM Ql7 Qn7 QuL Qol QhF QNQ QZT QcL.
Import Parameters.


Import QciW QcCd Qb6 QiD Qb47.

Import QTS QbUq QcPT QdC QaJ Qr0 Qir Qah Qao Qcu QbA QG.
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
let Live:=Qr0.live_child_cache bo arr pl rows n bs cell msg tx log buf dir floor fence first packet stop other start in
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
pose proof(Gap b len Seg).
apply W;unfold YSv;lia. }
split.
+exists world,item;exact(conj Gaps(conj P(conj New(conj Journal(Frame _ Group))))).
+exists world,item,owns,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Owned(conj End(conj Work(conj P(conj New(conj Gap(conj Apart(Frame _ Tables)))))))).
Qed.
End QcjF.

Module QcjG.
Import Qcgo QlB QciP QcZq.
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
Lemma Yisj input ctxt s0 k cut head(mid ep b en z:state 64 HostMemory.HostMemory)r L:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygi start(cut+1) ->YD QG.entry_call start(cut+1) ->YC QG.entry_call start(cut+1) ->
YvN start cut ->mapped head ->reached QG.entry_call start driver head ->
reached driver head Ybv mid ->Ya mid(strlit "done")(n2w 1) ->
evaluate(Ybv,mid)=(None,b) ->cut+1<=clock b ->
YdD L head mid cut ->
(forall u,live_history L head u ->Yao Yar u=true ->cut+1<=clock u ->YbR start u) ->
evaluate(Qd1.epilogue_call,mid)=(None,ep) ->evaluate(YfL,ep)=(None,b) ->
child_run YHC(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcx.finish_body en ->
evaluate(Qcx.finish_body,en)=(r,z) ->
reached Ybv mid YfL ep ->reached YfL ep Qcx.finish_body en ->cut+1<=clock z ->
Ycj z/\exists child rec parent prev,ordinary_parent_layout en child rec parent prev.

Proof.
intros D start Layout U P Clean M Root Hit Done Run Time Origin Heads Epi Arm Edge Body Path Visit End.
exact(Yipe input ctxt s0 k cut head mid ep b en z r L D Layout U P Clean M Root Hit Done Run Time Origin Heads Epi Arm Edge Body).
Qed.
End QcjG.

Module QcjH.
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

Import Qdg Qkn Qb3 Qd8 Qjv Qiv QcH QhB Qd1 Qdh Qag QbvS.


Import Qi2 QZt.
Lemma Yisk {F}(head mid ep b last:state 64 F)rv:
mapped head ->evaluate(driver,head)=(Some(panSem.Return rv),last) ->
reached driver head Ybv mid ->evaluate(Ybv,mid)=(None,b) ->
evaluate(Qd1.epilogue_call,mid)=(None,ep) ->evaluate(YfL,ep)=(None,b) ->
clock last+1<=clock b.
Proof.
intros M Driver Hit Run Epi Arm.
destruct(Yh4J head mid(proj1 M)Hit)as(x&Past&On&Sel).
set(z:=YcQ(dec_clock x)b(strlit "done")).
assert(Step:evaluate(YV,dec_clock x)=(None,z)).
{ unfold z.
change YV with(Dec(strlit "done")One(panLang.Const(n2w 0))(Seq YfU Ybv)).
rewrite evaluate_eqn;cbn[evaluate_body eval].
rewrite(evaluate_eqn(Seq _ _));cbn[evaluate_body];rewrite fix_clock_evaluate.
lazymatch goal with|-context[evaluate(YfU,?st)]=>change(evaluate(YfU,st)=(None,mid))in Sel end.
rewrite Sel,Run;rewrite(proj2(bool_decide_spec _)eq_refl);reflexivity.
}
pose proof(YeG(strlit "go") (YfU,Ya5(dec_clock x))ltac:(vm_compute;reflexivity)_ _ Sel(or_introl eq_refl))as K1.
pose proof(YeG(strlit "go") (Qd1.epilogue_call,mid)ltac:(vm_compute;reflexivity)_ _ Epi(or_introl eq_refl))as K2.
pose proof(YeG(strlit "go") (YfL,ep)ltac:(vm_compute;reflexivity)_ _ Arm(or_introl eq_refl))as K3.

assert(G:FLOOKUP(locals z)(strlit "go")=FLOOKUP(locals x)(strlit "go")).
{ unfold z,YcQ;cbn[set_locals locals];rewrite YcLP;destruct(decide(strlit "done"=strlit "go"));[discriminate|].
cbn[snd]in K1,K2,K3;rewrite K3,K2,K1.
exact(Ygt(dec_clock x)(strlit "done")(ValWord(n2w 0))(strlit "go")ltac:(discriminate)). }
assert(Guard:eval z Yar=eval x Yar)by(unfold Yar;cbn[eval];now rewrite G).

destruct(YeQ _ On)as(w&Test&NZ&Cl).
assert(Path:reached driver head Yca z).
{ eapply reached_child;[exact(Yck head x Past)|apply(while_next_run _ _ _ w None z Test NZ Cl Step(or_introl eq_refl))]. }
rewrite Test in Guard.
assert(Pos:clock z<>0).
{ intro Zero.
assert(Timeout:evaluate(Yca,z)=(Some panSem.TimeOut,empty_locals z)).
{ unfold Yca;rewrite evaluate_eqn;cbn[evaluate_body];rewrite Guard;cbn[ValWord].
destruct(bool_decide(w=n2w 0))eqn:Eq;[apply bool_decide_spec in Eq;contradiction|].
cbn[negb];rewrite Zero;reflexivity. }
pose proof(Yirt _ _ _ _ Path _ Timeout)as No;rewrite Driver in No;discriminate. }
pose proof(reached_child _ _ _ _ _ _ Path(while_body_run _ _ _ w Guard NZ Pos))as Next.
pose proof(YA5 _ _ _ _ Next)as Bound.
destruct(evaluate(YV,dec_clock z))as[r t]eqn:It;rewrite Driver in Bound;cbn[snd]in Bound.
pose proof(evaluate_clock _ _ _ _ It)as Time;change(clock t<=clock z-1)in Time.
change(clock last+1<=clock z);lia.
Qed.
End QcjH.

Module QcjI.
Import QciE QdC Qar QaA QbG QciO QciP QwT Qao QU QN QaJ QaX QJ Qab Qf4.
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
Import Qci8 QuL Qr0 Qir QMv.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qci9 Qd1 Qb8j QwA Qh0 QhB QIe QciB QcI QkK.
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
Import QcfO QciJ Qcx Qap QaF QbI.
Section Driver.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qr0.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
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
End QcjI.

Module QcjJ.
Import QlB QcjG.

Import QciP QcZq.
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

Import QcjH QcjI Qr0 Qi2.
Section Driver.
Variables(bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G start:=(Qr0.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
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
End QcjJ.

Module QcjK.
Import Qcj3 QlZ QkO QlD Qcz Qau QcO Qov QcPS Qcj6 QqW Qci8 QjT QciA Qxh Qe4 Qcj7 Qb3 Qru Qap Qcj8 Qe7 QgZ Qae QcjA Qcj2 QcjB Qef QcjC Qwy Qd0 Qan Qaa.
Import QcjD QcjE QcjF QiF QfY Qi4 BBCopy Qlx Qaz.
Import Qcgn QcjJ QciP QdD Qai Qdg Qbe Qa4 QaU QhB.
Import SourceSemantics.
Import QciE QdC Qar QaA QbG Qchq Qia QcjI Qao QU QN QaJ QaX QJ Qab Qf4.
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
Import Qci8 QuL Qr0 Qir QMv.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qci9 Qd1 Qb8j QwA Qh0 QhB QIe QciB QcI QkK QaA Qgd Qar QT QdC QbG QSD QGX Qxs QQ Qab QdW Qao QJ QfT QcZ9 QcYp QcYq Qp7 Qb8g QcJ QiI QN Qam QadN Qct.
Open Scope N_scope.

Import alignment.
Import QciC Qcho QciD QcZB.
Section Driver.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qr0.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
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
End QcjK.

Module QcjL.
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

Import Qdg QrS Q6Q.
Section Driver.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycj s.

Lemma Yisl(start x a ep en z:state 64 HostMemory.HostMemory)r lower:
mapped x ->mapped en ->YbR start x ->
payment_packet start bs tx msg fence first x ->
YhP bs pl rows n bo arr tx log buf msg fence first x ->
Yaw x ->YbM bs tx log bo arr floor ->
Yl a=Yl x ->evaluate(Qd1.epilogue_call,a)=(None,ep) ->
eval ep YkW=Some(ValWord(n2w 0)) ->Yl en=Yl ep ->Yj4 x en ->
Yi06 en bs tx msg fence first ->G en ->
owns packet bytes ->w2n msg+176<=w2n packet ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
evaluate(Qcx.finish_body,en)=(r,z) ->Yaf r ->lower<=clock z ->
YjI bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower
(history_setter_heap bs arr tx msg fence first) ->
YjI bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower Yqx ->
Yid7 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower.
Proof.
intros Mx Me Bank Packet Storage Links Geo Same Epi Kind Entry High Frames Gn Owned Room Cover Run Flow Time Heap Cells.
destruct(YYj start x ep en Bank Kind Entry High)
as(child&rec&parent&prev&kind&pm&rest&Chain&_).
pose proof(Storage child rec _ Chain)as Head.
refine(YidI start x a ep en z child rec parent prev rest
bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns lower r
Frames(proj2 Gn)Mx Bank Chain Packet Links Geo Head Same Epi Entry
Me
(proj1(proj1 Gn))Cover Run Flow _).
intros message Link sn mid Reach Eq K Kid Msg Pre Ret Fr LowRec Gap Cursor Reserve Park.
intros u v rv hp len key Visit Step Mu Act Sp FpStep Bal Idx Zero Code Len Addr0 Read MsgEq Small Limit Pass Lu Target Exec MG D B.
assert(Gu:G u).
{ refine(conj(YgG en u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
Me(proj1 Gn)Owned Room Step Bal Idx)Lu). }
assert(CutV:lower<=clock v).
{ pose proof(YaO _ _ _ _ Visit)as T;rewrite Run,Exec in T;cbn[snd]in T;lia. }
destruct(Heap u v hp len rv Visit Target Code Len Small Limit Exec CutV Gu)as(Move&Keep).
pose proof(Cells u v hp len rv Visit Target Code Len Small Limit Exec CutV Gu)as Preserve.
assert(Order:forall w:word 64,w2n rec<=w2n w ->Y04 u w).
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
End QcjL.

Module QcjM.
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
Import QaA QkN Qyn QbrX Qbz9 QbzA Qdg Qar QY Qd1 QU QdC Qfb QjB Qcx QcZ Qap QfN QbY QaF QaU QQ QbP QwB QJ Qac QcZI QcZK QrS QlZ QcQY QcQl QcQX Q5n QcQC Q7h QZH Qia Qy3 QeN QaR QN Qba QuA QoN Qct Qae QYE Qd4 QUF Qqp Qh0 Qie QbY0 QfJ QcM Qkm QnZ QwT.
Import HostMemory.
Open Scope N_scope.
Import ListNotations.
Import Q5f.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate Yi guestAst.

Lemma Yism(start x ep en:S)bs pl rows n bo arr tx log buf msg fence first child rec parent prev:
YbR start x ->eval ep YkW=Some(ValWord(n2w 0)) ->
Yl en=Yl ep ->Yj4 x en ->
payment_packet start bs tx msg fence first x ->
YhP bs pl rows n bo arr tx log buf msg fence first x ->
YEK en child rec parent prev ->
(forall w q,YaC x w q ->YaC en w q) ->
forall mid:S,(forall a,w2n child+280<=w2n a ->memory mid a=memory en a) ->
(forall w q,YaC mid w q ->YaC en w q) ->
forall previous,YZC msg mid[(parent,previous)].
Proof.
intros Bank Kind Entry High(Full&Floor&Own&Order)Storage Facts Carry mid Words Back previous.
destruct(YYj start x ep en Bank Kind Entry High)
as(kid&slot&pr&last&tag&pm&tail&Chain&_&_&_&_&_&Ahead&Fr&_&Child&Key&Saved&_).
pose proof Facts as(_&_&_&_&_&_&_&_&_&_&Kid&K&S0&_).
unfold YF in Child;rewrite Kid in Child;injection Child as<-.
rewrite K in Key;injection Key as<-;rewrite S0 in Saved;injection Saved as<-.
destruct(Storage child rec _ Chain)as((ws&item&_&_&Cache&_) &_&Gap&_).
pose proof(proj2(proj1(Yia start x bs tx msg fence first Full Floor Own))child rec _ Chain)as All.
destruct(proj2 Full _ _ _ Chain)as((_&_& (_&Packets&_) &_) &_).
pose proof(Packets parent last(or_introl eq_refl))as Before.
intros w q Curr p r[Eq|[]]b len Alloc;injection Eq as<- <-.
destruct(live_cache_unique en ws item w q(Carry ws item Cache) (Back w q Curr))as[-> ->].
refine(Gap All ws item Cache parent last(or_intror(or_introl eq_refl))b len _).
refine(Y7M x mid parent last Fr Before _ b len Alloc).
intros a A Low.
destruct Cache as(hp&H&_).
destruct(YfAk x parent last hp a(YeK x parent last Before)Fr H A)as[Low0|[Older _]];[lia|].
exact(eq_trans(Words a ltac:(lia))(proj1 High a Low)).
Qed.
End QcjM.

Module QcjN.
Import QcZm QciF QciG QvL QcZE QOu QcZF Qa2 Qcim QcZ6 QcZr Qkt QcK6 Qb8 Qgd QwT QcjK QbY Qcj3 QlZ QkO QlD Qcz Qau QcO Qov QcPS Qcj6 QqW Qci8 QjT QciA Qxh Qe4 Qcj7 Qb3 Qru Qap Qcj8 Qe7 QgZ Qae QcjA Qcj2 QcjB Qef QcjC Qwy Qd0 Qan Qaa.
Import QcjD QcjE QcjF QiF QfY Qi4 BBCopy Qlx Qaz.
Import Qcgn QcjJ QciP QdD Qai Qdg Qbe Qa4 QaU QhB.
Import SourceSemantics.
Import QciE QdC Qar QaA QbG Qchq Qia QcjI Qao QU QN QaJ QaX QJ Qab Qf4.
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
Import Qci8 QuL Qr0 Qir QMv.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qci9 Qd1 Qb8j QwA Qh0 QhB QIe QciB QcI QkK QaA Qgd Qar QT QdC QbG QSD QGX Qxs QQ Qab QdW Qao QJ QfT QcZ9 QcYp QcYq Qp7 Qb8g QcJ QiI QN Qam QadN Qct.
Open Scope N_scope.

Import alignment.
Import QciC Qcho QciD QcZB Q6Q QcZS Qqp Qaz QcjL QcZI QcjM Qcij QcM.
Section Driver.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qr0.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).

 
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
End QcjN.

Module QcjO.
Import Qbg QcD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbI0 QbHg QUE QbI1 QbHf Qtm QbQ Qmy QdZ QG Qaa Qaf QJ Qao Qa2 QbE7 Qel QU Qax Qbl Qci QC0 QDz Q1P QQ QN QT Qab Qau Qaj.
Open Scope N_scope.
Local Opaque evaluate.


Import QbI2 QbKl Q9x QOj QgI Qa3 QkU Qag.
Definition Yisn(p:prog 64):=match p with
|Dec k _ _ _=>bool_decide(k=strlit "auths")
|_=>false end.
Local Example outside_auth_start:forallb(YaG Yisn YfjK)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example checked_auth_prefix:before_setter Yisn Ylh(preserves_key journal_key 10)Ycs=true.
Proof. vm_compute;reflexivity. Qed.

Theorem Yiso {F}(en gate:state 64 F):
mapped en ->reached Ycs en Yjq gate ->
FLOOKUP(globals gate)journal_key=FLOOKUP(globals en)journal_key.
Proof.
intros M R.
assert(Hit:Yisn Yjq=true)by reflexivity.
pose proof(YfjL Yisn en gate _ outside_auth_start(proj1 M)R Hit)as Visit.
set(P:=fun x:state 64 F=>FLOOKUP(globals x)journal_key=FLOOKUP(globals en)journal_key).
assert(Same:forall x y:state 64 F,Yy y=Yy x ->P x ->P y).
{ intros x y Eq E;unfold P in*;now rewrite(f_equal snd Eq:globals y=globals x). }
refine(Yfrt Yisn Ylh(preserves_key journal_key 10)Ycs en P Same _ _ _ checked_auth_prefix
en Yjq gate(lr0 _ _)eq_refl Visit Hit).
- intros q Pure x o z Path Live E Good;pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Path))as Mx.
exact(Same x z(Ydk no_reads Yg5 q Pure x z o(proj1 Mx)E)Live).
- intros q f xs Off Write Here x body ls rt o z Path Live(vs&Args&Look&Tick)E Good.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Path))as Mx.
rewrite(proj1 Mx)in Look.
exact(eq_trans(Ybx journal_key 10 f Write vs body ls rt Look(set_locals ls(dec_clock x))z o(proj1 Mx)E)Live).
Qed.
End QcjO.

Module QcjP.
Import Qar.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QAz QfZ Qas QbA Qa5 Qaq QaH Qad QZ Qcl Qbs QaW Qbb QcF Qbt QaQ Qbd Qwm Qb1 QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdv QoK.
Open Scope N_scope.
Import Q2c Qh5 QkI Qhv QYV Qe9 Qdf QkX QbR Qcj QC9.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).

Import QwK QaR QaI QaA QCE Q2v Qb9 Qcj QbG QawA QawC Qaw6 QVl QUi QfP Qbj QaEo QbQ Qaw5 Qn6 Qah QfV Qfi Qac.
Import Parameters SourceSemantics.
Import QaO QbHe QawF QeH QnK QfH.

Import QbHg Qwe Qkw Qjs Qao Q6y Qtm QbD Qky.
Import asm.
Import panLang.
Import Qa7 QUE QbHf QqE Qap Qgb Qfj QaB.
Import extra.
Import QF1 QbI1 Qjd Qdz Qbi Qbh Q6c QzG Qbg QbI4 Q9x Qbq QaV.
Local Opaque evaluate Yi.
Import QOj QcjO QkU.
Local Opaque Ygg.
Theorem Yisp {F}(s t:state 64 F)raised ret
bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns:
let scan:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns/\Yby u msg in
mapped s ->scan s ->owns fence(w2n first-w2n fence) ->eval s Y6C=Some(ValWord msg) ->
YrF s msg bs ->evaluate(Ycs,s)=(Ydt raised ret,t) ->
exists written second stop head last te ben auths count r,Yo s written/\sourceBase<=w2n written/\w2n written+88<=w2n second/\
YAr head Ymd written 20 24 second/\YxE head second stop 20 24/\scan head/\YRe s head written/\
FLOOKUP(globals head)journal_key=FLOOKUP(globals s)journal_key/\
reached Ycs s Ygg head/\evaluate(Ygg,head)=(r,last) /\YaW r/\clock t<=clock last/\Yl t=Yl last/\
Yj s msg 8=Word te/\Yj s msg 0=Word ben/\Yj head te 144=Word auths/\Yj head te 152=Word count/\
Ya head(strlit "written")written/\Ya head(strlit "set_for")second/\
Ya head(strlit "msg")msg/\Ya head(strlit "te")te/\Ya head(strlit "benv")ben/\
Ya head(strlit "auths")auths/\Ya head(strlit "n")count/\Ya head(strlit "i")(n2w 0).
Proof.
intros scan M Gr Own Rd Rec Run.
destruct(YfjW Ycs s s t raised ret bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns M Gr Own Rd Rec(reached_root _ _)Run)
as(tab&second&stop&gate&outer&te&ben&H&Base&Order&St&New&Sg&Fg&Site&Tail&Frame&Tv&Bv&W&Sf&Lm&Lt&Lb).
pose proof(Yiso s gate M Site)as Key.
rewrite authorization_loop_shape in Site,Tail.
destruct(YfjE _ _ _ _ _ _ _ _ _ Site Tail)as(auths&u&ReadA&At1&R1&F1).
destruct(YfjE _ _ _ _ _ _ _ _ _ At1 R1)as(count&v&ReadN&At2&R2&F2).
destruct(YfjE _ _ _ _ _ _ _ _ _ At2 R2)as(i&last&I&At3&R3&F3).
injection I as<-.
match type of R3 with evaluate(_,?x)=_=>set(head:=x)in*end.
assert(At:reached Ycs s Ygg head)by(eapply reached_child;[exact At3|apply seq_left_run]).
rewrite evaluate_eqn in R3;cbn[evaluate_body]in R3;rewrite fix_clock_evaluate in R3.
destruct(evaluate(Ygg,head))as[r z]eqn:E.
assert(Exit:YaW r/\Yl t=Yl z).
{ destruct r as[r|];[injection R3 as -> <-;destruct raised;split;first[reflexivity|exact Logic.I|congruence]|].
rewrite evaluate_eqn in R3;cbn[evaluate_body eval]in R3;destruct(_<=? _)in R3;[|destruct raised;discriminate R3].
injection R3 as _<-;split;[exact Logic.I|rewrite Frame,F1,F2,F3;reflexivity]. }
destruct Exit as(Flow&Finish).
assert(Time:clock t<=clock z)by(pose proof(YaO _ _ _ _ At)as T;rewrite Run,E in T;exact T).
destruct(YIq _ _ _ _ ReadA)as(a&La&A);change(Ya gate(strlit "te")a)in La;unfold Ya in La,Lt;rewrite Lt in La;injection La as<-.
destruct(YIq _ _ _ _ ReadN)as(a&La&Nn);unfold Ya in La;cbn[set_var set_locals locals]in La;rewrite FLOOKUP_UPDATE,Lt in La;injection La as<-.
assert(Sh:scan head)by(exact(Yx6 gate head _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns(path_mapped _ _ _ _ M Site)
eq_refl eq_refl eq_refl eq_refl Own Sg)).
exists tab,second,stop,head,z,te,ben,auths,count,r.
split;[exact H|split;[exact Base|split;[exact Order|split;[exact St|split;[exact New|split;[exact Sh|split;[exact Fg|]]]]]]].
split;[exact Key|].
split;[exact At|split;[exact E|split;[exact Flow|split;[exact Time|split;[exact Finish|split;[exact Tv|split;[exact Bv|split;[exact A|split;[exact Nn|]]]]]]]]].
unfold Ya in*;unfold head;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption||reflexivity.
Qed.
End QcjP.

Module QMP.
Import Qchn.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import ListNotations.

Import string.
Import mlstring.
Import Parameters.
Import pan_commonProps.
Import QaA QY QdC Qts Qawv QcN QLH QrP QaC Qw2 Qth QED QaH Qbb Qb4C QaI QaxV Qas QaQ Qbt QaW QsI.
Open Scope N_scope.


Import QLM Qcho QtN Qmn Qcp Qfi Qdj QdM QDy Qxs QaR Qb8f.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma Yisq(s:S)bs arr tx log:
Yzd s tx log ->cache_journal_clear s bs arr tx log.
Proof.
intros(_&rn&Name&_&Targets)world item Ready Placed b len Seg Up Late count i hp r N Lt Slot H R No.
pose proof(eq_trans(eq_sym Name)N)as Same;injection Same as<-.
destruct(Targets i Lt)as(tab&key&val&Cell&_&_&off&Member& (_&At)).
rewrite Slot in Cell;injection Cell as<-.
exfalso;apply No;exists off;split;[cbn in Member|-*;tauto|exact At].
Qed.

Definition Yo3(s:S)tx fence:=
storage_before s tx fence/\forall tab,Yj s tx 32=Word tab ->Yj s tab 64=Word(n2w 1).

Theorem Yisr(s:S)bs pl rows count bo arr tx log builder msg fence first:
Yam s bs pl rows count bo arr tx log builder msg fence first ->
sourceBase<=w2n bs ->w2n log+YJ<=w2n tx ->
Ybt s log ->Yo3 s tx fence ->Yzd s tx log ->
exists address,YjT s bs pl rows count bo arr tx first log(n2w 0)address builder msg fence first(w2n tx).
Proof.
intros Active Base LogBound Names Cold Journal.
destruct(YirM s bs pl rows count bo arr tx log builder msg fence first Active Base LogBound Names Cold Journal)
as(address&prior& (rn&State) &Floor).
exists address,prior;split;[exists rn,[];exact State|exact Floor].
Qed.
End QMP.

Module Q1h.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import ListNotations.

Import string.
Import mlstring.
Import Parameters.
Import pan_commonProps.
Import QaA QY QdC Qts Qawv QcN QLH QrP QaC Qw2 Qth QED QaH Qbb Qb4C QaI QaxV Qas QaQ Qbt QaW QsI.
Open Scope N_scope.


Import QLM Qcho QtN Qmn Qcp Qfi Qdj QdM QDy Qxs QaR Qb8f.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import QMP QE5 Qbp Qa5 QZ.
Import lemmas.

Lemma Yiss(s:S)bs tx fence:
Y85 s bs tx fence ->storage_before s tx fence ->Yo3 s tx fence.
Proof.
intros(old&fresh&_&Tr&Ready)Storage;split;[exact Storage|].
intros tab Slot.
destruct Storage as(addr&_& (_&Field) &Empty&_).
rewrite Slot in Field;injection Field as<-.
destruct(Ybl s tx _ _(Build_record_table 32 20 24 8)Tr ltac:(cbn[tx_rows List.In];tauto))as(xs&outer&ys&Eq& (_&Cell) &_).
change(Yj s tx 32=Word(Yx outer))in Cell.
rewrite Slot in Cell;injection Cell as ->.
assert(I:List.In outer(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(Ready outer I)as R.
pose proof(Yhxh s fence outer R Empty)as Zero.
destruct R as(_&_&_&_&_&_&_&_& [(Lay&Head&_)|(pos&next& ((Lay&_) &_) &Range&Twice)]).
- exact(proj2(Head 64 _(or_intror(or_introl eq_refl)))).
- destruct Lay as(_&_&_&_&_&_&_&_&_& (_&Count) &_).
rewrite(proj2 Zero)in Count;injection Count as<-;change(w2n next=2*0)in Twice;lia.
Qed.

Lemma Yist(s en after:S)bs tx fence packet stop h:
Y85 s bs tx fence ->storage_before s tx fence ->w2n fence<=w2n packet ->
table_heap_frame s en packet stop ->table_heap_frame en after h h ->Yo3 after tx fence.
Proof.
intros Cold Storage Below[P Q _[Grow _]_ T D _ K] [Q' _ _ _ _ T' D' _ K'].
pose proof(eq_trans(eq_sym Q)Q')as E;injection E as<-.
assert(Keep:forall a,w2n a+8<=w2n fence ->memory after a=memory s a)
by(intros a Fit;rewrite K' by lia;apply K;lia).
split.
- exact(YC3 s after tx fence Storage(eq_trans D' D)(eq_trans T' T)(fun a _=>Keep a)).
- pose proof(proj2(Yiss s bs tx fence Cold Storage))as Next.
destruct Storage as(addr&_& (_&Field) &_&Floor&Bound).
intros tab Slot;unfold Yj in*.
rewrite Keep in Slot by(rewrite Yq by(pose proof(w2n_lt fence);lia);lia).
rewrite Field in Slot;injection Slot as<-.
rewrite Keep by(rewrite Yq by(pose proof(w2n_lt fence);lia);lia).
exact(Next _ Field).
Qed.

 
Definition Yisu(s t:S)tx:=
forall tab,Yj s tx 32=Word tab ->
Yj t tx 32=Word tab/\Yj t tab 56=Yj s tab 56/\
Yj t tab 64=Yj s tab 64.

Lemma Yisv(s t:S)tx fence:
Yo3 s tx fence ->Yisu s t tx ->
memaddrs t=memaddrs s ->FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx) ->
Yo3 t tx fence.
Proof.
intros((tab&_& (Dom&Field) &Root&Bounds) &Next)Frame D T.
destruct(Frame tab Field)as(Link&Rt&Cursor).
split.
- exists tab;split;[exact T|split;[split;[now rewrite D|exact Link]|]].
split;[unfold Yd6;now rewrite Rt|exact Bounds].
- intros q Slot;rewrite Link in Slot;injection Slot as<-.
rewrite Cursor;exact(Next _ Field).
Qed.
End Q1h.

Module QSt.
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
Import Qb1 QY QNG QML QZ QaC Qth QkU QLM QPP QN Qaq Qas QaQ Qad QaW Qct.
Open Scope N_scope.

Local Opaque evaluate guestAst Yi.


Import QHL Qbp QaR QvV QQL.

Import Qb08 Qb8D Qbb QaH Qbt QMP Q1h QsI.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma fee_links_outside_message(e site:S)bs tx log msg fence first hp top owns:
Y7 e bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->
Yo e hp ->Yo site top ->w2n hp<=w2n top ->
FLOOKUP(globals site)(strlit "bs")=FLOOKUP(globals e)(strlit "bs") ->
FLOOKUP(globals site)(strlit "ts")=FLOOKUP(globals e)(strlit "ts") ->
memaddrs site=memaddrs e ->be site=be e ->
(forall a,w2n a+8<=w2n hp ->w2n a+8<=w2n fence \/w2n first<=w2n a ->memory site a=memory e a) ->
w2n log+YJ<=w2n tx ->FLOOKUP(globals site)journal_key=FLOOKUP(globals e)journal_key ->
Yeg tx log e ->Yo3 e tx fence ->
Yeg tx log site/\Yo3 site tx fence.
Proof.
intros Group Owned H Last Grow Bs Ts D B Keep Below Key(Links&OldJournal)St.
pose proof Group as(h&_&fresh&_&Ptr&_&_&BT&TF&FM&MF&FH&_&_&_&Tr&_).
pose proof(YlE e h hp Ptr H)as Eq;subst h.
assert(Low:forall a,w2n a+8<=w2n fence ->memory site a=memory e a)
by(intros a Fit;apply Keep;[lia|now left]).
split.
2:{ refine(Yisv e site tx fence St _ D(eq_trans Ts _)).
- destruct St as((addr&_& (_&Field) &_&Floor&Bound) &_).
intros tab Slot;rewrite Field in Slot;injection Slot as<-.
split;[rewrite<-Field|split];unfold Yj;apply Low;
rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- destruct St as((_&Name&_) &_);exact Name. }
split.
- refine(Yf3a e site bs tx msg fence first hp top owns fence(w2n first-w2n fence)
Group H Last Grow(N.le_refl _) (or_introl Owned)Bs Ts D B _ Links).
intros a End Away;apply Keep;[exact End|lia].
- destruct OldJournal as(Old&n&Count&Room&Targets).
assert(Next:FLOOKUP(globals site)journal_key=Some(ValWord n))by now rewrite Key.
assert(Cells:forall off,off+8<=72 ->Yj site tx off=Yj e tx off).
{ intros off Fit;unfold Yj;apply Low;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(Record:forall i off,w2n i<w2n n ->off+8<=32 ->
Yj site(YgQ log i)off=Yj e(YgQ log i)off).
{ intros i off Lt Fit.
destruct(YxY log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(A&Z).
unfold Yj;apply Low;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split.
+refine(YeZi e site tx log hp n top n H Count(N.le_refl _)Old Last Grow Next D B _ Cells _).
*intros off r I S T b len x Seg In.
destruct(YBL e hp r b len T Seg)as(L&_&Upper).
destruct(YWa off ltac:(cbn in I|-*;tauto))as(spec&Tin&_&Off).
destruct(Ybl e tx _ _ spec Tr Tin)as(xs&q&ys&_& (Dom&_) &_).
assert(Slot:Yan e tx(record_offset spec)(Yx r))by(split;[exact Dom|now rewrite Off]).
pose proof(YedJ e bs tx msg fence first owns hp spec r Group H Tin Slot(proj1 T)
fence(w2n first-w2n fence)b len Owned Seg)as Away.
unfold YB in In;unfold YU in Away;apply Keep;lia.
*intros i off Lt Fit;apply Record;lia.
+exists n;refine(conj Next(conj Room _)).
intros i Lt;destruct(Targets i Lt)as(tab&key&val&Cell&K&V&off&I&Dom&Slot).
exists tab,key,val;rewrite !Record by lia.
refine(conj Cell(conj K(conj V _)));exists off;split;[exact I|split;[now rewrite D|]].
rewrite Cells;[exact Slot|destruct I as[<-|[<-|[<-|[]]]];lia].
Qed.
End QSt.

Module QcjQ.
Import lemmas.
Import QAF QSt QHL QMP Qth QkU QaC.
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


Import QcCB Qcht Qchz QCu Qn7 QuL Qr0 Qae.
Import HostMemory.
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
End QcjQ.

Module QcjR.
Import QaC QRs QcjQ QSt Qth QkU QLw QbJv Qb3D QbA4 QbG QiD Qbc.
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


Import QAF Qchz Qcht QGY Qn7 QuL QaV.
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
End QcjR.

Module QcjS.
Import QcjQ QSt Qth QkU QaC.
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


Import QAF Qchz Qcht QiW Qf8 Qaa Qao Qak Qap QY Qbp Qbh.
Import HostMemory.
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
End QcjS.

Module QcjT.
Import Qae.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qb2z QeH QYf Q1x QaR QQ QG Qaa Qac Qab QN QT Qaf QJ QnS QbV Qaz QxE QEt Qeu QdT QAx Qjw Qak Qa8 Qaj.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import QaH Qaan Qar QaA QaI Qbj Qarz Qc6 Qgj Qb32 Qoh Qaq Qas QaW Qbb QbA Qb9 Qad QY Qa5 QZ QaQ QU QbG QlP Qbt QbQ QaO.
Import lemmas.
Import Qn6 Qbj Qoh QfZ Qbd QwK QAz Qbs.

Import QRS QsI QcN QaxV.
Import pan_commonProps.
Import Qb33 QTd Qb3l Qb3k QzR Qcj Qmt.

Import HostMemory.
Import Qci0 QMP.
Theorem Yisw(s t:state 64 HostMemory.HostMemory)bs tx msg fence first owns
(in_block:option bool)row dst key value ret:
Y7 s bs tx msg fence first owns ->
List.In row(YzU in_block) ->
(match in_block with Some false=>record_offset row<>32|_=>True end) ->
Yj s(YJ3 in_block bs tx msg)(record_offset row)=Word dst ->
mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
Yo3 s tx fence ->Yj t tx 32=Yj s tx 32 ->
Yo3 t tx fence.
Proof.
intros R Member Different Slot M T K V Run((tab&TxName& (Dom&Field) &Root&Below&End) &Next)Preserve.
split.
- refine(Yirb s t bs tx msg fence first owns in_block row dst key value ret R Member Different Slot M T K V Run _ Preserve).
exists tab;exact(conj TxName(conj(conj Dom Field)(conj Root(conj Below End)))).
- intros a Name;rewrite Preserve,Field in Name;injection Name as<-.
pose proof R as(hp&old&fresh&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds).
set(peer:=Build_record_table 32 20 24 8).
assert(InPeer:List.In peer tx_rows)by(unfold tx_rows,peer;cbn[List.In];tauto).
destruct(Ybl s tx _ fresh peer Tx InPeer)as(xs&q&ys&Eq& (_&Sl) &_).
assert(Iq:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
assert(Ne:match in_block with Some false=>row<>peer|_=>True end)by(destruct in_block as[[]|];try exact I;intros ->;apply Different;reflexivity).
pose proof(Yira s t bs tx msg fence first owns in_block row dst key value ret peer 3%nat q hp
R Member eq_refl Ne Slot Sl(proj1(proj1 Gr q Iq))M T K V Run)as Keep.
change(Yj s tx 32=Word(Yx q))in Sl;rewrite Field in Sl;injection Sl as ->.

unfold Yj.
rewrite(Keep _ 88 _(or_introl(conj eq_refl eq_refl)));[exact(Next _ Field)|].
unfold YB;rewrite Yq by(pose proof(w2n_lt fence);lia);lia.
Qed.
End QcjT.

Module QcjU.
Import QT.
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
Import Qb1 QY QNG QML QZ QaC Qth QkU QLM QPP QN Qaq Qas QaQ Qad QaW Qct.
Open Scope N_scope.

Local Opaque evaluate guestAst Yi.


Import QHL Qbp QaR QvV QQL.

Import Qb08 Qb8D Qbb QaH Qbt QMP Q1h QsI.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qci0 QcjT Qnw QbN3 QQ Qaf Qaa QU QaO QbQ.
Theorem Yisx(s t:state 64 HostMemory.HostMemory)bs tx msg fence first owns log
(in_block:option bool)row dst key value ret:
Y7 s bs tx msg fence first owns ->
List.In row(YzU in_block) ->
(match in_block with Some false=>List.In(record_offset row)[8;24;40;56]|_=>True end) ->
Yj s(YJ3 in_block bs tx msg)(record_offset row)=Word dst ->
mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->

owns tx 72 ->owns log YJ ->
Yzd s tx log ->Yo3 s tx fence ->
Yzd t tx log/\Yo3 t tx fence.
Proof.
intros Group Member Side Slot M T K V Run Tx Log OldJournal St.
pose proof Group as(hp&_&fresh&_&H&Al&Max&BT&TF&FM&MF&FH&_&_&_&Tr&_&_&_&Bounds).
destruct(YoS s t hp ret M H Al Max Run)as(_& (top&Last&At&Grow)).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
pose proof(proj1(Yird s t bs tx msg fence first owns in_block row dst key value ret
Group Member Slot M T K V Run))as Keep.
assert(Cells:forall off,off+8<=72 ->Yj t tx off=Yj s tx off).
{ intros off Fit;unfold Yj;apply(Keep tx 72 _ Tx).
unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split.
2:{ refine(Yisw s t bs tx msg fence first owns in_block row dst key value ret
Group Member _ Slot M T K V Run St(Cells 32 ltac:(lia))).
destruct in_block as[[]|];try exact I;cbn[List.In]in Side;lia. }
destruct OldJournal as(Old&n&Count&Room&Targets).
assert(Next:FLOOKUP(globals t)journal_key=Some(ValWord n))
by(rewrite(YfyM s t _(proj1 M)Run _(or_introl eq_refl));exact Count).
destruct(Bounds _ _ Log)as(_&_&Below).
assert(Record:forall i off,w2n i<w2n n ->off+8<=32 ->
Yj t(YgQ log i)off=Yj s(YgQ log i)off).
{ intros i off Lt Fit.
destruct(YxY log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(A&Z).
unfold Yj;apply(Keep log YJ _ Log).
unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split.
+refine(YeZi s t tx log hp n top n H Count(N.le_refl _)Old Last(proj1 Grow)Next D B _ Cells _).
*intros off r I Field Ready b len x Seg In.
destruct(YWa off ltac:(cbn in I|-*;tauto))as(spec&Tin&_&Off).
destruct(List.In_nth_error tx_rows spec Tin)as(j&Nj).
assert(Ne:match in_block with Some false=>row<>spec|_=>True end).
{ destruct in_block as[[]|];try exact Logic.I. intros ->;cbn[List.In]in Side,I;lia. }
exact(Yira s t bs tx msg fence first owns in_block row dst key value ret spec j r hp
Group Member Nj Ne Slot ltac:(now rewrite Off) (proj1 Ready)M T K V Run b len x Seg In).
*intros i off Lt Fit;apply Record;lia.
+exists n;refine(conj Next(conj Room _)).
intros i Lt;destruct(Targets i Lt)as(tab&prevKey&val&Cell&K0&V0&off&I&Dom&Link).
exists tab,prevKey,val;rewrite !Record by lia.
refine(conj Cell(conj K0(conj V0 _)));exists off;split;[exact I|split;[now rewrite D|]].
rewrite Cells;[exact Link|destruct I as[<-|[<-|[<-|[]]]];lia].
Qed.
End QcjU.

Module QcjV.
Import Qbj QT.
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
Import Qb1 QY QNG QML QZ QaC Qth QkU QLM QPP QN Qaq Qas QaQ Qad QaW Qct.
Open Scope N_scope.

Local Opaque evaluate guestAst Yi.


Import QHL Qbp QaR QvV QQL.

Import Qb08 Qb8D Qbb QaH Qbt QMP Q1h QsI.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qci0 QcjT Qnw QbN3 QQ Qaf Qaa QU QaO QbQ.

Import Qb8c QcjU Qb8a Qb2 Qoh Qb8A Qd5 QcTh QayZ Qa5 QRS Qbd.

Definition Yisy(s:S)(side:option bool)row dst key(owns:word 64->N->Prop):=
match side with
|None=>True
|Some block=> (block=true ->row=YaF) /\
(Y7X s dst key \/ (w2n key+record_key_size row<=dimword 64/\
(forall a,Ycy key(record_key_size row)a ->exists b len,owns b len/\YB b len a)))
end.
Theorem mark_fee_links(s t:state 64 HostMemory.HostMemory)bs tx msg fence first owns log
(in_block:option bool)row dst key value ret:
Y7 s bs tx msg fence first owns ->
List.In row(YzU in_block) ->
(match in_block with Some false=>List.In(record_offset row)[8;24;40;56]|_=>True end) ->
Yj s(YJ3 in_block bs tx msg)(record_offset row)=Word dst ->
mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->

owns bs 80 ->owns fence(w2n first-w2n fence) ->Yisy s in_block row dst key owns ->
owns tx 72 ->owns log YJ ->
Yeg tx log s ->Yo3 s tx fence ->
Yeg tx log t/\Yo3 t tx fence.
Proof.
intros Group Member Side Slot M ArgD Key Val Run BsOwn FenceOwn Query TxOwn Log(Links&J)St.
destruct(Yisx s t bs tx msg fence first owns log in_block row dst key value ret
Group Member Side Slot M ArgD Key Val Run TxOwn Log J St)as(Jt&Stt).
refine(conj(conj _ Jt)Stt).
destruct in_block as[block|].
{ destruct Query as(Only&Q).
destruct block;[exact(Yf3r s t bs tx msg fence first owns true row dst key value ret
Group BsOwn TxOwn Links Only Member Slot M ArgD Key Val Q Run)|
exact(Yf3r s t bs tx msg fence first owns false row dst key value ret
Group BsOwn TxOwn Links Only Member Slot M ArgD Key Val Q Run)]. }
pose proof(proj1(Yird s t bs tx msg fence first owns None row dst key value ret Group Member Slot M ArgD Key Val Run))as W.
destruct Group as(hp&old&fresh&warm&L).
change(YF8 s bs tx msg fence first hp old fresh warm owns)in L.
pose proof L as(H&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds).
destruct(Ybl s msg _ _ row Warm Member)as(pre&r&post&WarmEq& ((_&Dptr) &_)).
cbn[YJ3]in Slot;rewrite Slot in Dptr;injection Dptr as ->.
assert(Iw:List.In r warm)by(rewrite WarmEq;apply in_elt).
assert(It:List.In r((old++fresh)++warm))by(apply in_or_app;now right).
assert(Cold:forall a,Yh9 bs tx msg(old++fresh)a ->memory t a=memory s a).
{ intros a[B|[T|[Msg|(q&b&len&Iq&Seg&Cell)]]].
- exact(W bs 80 a BsOwn B).
- exact(W tx 72 a TxOwn T).
- apply(W fence _ a FenceOwn);unfold YB in*;clear -MF Fst Msg;lia.
- assert(Im:List.In q((old++fresh)++warm))by(apply in_or_app;now left).
assert(Ne:Yx r<>Yx q)by(intro Bad;exact(Yf2T(old++fresh)warm q r ND Iq Iw(eq_sym Bad))).
pose proof(proj2 Gr r q It Im Ne)as Peer.
destruct(proj1(proj1 Gr q Im))as(Base&_&Str&Rep).
destruct(YcA s hp _ _ _ _ Rep Base Str b len Seg)as(Low&Size&End).
exact(Ykj s t hp r key value ret(proj1(proj1 Gr r It))H Max M ArgD Key Val Run b len a
Low Size End(proj1(Yfg _ _)Peer b len Seg)Cell). }
destruct(YoS s t hp ret M H A Max Run)as(Names& (top&Pt&At&Grow)).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(YiPg s t bs tx msg fence first hp top old fresh warm owns L Cold Pt(proj1 Grow)
_ _ Dom Byte Links);rewrite Names by(cbn;tauto);assumption.
Qed.
End QcjV.

Module QcjW.
Import alignment.
Import QS9 QcjV QcjQ QMP QHL QbJq Qth Qcl Qcr Qb2 QgG QbJv QAN Qce QaF Qbn Qrq QbJp QbJx QK0 QzG Qb3E QGY QRs Qb3G Qf8 QtT QEp QacF QbJu QR9 Qao.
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

Import QJ5 QiD Qb6 QcM Ql7 Qol QhF Qir Qr0 Qn7 QuL QfJ Qcq Qah QdC QbKu QqP QcL.
Import HostMemory.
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

Import QAF QCu Qchz Q30 Qb3J Qa8 Q9B QTd Qa5 Qap Qae QDn QOB QS7 QxU Qao Qbq Qcw Qb3f Qci0 Qb3k QaW Qbd.
Import extra.
Import Qc6 QaQ Qas QbJn QbJq Qgj QxU Qb2 Qcl QaW Qbd QcF Qbt QaH QoK Qak Qby Qah QbJr QbJo Qci1.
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
End QcjW.

Module QcjX.
Import QcjQ QSt Qth QkU QcjW QbJv QAN Qce QaF Qbn Qrq QbJp QbJx QK0 QzG Qb3E QGY QRs Qb3G Qf8 QtT QEp QacF QbJu QR9 Qao.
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

Import QJ5 QiD Qb6 QcM Ql7 Qol QhF Qir Qr0 Qn7 QuL QfJ Qcq Qah QdC QbKu QqP QcL.
Import HostMemory.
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

Import QAF QCu Qchz Q30 Qb3J Qa8 Q9B QTd Qa5 Qap Qae QDn QOB QS7 QxU Qao Qbq Qcw Qb3f Qci0 Qb3k QaW Qbd.
Import extra.
Import Qc6 QaQ Qas QbJn QbJq Qgj QxU Qb2 Qcl QaW Qbd QcF Qbt QaH QoK Qak Qby Qah QbJr QbJo Qci1.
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
End QcjX.

Module QcjY.
Import QcjQ QSt Qth QkU QaC.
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

Import QS7 Qb3f QAF QcCM Qchz Qcht QG Qap QY QZ Qbh QcR Qaa.
Import HostMemory.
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
End QcjY.

Module QZN.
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
Import Qb1 QY QNG QML QZ QaC Qth QkU QLM QPP QN Qaq Qas QaQ Qad QaW Qct.
Open Scope N_scope.

Local Opaque evaluate guestAst Yi.


Import QHL Qbp QaR QvV QQL.

Import Qb08 Qb8D Qbb QaH Qbt QMP Q1h QsI.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma fee_links_scratch(e site:S)bs tx log msg fence first hp top owns key low:
low<=w2n bs ->w2n bs+80<=w2n key ->w2n key+64<=w2n log ->
owns key 64 ->owns(n2w 88)(w2n bs+80-88) ->
Y7 e bs tx msg fence first owns ->
Yo e hp ->Yo site top ->w2n hp<=w2n top ->
FLOOKUP(globals site)(strlit "bs")=FLOOKUP(globals e)(strlit "bs") ->
FLOOKUP(globals site)(strlit "ts")=FLOOKUP(globals e)(strlit "ts") ->
memaddrs site=memaddrs e ->be site=be e ->
(forall a,low<=w2n a ->w2n a+8<=w2n hp ->w2n a+8<=w2n key \/w2n key+64<=w2n a ->memory site a=memory e a) ->
w2n log+YJ<=w2n tx ->FLOOKUP(globals site)journal_key=FLOOKUP(globals e)journal_key ->
Yeg tx log e ->Yo3 e tx fence ->
Yeg tx log site/\Yo3 site tx fence.
Proof.
intros Start BS Size Owned Prefix Group H Last Grow Bs Ts D B Keep Below Key(Links&OldJournal)St.
pose proof Group as(h&_&fresh&_&Ptr&_&_&BT&TF&FM&MF&FH&_&_&_&Tr&_).
pose proof(YlE e h hp Ptr H)as Eq;subst h.
assert(Low:forall a,w2n log<=w2n a ->w2n a+8<=w2n fence ->memory site a=memory e a)
by(intros a L Fit;apply Keep;lia).
split.
2:{ refine(Yisv e site tx fence St _ D(eq_trans Ts _)).
- destruct St as((addr&_& (_&Field) &_&Floor&Bound) &_).
intros tab Slot;rewrite Field in Slot;injection Slot as<-.
split;[rewrite<-Field|split];unfold Yj;apply Low;
rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- destruct St as((_&Name&_) &_);exact Name. }
split.
- refine(YMA e site bs tx msg fence first hp top owns key 64 low
Group H Last Grow ltac:(right;split;lia) (or_introl Owned)Bs Ts D B Start(or_intror Prefix)Keep Links).

- destruct OldJournal as(Old&n&Count&Room&Targets).
assert(Next:FLOOKUP(globals site)journal_key=Some(ValWord n))by now rewrite Key.
assert(Cells:forall off,off+8<=72 ->Yj site tx off=Yj e tx off).
{ intros off Fit;unfold Yj;apply Low;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(Record:forall i off,w2n i<w2n n ->off+8<=32 ->
Yj site(YgQ log i)off=Yj e(YgQ log i)off).
{ intros i off Lt Fit.
destruct(YxY log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(A&Z).
unfold Yj;apply Low;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split.
+refine(YeZi e site tx log hp n top n H Count(N.le_refl _)Old Last Grow Next D B _ Cells _).
*intros off r I S T b len x Seg In.
destruct(YBL e hp r b len T Seg)as(L&Width&Upper).
destruct(YWa off ltac:(cbn in I|-*;tauto))as(spec&Tin&_&Off).
destruct(Ybl e tx _ _ spec Tr Tin)as(xs&q&ys&_& (Dom&_) &_).
assert(Slot:Yan e tx(record_offset spec)(Yx r))by(split;[exact Dom|now rewrite Off]).
pose proof(YedJ e bs tx msg fence first owns hp spec r Group H Tin Slot(proj1 T)
key 64 b len Owned Seg)as Away.
pose proof(YedJ e bs tx msg fence first owns hp spec r Group H Tin Slot(proj1 T)
(n2w 88) (w2n bs+80-88)b len Prefix Seg)as LowGap.
unfold YU in LowGap;change(w2n(n2w 88:word 64))with 88 in LowGap.
unfold YB in In;unfold YU in Away;apply Keep;lia.
*intros i off Lt Fit;apply Record;lia.
+exists n;refine(conj Next(conj Room _)).
intros i Lt;destruct(Targets i Lt)as(tab&k&val&Cell&K&V&off&I&Dom&Slot).
exists tab,k,val;rewrite !Record by lia.
refine(conj Cell(conj K(conj V _)));exists off;split;[exact I|split;[now rewrite D|]].
rewrite Cells;[exact Slot|destruct I as[<-|[<-|[<-|[]]]];lia].
Qed.
End QZN.

Module QcjZ.
Import QcjQ QZN Qth QkU QcjY Qci5 QqP Qf7 QgG Qao.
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

Import QJ5 QiD Qb6 QcM Ql7 Qol QhF Qir Qr0 Qn7 QuL QfJ Qcq Qah QdC QbKu QqP QcL.
Import HostMemory.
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

Import QAF QCu Qchz Q30 Qb3J Qa8 Q9B QTd Qa5 Qap Qae QDn QOB QS7 QxU Qao Qbq Qcw Qb3f.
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
End QcjZ.

Module Qcja.
Import QcjQ QZN Qth QkU QcjY Qci5 QqP Qf7 QgG Qfc Qag Qnc Qda Qao.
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

Import QJ5 QiD Qb6 QcM Ql7 Qol QhF Qir Qr0 Qn7 QuL QfJ Qcq Qah QdC QbKu QqP QcL.
Import HostMemory.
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

Import QAF QCu Qchr Qb9I QeH Qb3L Qa8 Qf8 QbHx QaF3 Qe3 Qdk Qap Qae Q9B Qb3k QZ Qd0.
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
End Qcja.

Module Qcjb.
Import Qci8 QcjQ QcjR QcjS QcjX QcjY QcjW QcjZ Qcja QaC QLw QtT QzG QK0 QR9 QEp QDn QS9 Qgj QdA Qci4 QxU Qci5 QaA Qar Qaz QOB QTU Qyh Qe3 QiW Qau Qcf QZ QcR QRs Qrq Qqv QyC Qce Qam Qah Qao QAF QnK QeH QfH QnP QJ Qbw QbZ Qjs QvT Qf8 QP8 QqP QCu Qr0 Qchy QdC.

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


Import QMv QMA QuL Qn7.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QUd QVO QaU QdG QUa Qaq Qap.
Section Tail.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Done s:= (process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation live_child_cache:= (Qr0.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).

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
End Qcjb.

Module Qcjc.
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


Import QcCB Qcht Qchz QCu Qn7 QuL Qr0 Qae.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QAF Q6c Q6y QOj Qtm Qm1 Qax.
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
End Qcjc.

Module Qcjd.
Import Qaq Qag Qap QAN QaA Qar QgE Qe3 QaR.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qgj QLw QbK2 QgZ Qcw QY Qah QbZ QbJu QbJv QbJt QnP QbHx QbJy QXC QtT Qrq Qb3F Qb3E QK0 QAN QyC Qau QcR QbG Qce Qan Qbh QaF Qaj QaM QfH QacD QaU QQ Qdk QS7 QbJs QbJx QbJo QbJr QGY QQE QbJp QzG Qb3O QDn Qab Qai Qbn Qf8 Qer QbK9 Qao QJ QaV QbK0 QnK QeH Qh4 Qfc Qaa QN QG Qaz Qam Qd0 QEp.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Theorem receipt_primary_gate input ctxt s0 k lower bo arr pl rows n bs ws
after depth call frame msg tx log buf dir floor fence first packet stop w:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let owns:=Yah(fun b len=>YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len \/
(b=bo/\len=Yc6 bo arr))packet stop in
let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\Yby s msg in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ybc start pl ->w2n YG<=w2n pl ->w2n bo<=w2n arr ->w2n pl+64<=w2n bs ->
w2n(YE bs)+52<=w2n bo ->w2n(YE bs)+64<=w2n arr+128 ->
w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n arr+128<=floor ->
w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg ->
wrapper_packet_origin start lower Yax after msg packet ->
reached QG.entry_call start Yax after ->
opened_child_layout after frame ->reached Yax after YaY depth ->
Yy depth=Yy after ->reached YaY depth YaI call ->
YF call frame ->Yj call frame 112=Word msg ->YrF call msg bs ->
Yj call frame 168=Word w ->Yyn call msg w ->
w2n msg+176<=w2n w ->w2n w+88<=scratchStart ->
lower<=clock(snd(evaluate(YaI,call))) ->scan call ->
(forall q name xs u p loc sh r z,
YxH name=true ->name<>strlit "memcpy" ->Y0Q q name=true ->
YN q name xs ->reached YaI call q u ->QJ.entry_call u name xs p loc sh ->
let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(r,z) ->Yaf r ->YF sub frame ->
scan sub ->scan z/\forall a,Yir pl bo a ->memory z a=memory sub a) /\
forall gate,reached YaI call Yy3 gate ->Yfpp gate frame msg.
Proof.
intros D start owns scan U P NibOrder Sponge BoArr PlBs KeyBo KeyArr BufStart BufEnd FloorBound Pl Bo
Origin Root Layout To Eq Entry Active L AtCall HandleCall(FieldCall&HeadCall)MsgBeforeTab TabBound Time Live.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ To Entry))as Global.
pose proof(path_mapped _ _ _ _ M Global)as Mc.
assert(Cells:YdS frame)by(apply YkJ;rewrite<-(proj2 Mc);apply(Ycf call frame _ Mc(proj1 Layout));[lia|reflexivity|lia|reflexivity]).
assert(Ext:w2n msg+176<=scratchStart)by lia.
assert(PreCalls:forall q name xs u p loc sh r z,
YxH name=true ->name<>strlit "memcpy" ->Y0Q q name=true ->
YN q name xs ->reached YaI call q u ->QJ.entry_call u name xs p loc sh ->
let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(r,z) ->Yaf r ->YF sub frame ->
scan sub ->scan z/\forall a,Yir pl bo a ->memory z a=memory sub a).
{ intros q name xs u p loc sh r z W NoCopy Outer H V En sub Ex Out Ac Reg.
pose proof(YbK YaI call q u name xs p loc sh V H En)as Reach.
fold sub in Reach;pose proof(YaO _ _ _ _ Reach)as Clock;rewrite Ex in Clock;cbn[snd]in Clock.
destruct(decide(name=strlit "compute_jumpdests"))as[->|OtherName].
{ pose proof(Yn _ _ _ _ _ _ Global V)as Seen.
assert(TimeU:lower<=clock u).
{ pose proof(evaluate_clock _ _ _ _ Ex);unfold sub in*;cbn[set_locals dec_clock set_clock clock]in*;lia. }
pose proof(Yd8o start u q xs lower M(Yae _ _ _ D)U P H Seen TimeU)as Arena.
exact(Yfph u z xs p loc sh r _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns
(path_mapped _ _ _ _ M Seen)Arena En Ex Out Reg(or_introl(or_introl(or_intror(conj eq_refl eq_refl))))Pl Bo). }
pose proof(Yn _ _ _ _ _ _ Global V)as Seen.
pose proof(YbK q u q u name xs p loc sh(reached_root _ _)H En)as Called.
refine(Yeqv u z lower q name xs p loc sh r _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns
(path_mapped _ _ _ _ M Seen)W NoCopy OtherName H En Ex Out ltac:(lia)Reg
(or_introl(or_introl(or_intror(conj eq_refl eq_refl))))Pl Bo _ _).
{ intros witness_state o1 t AtW Rw Fw Tw Gw.
pose proof(Yn _ _ _ _ _ _ To(Yn _ _ _ _ _ _ Entry(Yn _ _ _ _ _ _ V(Yn _ _ _ _ _ _ Called AtW))))as Rel.
destruct(wrapper_path_nibble input ctxt s0 k lower Yax after msg packet after_block_read witness_state pl D Origin Rel NibOrder)as(nib&Nw&Bound).
destruct(proj1(proj1 Gw))as(hp&os&fs&ws0&Ptr&Al&Max&BsRoom&TxRoom&FenceRoom&MsgRoom&FirstRoom&_).
pose proof(YlF bs ltac:(lia))as KeyStart.
exact(YeqQ input ctxt s0 k witness_state t lower bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first nib o1 D
(Yn _ _ _ _ _ _ Root Rel)Nw Bound Sponge PlBs ltac:(lia)BoArr FloorBound ltac:(lia)BufEnd Pl Bo U P Rw Fw Tw Gw). }
intros inner g argv a b0 locals0 sh0 o0 t0 Leaf NonEmpty It Hc Ec callee R Good Budget Gr.
pose proof(Yn _ _ _ _ _ _ Called It)as FromCall.
pose proof(Yn _ _ _ _ _ _ V FromCall)as Nested.
pose proof(YbK YaI call inner a g argv b0 locals0 sh0 Nested Hc Ec)as Re.
destruct(decide(g=strlit "sk_make"))as[->|NonKey].
{ pose proof(Yn _ _ _ _ _ _ To(Yn _ _ _ _ _ _ Entry Nested))as After.
exact(Yfpf a t0 argv b0 locals0 sh0 o0 bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first
(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root After))
(wrapper_path_key input ctxt s0 k lower Yax after msg packet inner a D Origin After)
PlBs KeyBo KeyArr ltac:(lia)Ec R Good Gr). }
destruct Leaf as[Leaf|(FnSet&SetSite)].
{ unfold account_leaf in Leaf;apply existsb_exists in Leaf as(g0&Member&Eq0);apply bool_decide_spec in Eq0;subst g0.
cbn[map List.In]in Member;intuition congruence. }
destruct SetSite as[tab Shape].
destruct(decide(tab=transaction_code))as[->|OtherTable].
{ subst inner g;destruct Hc as[_<-].
pose proof(Yn _ _ _ _ _ _ To(Yn _ _ _ _ _ _ Entry Nested))as After.
exact(Yfpd start a t0 b0 locals0 sh0 o0 bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first M
(Yn _ _ _ _ _ _ Root After)
(wrapper_path_key input ctxt s0 k lower Yax after msg packet _ a D Origin After)Ec R Good Gr). }
assert(ColdOrWarm:((tab=Qgj.Ysi \/tab=block_reads) /\YfpU a bs) \/
tab=warm_addresses \/~YfpU a bs).
{ destruct(classic(YfpU a bs))as[Low|Away];[destruct tab;intuition congruence|auto]. }
destruct ColdOrWarm as[(ReadTable&Low)|Rest].
{ subst inner g;destruct Hc as[_<-].
exact(YfpX a t0 tab b0 locals0 sh0 o0 bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first
(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Global Nested))ReadTable Low Ec R Good Gr). }
exfalso;assert(NoWarm:tab<>warm_addresses).
{ intros ->;subst inner;apply(Yfq9 q name xs W Outer H).
exact(Yfq5 u a name xs p loc sh(proj1(path_mapped _ _ _ _ Mc V))W En It). }
destruct Rest as[Warm|Away];[contradiction|].
assert(ReadTable:tab=Qgj.Ysi \/tab=block_reads)by(destruct tab;intuition congruence).
assert(Primary:YX6 q=true).
{ pose proof(Yfpu call u frame msg bs q name xs(proj1 Mc)Active
(Ycf call frame 112 Mc(proj1 Layout)ltac:(lia)eq_refl)L AtCall V H)as Cold.
change(Yepz q=false)in Cold;unfold Y0Q in Outer;rewrite W,Cold in Outer.
destruct(bool_decide(name=strlit "compute_jumpdests"))eqn:J;[apply bool_decide_spec in J;contradiction|].
destruct(YX6 q);auto;discriminate. }
apply Away;subst inner;exact(YfpZ call u a frame msg bs q name xs p loc sh _(proj1 Mc)Active
(Ycf call frame 112 Mc(proj1 Layout)ltac:(lia)eq_refl)L AtCall V H Primary En It ReadTable).
}
split;[exact PreCalls|].
intros gate AtGate.
assert(Dom:memaddrs call(frame+n2w 112)%w)by exact(Ycf call frame 112 Mc(proj1 Layout)ltac:(lia)eq_refl).
assert(Keep:forall a,Y8E frame msg w a ->memory gate a=memory call a).
{ refine(proj2(Yfq3 call gate frame msg w bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)fence first owns Mc Active(proj1 Layout)Cells Ext ltac:(lia)_ Live _ AtGate)).
- left;left;right;auto.
- intros qs fn argv Query HereQ us b1 l1 sh1 o1 t1 Seen(Gr&Words)Equery RunQ FlowQ.
unfold Yfpv in Query;apply orb_true_iff in Query as[Creation|Primary].
{ pose proof(Yfpu call us frame msg bs qs fn argv(proj1 Mc)Active Dom L AtCall Seen HereQ)as Bad;congruence. }
destruct(Yeph call us frame msg bs qs fn argv(proj1 Mc)Active Dom L AtCall Seen HereQ Primary)as(ptr&NamedQ&LoQ&HiQ).
pose proof(path_mapped _ _ _ _ Mc Seen)as Mu.
pose proof(YbK YaI call qs us fn argv b1 l1 sh1 Seen HereQ Equery)as Inside.
pose proof(YaO _ _ _ _ Inside)as ClockQ;rewrite RunQ in ClockQ;cbn[snd]in ClockQ.
assert(AcQ:YF(set_locals l1(dec_clock us))frame).
{ unfold YF;change(FLOOKUP(globals us)(strlit "ev")=Some(ValWord frame));rewrite(proj2(Yak _ _(proj1 active_writer_table)_ _ _ _(proj1 Mc)dispatch_keeps_ev Seen));exact Active. }
assert(SQ:scan(set_locals l1(dec_clock us))).
{ exact(Yx6 us(set_locals l1(dec_clock us))bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns Mu eq_refl eq_refl eq_refl eq_refl
ltac:(left;left;right;auto)Gr). }
destruct(Yfq0 qs fn argv Primary HereQ)as(WQ&NoCopyQ&OuterQ).
split;[exact(proj1(PreCalls qs fn argv us b1 l1 sh1 o1 t1 WQ NoCopyQ OuterQ HereQ Seen Equery RunQ FlowQ AcQ SQ))|].
destruct(YfpY qs fn argv Primary HereQ)as(NameQ& ->).
destruct(Yepo us fn b1 l1 sh1 ptr(strlit "recipient")(proj1 Mu)NamedQ NameQ Equery)as(_&KeyQ).
assert(SlotQ:Yj(set_locals l1(dec_clock us))msg 152=Word w).
{ unfold Yj;change(memory us(msg+n2w 152)%w=Word w);rewrite Words by(right;now left).
exact FieldCall. }
destruct(proj1(proj1 SQ))as(hq&osq&fsq&wsq&_&_&MaxQ&BsEnd&TxEnd&FenceEnd&MsgEnd&QEnd&_).
pose proof(YlF bs ltac:(lia))as KeyStart.
assert(Frames:forall a,Y8E frame msg w a ->memory t1 a=memory us a).
{ refine(YfqN input ctxt s0 k us t1 lower qs fn _ b1 l1 sh1 o1 frame w bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first ptr D M
(Yn _ _ _ _ _ _ Global Inside)Mu Primary HereQ Equery KeyQ LoQ HiQ
(proj1 Layout)SlotQ ltac:(lia)Ext Sponge PlBs ltac:(lia)BoArr FloorBound ltac:(lia)BufEnd
Pl Bo KeyBo KeyArr ltac:(lia)U P _ _ _ RunQ FlowQ ltac:(lia)SQ).
- intros inner0 u1 Rel;exact(wrapper_path_key input ctxt s0 k lower Yax after msg packet inner0 u1 D Origin
(Yn _ _ _ _ _ _ To(Yn _ _ _ _ _ _ Entry(Yn _ _ _ _ _ _ Inside Rel)))).
- intros u1 Rel;exact(wrapper_path_nibble input ctxt s0 k lower Yax after msg packet after_block_read u1 pl D Origin
(Yn _ _ _ _ _ _ To(Yn _ _ _ _ _ _ Entry(Yn _ _ _ _ _ _ Inside Rel)))NibOrder).
- intros u1 o2 t2 Rel _ _ _;exact(Yfin start after depth u1 frame(proj1 M)
(Yn _ _ _ _ _ _ Root To)Eq Layout(Yn _ _ _ _ _ _ Entry(Yn _ _ _ _ _ _ Inside Rel))). }
intros a Member;exact(eq_trans(Frames a Member)(Words a Member)). }
exists w;unfold Yyn,Yj in*;split;[|split];
rewrite Keep by(unfold Y8E;auto);assumption.
Qed.

Lemma gate_ownership {F}(s:state 64 F)bs tx msg fence first owns
(base:word 64->N->Prop) (bo arr packet stop:word 64):
Y7 s bs tx msg fence first owns ->
(forall b len,base b len ->owns b len) ->
owns(YE bs)(Yc6(YE bs)arr) ->
owns packet(w2n stop-w2n packet) ->
w2n(YE bs)<=w2n bo ->w2n bo<=w2n arr ->
Y7 s bs tx msg fence first
(Yah(fun b len=>base b len \/ (b=bo/\len=Yc6 bo arr))packet stop).
Proof.
intros(hp&os&fs&wm&Ptr&A&Max&Bt&Tf&Fm&Mf&First&Bs&Ts&Bl&Tr&Wa& (Gr&Distinct) &ND&Bounds)
Sub Big Pack Low High.
exists hp,os,fs,wm;do 13(split;[assumption|]);split;[split;[|exact Distinct]|split;[exact ND|]].
- intros r Ir;destruct(Gr r Ir)as(Ready&Avoid);split;[exact Ready|].
intros b len c l[[Base| (-> & ->)]|(-> & ->)]Seg.
+exact(Avoid _ _ _ _(Sub _ _ Base)Seg).
+destruct(Avoid _ _ _ _ Big Seg);unfold Yc6,YU in*;[left|right];lia.
+exact(Avoid _ _ _ _ Pack Seg).
- intros b len[[Base| (-> & ->)]|(-> & ->)].
+exact(Bounds _ _(Sub _ _ Base)).
+pose proof(Bounds _ _ Big);unfold Yc6 in*;lia.
+exact(Bounds _ _ Pack).
Qed.
End Qcjd.

Module Qcje.
Import Qd0 Qan Qcjd QgE QaR QaM Qai Qh4 QQE QLw QtT QXC Qks QbJt Qci8 Qbh QzG QK0 QR9 QEp QDn QS9 Qgj QdA Qci4 QxU Qci5 QaA Qar Qaz QOB QTU Qyh Qe3 QiW Qau Qcf QZ QcR QRs Qrq Qqv QyC Qce Qam Qah Qao QAF QnK QeH QfH QnP QJ Qbw QbZ Qjs QvT Qf8 QP8 QqP QCu Qr0 Qchy QdC.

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


Import QMv QMA QuL Qn7.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QUd QVO QaU QdG QUa Qaq Qap.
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
End Qcje.

Module Qcjf.
Import QcjP QSt QcjQ Qcjb QkU QaC Qcjc Qcje QNU QOj QF1 Q6c QUE Qtm QbQ Qjd Qbq Qc0 Qac Qd0 Qan Qcjd QgE QaR QaM Qai Qh4 QQE QLw QtT QXC Qks QbJt Qci8 Qbh QzG QK0 QR9 QEp QDn QS9 Qgj QdA Qci4 QxU Qci5 QaA Qar Qaz QOB QTU Qyh Qe3 QiW Qau Qcf QZ QcR QRs Qrq Qqv QyC Qce Qam Qah Qao QAF QnK QeH QfH QnP QJ Qbw QbZ Qjs QvT Qf8 QP8 QqP QCu Qr0 Qchy QdC.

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


Import QMv QMA QuL Qn7.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QUd QVO QaU QdG QUa Qaq Qap.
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
End Qcjf.

Module Qcjg.
Import QcjQ Qac.
Import lemmas.
Import QAF QSt QHL QMP Qth QkU QaC.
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


Import QcCB Qcht Qchz QCu Qn7 QuL Qr0 Qae.
Import HostMemory.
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
End Qcjg.

Module Qcjh.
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
Import Qb1 QY QNG QML QZ QaC Qth QkU QLM QPP QN Qaq Qas QaQ Qad QaW Qct.
Open Scope N_scope.

Local Opaque evaluate guestAst Yi.


Import QHL Qbp QaR QvV QQL.
Lemma Yisz {F}(e site:state 64 F)bs tx log msg fence first hp top owns:
Y7 e bs tx msg fence first owns ->
table_heap_frame e site hp top ->w2n log+YJ<=w2n tx ->
FLOOKUP(globals site)journal_key=FLOOKUP(globals e)journal_key ->
Yeg tx log e ->Yeg tx log site.
Proof.
intros Group[H Last Al[Grow _]Bs Ts D B Keep]Below Key(Links&OldJournal).
pose proof Group as(h&_&_&_&Ptr&_&_&BT&TF&FM&MF&FH&_).
pose proof(YlE e h hp Ptr H)as Eq;subst h.
split.
- refine(Yf3b e site bs tx msg fence first hp top owns hp 0 Group H Last Grow ltac:(lia)
(or_intror eq_refl)Bs Ts D B _ Links).
intros x Bound _;exact(Keep x Bound).
- destruct OldJournal as(Old&n&Count&Room&Targets).
assert(Next:FLOOKUP(globals site)journal_key=Some(ValWord n))by now rewrite Key.
assert(Cells:forall off,off+8<=72 ->Yj site tx off=Yj e tx off).
{ intros off Fit;unfold Yj;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(Record:forall i off,w2n i<w2n n ->off+8<=32 ->
Yj site(YgQ log i)off=Yj e(YgQ log i)off).
{ intros i off Lt Fit.
destruct(YxY log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(A&Z).
unfold Yj;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split.
+refine(YeZi e site tx log hp n top n H Count(N.le_refl _)Old Last Grow Next D B _ Cells _).
*intros off r I S T b len x Seg In.
destruct(YBL e hp r b len T Seg)as(L&_&Upper).
unfold YB in In;apply Keep;lia.
*intros i off Lt Fit;apply Record;lia.
+exists n;refine(conj Next(conj Room _)).
intros i Lt;destruct(Targets i Lt)as(tab&key&val&Cell&K&V&off&I&Dom&Slot).
exists tab,key,val;rewrite !Record by lia.
refine(conj Cell(conj K(conj V _)));exists off;split;[exact I|split;[now rewrite D|]].
rewrite Cells;[exact Slot|destruct I as[<-|[<-|[<-|[]]]];lia].
Qed.
End Qcjh.

Module Qcji.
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


Import Qchk Qchl Qbj QJ Qac Qab.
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


Import QuL QavR QcGf Qar QT QdC QSD QGX Qxs QaU QQ Qab QdW Qao QJ QcZB QcZ8 Qb8g QcJ QN Qaq Qad Qam QadN Qct.
Open Scope N_scope.

Import alignment.

Import Qb8f Qb4H Qb6 Qb4C QaS Qqp QQL Qchj.


Import Qcho Qay QkU QUa Qg7 Qb8g.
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
End Qcji.

Module Qcjj.
Import QcW Qag.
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
Import QaA Qgd Qar QY QT Qda QdC QbF8 QbAr QcGO QcR QbG Qjt Qan QZ Qap QcGa QcGc QjU Qak Qbh QaF Qaj QaC QbI QaU QQ Qe8 Qnc Qab Qai Qbn QdA Qbs QdW QdG Q4y Qaf Qao QJ QcGY Qac QCo Qchu Qchv QYg QcJ QiI QbAO Qh4 Q9B QcGZ QX7 Qaa QN Qaq QG Qad Qbp Qjy Qam QbAN Qd0 Qct.
Open Scope N_scope.
Local Abbreviation move:=(Yh guestFn_move_ether).
Import Parameters.

Import Qr0 Qchy Qn7 QqP QbKu Ql7 QaA QaR Qac.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate Yi guestAst.


Import QCu QTd QsI QE5 Qb2 Qbt Qb3k Qad Qae.
Import alignment.
Import lemmas.


Import QcCu Q1L QcCt Q6c.

Lemma Yit0(s en after:S)bs tx msg fence first packet stop h owns:
YaU s bs tx msg fence first owns ->
Y85 s bs tx fence ->
table_heap_frame s en packet stop ->table_heap_frame en after h h ->
YcU after tx.
Proof.
intros(p&_&_&_&H&_&_&_&Tx&Fm&Mf&Fp&_)Cold
[Ptr Top _[Mono _]_ _ Dom Byte Keep]
[Ph Th _ _ _ _ D B K].
pose proof(eq_trans(eq_sym H)Ptr)as EPtr;injection EPtr as<-.
pose proof(eq_trans(eq_sym Top)Ph)as EPh;injection EPh as<-.
pose proof(Yhjk s bs tx fence p Cold H ltac:(lia))as R.
pose proof(YE8 s en tx p stop R H Top Mono Dom Byte ltac:(lia)Keep)as Mid.
exact(YE8 en after tx stop stop Mid Top Th(N.le_refl _)D B ltac:(lia)K).
Qed.

Lemma Yit1(after call head:S)tx written:
YcU after tx ->Yy call=Yy after ->
memaddrs call=memaddrs after ->be call=be after ->
Yo call written ->w2n tx+72<=w2n written ->
YRe call head written ->YcU head tx.
Proof.
intros Rd Eq D B H Fit(_&Dh&Bh& (hp&top&Hp&Ht&Le) &Keep).
pose proof(eq_trans(eq_sym H)Hp)as EHp;injection EHp as<-.
assert(Ha:Yo after written)by(unfold Yo;rewrite<-(f_equal snd Eq:globals call=globals after);exact H).
assert(R:YcU call tx).
{ refine(YE8 after call tx written written Rd Ha H(N.le_refl _)D B Fit _).
intros a _;rewrite(f_equal fst Eq:memory call=memory after);reflexivity. }
exact(YE8 call head tx written top R H Ht Le Dh Bh Fit(fun a Bound=>Keep a(or_introl Bound))).
Qed.
End Qcjj.

Module Qcjk.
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
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qas QOK QcM Ql7 Qn7 QuL Qol QhF QNQ QZT QcL.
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
End Qcjk.

Module Qcjl.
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
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qas QOK QcM Ql7 Qn7 QuL Qol QhF QNQ QZT QcL.
Import Parameters.


Import QciW QcCd Qb6 QiD.

Import Qcjk Qchz.
 
Lemma Yit2(s t:S)cut world item:
cache_below s cut ->YaC s world item ->YaC t world item ->cache_below t cut.
Proof.
intros Low Old New w i Actual.
destruct(live_cache_unique t world item w i New Actual)as(-> & ->).
destruct(Low world item Old)as(_&_&_&_&_&_&_&_&_&_&_&Limit&_).
destruct New as(_&_&_&_&_&W&Slot&B&Room&Base&Width&Stride&Min&K&N&O&_&Body).
exact(conj W(conj Slot(conj B(conj Room(conj Base(conj Width(conj Stride(conj Min(conj K(conj N(conj O(conj Limit Body)))))))))))).
Qed.

Lemma Yit3(s t:S)cut world item bs:
cache_below s cut ->YaC s world item ->Ycd s world bs ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
(forall a,w2n world<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a) ->
cache_below t cut.
Proof.
intros Low Old(_&_&_&tab&_&_&_&_&Eq&Span&_)G Keep w i New.
pose proof Old as(h&_&_&_&_&Key& (_&Field) &_&Room&Ready).
pose proof New as(top&_&_&_&_&Key' & (_&Field') &_&_&Ready').
rewrite G,Key in Key';injection Key' as<-.
unfold Yj in Field,Field';rewrite Eq in Field;injection Field as ->.
rewrite Keep in Field' by(rewrite Yq by(pose proof(w2n_lt bs);lia);lia).
rewrite Eq in Field';injection Field' as Addr.
assert(Word:forall j,j<=80 ->YNP t(Yx item)j=YNP s(Yx item)j).
{ intros j J;unfold YNP,Yj;rewrite Keep;[reflexivity| |];rewrite Yq by(pose proof(w2n_lt bs);lia);lia. }
assert(Id:i=item).
{ rewrite<-(YqK t top i(YaQ t top i Ready')),<-Addr.
rewrite<-(YqK s h item(YaQ s h item Ready))at 2.
unfold YBH;repeat rewrite Word by lia;reflexivity. }
subst i;exact(Yit2 s t cut world item Low Old New world item New).
Qed.
End Qcjl.

Module Qcjm.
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
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qas QOK QcM Ql7 Qn7 QuL Qol QhF QNQ QZT QcL.
Import Parameters.


Import QciW QcCd Qb6 QiD.

Import Qcjk Qchz.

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
End Qcjm.

Module Qcjn.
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

Import QbKC QAF Qchz Qcht Qap QbZ.
Import HostMemory.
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
End Qcjn.

Module Qcjo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QXx Qbw QdP Qag Qab QQ QG Qaf QJ Qao Qaa QNR QgI Qbg QcD QN QT QaV Qbq QaU QcR Qbh Qam Qtm QOj QpP Qa2.
Import Base.
Import words alignment.
Import lemmas.
Import QU Qoo Qalc Qci QcH Qel Qa2 QdZ QJ Qaf QOj QaN QtS QbIt Qam Qao QpP QbIu QaD Qa0 Qjd QUw Qp4 QtB QT QQ Qab QN QZ Qac QbEI Q1B Qb2 Qaq.
Import SourceSemantics Parameters.
Import Qcs Qqe QbN Ql3 QfO Qft QcY QaS Qdx QaM QG QuX QiY QfM Qdy Qcv Qax QcR QaV Qaa Qae Qad Q8S Q0L.
Open Scope N_scope.

Import QcCE.
Definition Yit4 f:=YIZ f&&negb(bool_decide(f=strlit "validate_authorization_checks")).
Lemma Yit5 f:Yit4 f=true ->
YIZ f=true/\f<>strlit "validate_authorization_checks".
Proof.
unfold Yit4;intros W;apply andb_prop in W as(A&N);split;[exact A|intros ->;discriminate N].
Qed.






Import QcCH QcCG QbKk.
End Qcjo.

Module Qcjp.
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

Import QbKC QAF Qchz Qcht Qap QbZ.
Import HostMemory.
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
End Qcjp.
