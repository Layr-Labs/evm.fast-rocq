From Candidate Require Import ProofBatch0085 ProofBatch0080 ProofBatch0073 ProofBatch0054 ProofBatch0040 ProofBatch0047 ProofBatch0089 ProofBatch0006 ProofBatch0000 ProofBatch0021 ProofBatch0046 ProofBatch0019 ProofBatch0081 ProofBatch0028 ProofBatch0002 ProofBatch0074 ProofBatch0011 ProofBatch0055 ProofBatch0057 ProofBatch0044 ProofBatch0023 ProofBatch0058 ProofBatch0007 ProofBatch0072 ProofBatch0001 ProofBatch0003 ProofBatch0005 ProofBatch0010 ProofBatch0009 ProofBatch0004 ProofBatch0038 ProofBatch0037 ProofBatch0012 ProofBatch0025 ProofBatch0039 ProofBatch0032 ProofBatch0024 ProofBatch0066 ProofBatch0022 ProofBatch0067 ProofBatch0036 ProofBatch0063 ProofBatch0029 ProofBatch0018 ProofBatch0014 ProofBatch0013 ProofBatch0056 ProofBatch0035 ProofBatch0008 ProofBatch0082 ProofBatch0079 ProofBatch0051 ProofBatch0083 ProofBatch0084 ProofBatch0062 ProofBatch0077 ProofBatch0076 ProofBatch0059 ProofBatch0064 ProofBatch0043 ProofBatch0070 ProofBatch0045 ProofBatch0078 ProofBatch0086 ProofBatch0041 ProofBatch0026 ProofBatch0034 ProofBatch0061 ProofBatch0053 ProofBatch0049 ProofBatch0052 ProofBatch0042 ProofBatch0050 ProofBatch0020 ProofBatch0071 ProofBatch0030 ProofBatch0031 ProofBatch0033 ProofBatch0065 ProofBatch0060 ProofBatch0069 ProofBatch0075 ProofBatch0068 ProofBatch0087 ProofBatch0088 ProofBatch0017.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory GasLimit.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.pancake Require panLang.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation Challenge NatE Observations SubmissionModel.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.coretypes Require option.
From InitE.Baseline Require Submission.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
Module QbOK.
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
Import Qju Qb9z QQy QaE QaJ Qau Qat.
Open Scope N_scope.
  Definition Yhz bs pl bo tx log msg(fence:word 64)L item:=Yau(fun b len=> (b=bs/\len=80) \/(b=tx/\len=72) \/(b=msg/\len=176) \/(b=log/\len=YP) \/ (b=log/\len=w2n fence-w2n log) \/(b=pl/\len=64) \/(b=bo/\len=72) \/exists r,List.In r L/\YV r b len)item.
Lemma YfxO {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first L ws item kb:YbV s ws item kb bs pl rows n bo arr tx log builder msg fence first ->Yhz bs pl bo tx log msg fence L item ->Yau(Yf47 s bs pl rows n bo arr tx log builder msg fence first L)item.
Proof.
intros(_&_&_&hp&old&fresh&warm&Lay&Sep)Gap b len c k I Seg.
destruct I as[[A|[A|[A|[A|(r& (hq&o2&f2&w2&Lay2&Ext&I) &Sg)]]]]|[A|[A|A]]];try solve[apply(Gap b len c k);[tauto|exact Seg]].
apply in_app_or in I as[Inner|I].
{ apply(Gap b len c k);[do 7 right;exists r;auto|exact Seg]. }
pose proof Lay as(_&_&_&_&_&_&_&_&_&_&Bl&Tl&Wl&Gr&_).
pose proof Lay2 as(_&_&_&_&_&_&_&_&_&_&Bo&To&Wo&Gr2&_).
assert(RdA:forall x,List.In x((old++fresh)++warm) ->Ybl s hp x)by(intros x J;exact(proj1(proj1 Gr x J))).
assert(RdB:forall x,List.In x((o2++f2)++w2) ->Ybl s hq x)by(intros x J;exact(proj1(proj1 Gr2 x J))).
assert(Eo:o2=old)by(apply(Yz4 s bs _ hq hp o2 old Bo Bl);intros x J;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;left;exact J).
assert(Ef:f2=fresh)by(apply(Yz4 s tx _ hq hp f2 fresh To Tl);intros x J;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;right;exact J).
assert(Ew:w2=warm)by(apply(Yz4 s msg _ hq hp w2 warm Wo Wl);intros x J;[apply RdB|apply RdA];apply in_or_app;right;exact J).
subst o2 f2 w2.
pose proof(Sep r I c k b len(or_intror Seg)Sg)as Away.
unfold YU in*;tauto.
Qed.
End QbOK.
Module QbOL.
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
Import QaD Qb9V QbNf Qb9k QA1 Qb9Z QbNh QbNj Qas QZ QT Qa4 QU Qrz Qve Qwr Qvo QaE QnT QQ QtJ Qij Qab Qb8x QN Qau Qat QLj QbAX Qae QcU QbO.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YfxP {F}(s t:state 64 F)r:panSem.code s=Yi ->evaluate(Yh guestFn_record_pre_state_read,s)=(r,t) ->forall key,List.In key[journal_key;strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros C Run key K.
exact(YbU _ _(@Yoh F key) (Yh guestFn_record_pre_state_read)ltac:(destruct K as[<-|[<-|[<-|[]]]];vm_compute;reflexivity)s t r C Run).
Qed.
Theorem YfxQ {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp prior kbuf address lo L key result:let builder:=BuilderKeyBuffer buf in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp in let R:=fun x=>YbN x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in mapped s ->w2n log+YP<=w2n tx ->Yfv s bs key ->G s ->R s ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return result),t) -> (forall ptr,88<=w2n ptr ->w2n ptr+8<=w2n bs ->memory t ptr=memory s ptr) /\G t/\R t.
Proof.
intros builder G R M After Ready Before Rows K Run.
pose proof Rows as(_& (_&_&_&_&_&RM&_&Ext&_) &_).
pose proof(Yf2i s bs pl rows n bo arr tx log builder msg fence first L RM Ext)as Tables.
set(O:=YIv(YS bs pl rows n bo arr tx log builder fence first)L).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
pose proof Tables as(hp&os&fs&ws&H&A&Lim&_&_&_&_&_&Bsg&_).
destruct(YfwE s bs key hp H A Ready)as(tab&Slot&Target).
destruct(Yp7 s t bs tab result(proj1 M)Bsg Slot Run)as(en&fin&ret&addr&Entry&Exit&Input&T&Key&V&Body).
unfold Ya in K,Input;rewrite K in Input;injection Input as<-.
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(SlotE:Yl en bs 72=Word tab)by(change(Yl(Yj en)bs 72=Word tab);rewrite Entry;exact(proj2 Slot)).
assert(TargetE:mark_key en tab key).
{ destruct Target as(h&r&P&Rq&Row&Q);exists h,r;split.
- change(Yn(Yj en)h);now rewrite Entry.
- exact(conj Rq(conj(YiZ s en h r Entry Row)Q)). }
destruct(Yfw8 en fin bs tx msg fence first tab key(n2w 1)ret O BsR TxR MsgR Me(Ywg s en bs tx msg fence first O Entry Tables) (or_introl SlotE) (Yfw2 en O tab key TargetE)T Key V Body)as(Final&Protected&_).
pose proof(Ywg fin t bs tx msg fence first O Exit Final)as Own.
assert(Keep:forall b len a,O b len ->YD b len a ->memory t a=memory s a).
{ intros b len a U C;change(memory(Yj t)a=memory(Yj s)a);rewrite Exit,<-Entry;exact(Protected b len a U C). }
split.
{ intros ptr Lp Up;apply(Keep(n2w 88)(w2n bs+80-88)ptr).
- left;left;left;unfold YbE;do 5 right;auto.
- unfold YD;change(w2n(n2w 88:word 64))with 88;lia. }
split;[exact(YfwF head s t bs pl rows n bo arr tx log buf cell dir floor packet endp msg fence first key result M Before Ready ltac:(unfold Ya;exact K)Run)|].
destruct(Yf73(Yh guestFn_record_pre_state_read)s t hp(Some(panSem.Return result))ltac:(vm_compute;reflexivity)M H A Lim Run Logic.I)as(stop&Ptr&_&Grow&_).
pose proof(Yf3q s t bs tx msg fence first O hp result Tables M Run H)as Mutable.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&B&_).
assert(Inner:forall q b len a,List.In q L ->YV q b len ->YD b len a ->memory t a=memory s a).
{ intros q b len a I Seg Cell;apply(Keep b len a);[right;exists q;auto|exact Cell]. }
pose proof(Yf2j s t bs pl rows n bo arr tx log builder msg fence first L hp stop RM Ext H Ptr Grow Dom B Inner Own)as Et.
destruct RM as(h&old&fresh&warm&Lay).
pose proof(Ydo s hp h H(proj1 Lay))as E;subst h.
destruct Own as(top&old' &fresh' &warm' &Pt&Al&Hi&BT&TF&FM&MF&Fh&Bs&Ts&Bl&Tl&Wl&Gr&ND&Bounds).
pose proof(Ydo t stop top Ptr Pt)as E;subst top.
pose proof Lay as(_&_&_&_&_&_&_&_&Bs0&Ts0&_).
refine(Yf31 s t bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo hp stop old fresh warm old' fresh' warm' L Rows Lay _ Grow After Dom B _ _ _ Et Mutable _).
+refine(conj Pt(conj Al(conj Hi(conj BT(conj TF(conj FM(conj MF(conj Fh(conj Bs(conj Ts(conj Bl(conj Tl(conj Wl(conj _(conj ND _))))))))))))))).
*exact(Yf12 t stop _ O _(fun b len Own=>or_introl Own)Gr).
*intros b len Own;exact(Bounds b len(or_introl Own)).
+intros name I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];try congruence;apply(YfxP s t _(proj1 M)Run);cbn;auto.
+intros a Cell;exact(Keep tx 72 a TxR Cell).
+intros a Cell;apply(Keep log YP a);[left;left;left;right;right;right;left;right;split;reflexivity|exact Cell].
+intros q I b len a;exact(Inner q b len a I).
Qed.
End QbOL.
Module QbOM.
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
Import QeO QaD Qio QcH Qb9V QbNf QbNg Qb9k QA1 Qb9Z QbNh Qup QbNj Qas QZ Qa4 QU Qve Qwr Qvo QaE QnT QQ Qba Qij Qab QcF Qb8x QN Qau Qat Qaz QLj QaT QbAX QbE Qa0.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Lemma YfxR {F}(head s:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop tab(owns:word 64->N->Prop):YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->Yl s tx 24=Word tab ->owns(YE bs)64 ->Yaj bs tx ->Yfw1 s owns tab(YE bs).
Proof.
intros G D O(_&Gap)h r P Eq Ready.
pose proof(proj1 G)as(_& (hp&parts&records&zones&old&fresh&index&H&Dir&Block&Tx&Group&Strong&_) &_).
pose proof(Ydo s hp h H P)as E;subst h.
set(spec:=Build_record_table 24 52 56 32).
assert(Member:List.In spec tx_rows)by(unfold spec,tx_rows;cbn[List.In];tauto).
destruct(Ybv s tx _ _ spec Tx Member)as(pre&target&post&Parts& ((_&Slot) &Size&_)).
change(Yl s tx 24=Word(Yo target))in Slot.
assert(I:List.In target(old++fresh))by(apply in_or_app;right;rewrite Parts;apply in_elt).
assert(target=r)by(apply(Yba s hp hp target r(proj1(proj1 Group target I))Ready);congruence).
subst target;right;split.
- apply(Strong r I);right;exists 24;split;[cbn;tauto|exact Slot].
- change(Yaw r=52)in Size;rewrite Size.
assert(Fit:w2n(YE bs)+52<=dimword 64)by(pose proof(w2n_lt tx);lia).
split;[exact Fit|intros a(j&Jj& ->)].
exists(YE bs),64;split;[exact O|].
unfold YD;rewrite(YoW(YE bs)52 j Fit Jj).
assert(Al:aligned 3(YE bs))by(apply aligned_align);apply aligned_w2n in Al;change(w2n(YE bs)mod 8=0)in Al.
pose proof(N.div_mod(w2n(YE bs))8 ltac:(discriminate));lia.
Qed.
Lemma YfxS {F}(s t:state 64 F)r:panSem.code s=Yi ->evaluate(Yep 24 "k",s)=(r,t) ->forall key,List.In key[journal_key;strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros C Run key K.
exact(YbU _ _(@Yoh F key) (Yep 24 "k")ltac:(destruct K as[<-|[<-|[<-|[]]]];vm_compute;reflexivity)s t r C Run).
Qed.
Theorem YfxT {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp prior kbuf address lo L:let builder:=BuilderKeyBuffer buf in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp in let R:=fun x=>YbN x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in mapped s ->w2n log+YP<=w2n tx ->Yaj bs tx ->G s ->R s ->Ya s(strlit "k")(YE bs) ->evaluate(Yep 24 "k",s)=(None,t) ->G t/\R t.
Proof.
intros builder G R M After Order Before Rows K Run.
pose proof Rows as(_& (_&_&_&_&_&RM&_&Ext&_) &_).
pose proof(Yf2i s bs pl rows n bo arr tx log builder msg fence first L RM Ext)as Tables.
set(O:=YIv(YS bs pl rows n bo arr tx log builder fence first)L).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
set(spec:=Build_record_table 24 52 56 32).
assert(Member:List.In spec tx_rows)by(unfold spec,tx_rows;cbn[List.In];tauto).
pose proof Tables as(hp&os&fs&ws&H&A&Lim&_&_&_&_&_&_&Tsg&_&Tx&_).
destruct(Ybv s tx _ _ spec Tx Member)as(pre&item&post&Parts& (Slot&_)).
set(tab:=Yo item).
set(key:=YE bs).
destruct(Ymj s t 24 "k" tx tab key(proj1 M)Tsg Slot K Run)as(en&fin&ret&T&Key&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(SlotE:Yl en tx 24=Word tab)by(change(Yl(Yj en)tx 24=Word tab);rewrite Entry;exact(proj2 Slot)).
pose proof(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp s en Entry Before)as Pre.
assert(Mark:Yfw6 en bs tx tab)by(right;exists spec;split;[exact Member|split;[cbn;tauto|exact SlotE]]).
pose proof(active_key_region bs pl rows n bo arr tx log builder)as Reg.
split.
- apply(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp fin t Exit).
exact(YfwA head en fin bs pl rows n bo arr tx log buf cell dir floor packet endp msg fence first tab key(n2w 1)ret Me Pre Mark(YfxR head en bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp tab _ Pre SlotE(or_introl(or_introl Reg))Order)T Key V Body).
- assert(Q:Yfw1 en O tab key).
{ exact(YfxR head en bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp tab O Pre SlotE(or_introl(or_introl Reg))Order). }
destruct(Yfw8 en fin bs tx msg fence first tab key(n2w 1)ret O BsR TxR MsgR Me(Ywg s en bs tx msg fence first O Entry Tables)Mark Q T Key V Body)as(Final&Protected&_).
pose proof(Ywg fin t bs tx msg fence first O Exit Final)as Own.
assert(Keep:forall b len a,O b len ->YD b len a ->memory t a=memory s a).
{ intros b len a U C;change(memory(Yj t)a=memory(Yj s)a);rewrite Exit,<-Entry;exact(Protected b len a U C). }
destruct(Yf73(Yep 24 "k")s t hp None ltac:(vm_compute;reflexivity)M H A Lim Run Logic.I)as(stop&Ptr&_&Grow&_).
pose proof(Yf3p s t bs tx msg fence first O hp spec "k" key Tables Member M K Run(or_intror(or_introl eq_refl))H)as Mutable.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&B&_).
assert(Inner:forall q b len a,List.In q L ->YV q b len ->YD b len a ->memory t a=memory s a).
{ intros q b len a I Seg Cell;apply(Keep b len a);[right;exists q;auto|exact Cell]. }
pose proof(Yf2j s t bs pl rows n bo arr tx log builder msg fence first L hp stop RM Ext H Ptr Grow Dom B Inner Own)as Et.
destruct RM as(h&old&fresh&warm&Lay).
pose proof(Ydo s hp h H(proj1 Lay))as E;subst h.
destruct Own as(top&old' &fresh' &warm' &Pt&Al&Hi&BT&TF&FM&MF&Fh&Bs&Ts&Bl&Tl&Wl&Gr&ND&Bounds).
pose proof(Ydo t stop top Ptr Pt)as E;subst top.
pose proof Lay as(_&_&_&_&_&_&_&_&Bs0&Ts0&_).
refine(Yf31 s t bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo hp stop old fresh warm old' fresh' warm' L Rows Lay _ Grow After Dom B _ _ _ Et Mutable _).
+refine(conj Pt(conj Al(conj Hi(conj BT(conj TF(conj FM(conj MF(conj Fh(conj Bs(conj Ts(conj Bl(conj Tl(conj Wl(conj _(conj ND _))))))))))))))).
*exact(Yf12 t stop _ O _(fun b len Own=>or_introl Own)Gr).
*intros b len Own;exact(Bounds b len(or_introl Own)).
+intros name I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];try congruence;apply(YfxS s t _(proj1 M)Run);cbn;auto.
+intros a Cell;exact(Keep tx 72 a TxR Cell).
+intros a Cell;apply(Keep log YP a);[left;left;left;right;right;right;left;right;split;reflexivity|exact Cell].
+intros q I b len a;exact(Inner q b len a I).
Qed.
End QbOM.
Module QbON.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QeO Qio Qml QcD QD4 Qju QbNf QbNg QA1 QbNh Qup QbOM QbNj Qas QZ QT Qag QU Qrz Qav QQ Qba QtJ Qab QN Qat QsA Qo3 Qaz QaT Qae QbE Qa0 QcU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Example setter_ws:keeps_key(strlit "ws")YmX(Yh guestFn_htab_set)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YfxU {F}(s t:state 64 F)ws item kb bs pl rows n bo arr tx log builder msg fence first tab key value ret:YbV s ws item kb bs pl rows n bo arr tx log builder msg fence first ->Yfw6 s bs tx tab ->Yfw1 s(YnU ws item bs pl rows n bo arr tx log builder fence first)tab key ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YbV t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros P Slot Q M T K V Run.
pose proof(YG4 s ws item kb bs pl rows n bo arr tx log builder msg fence first P)as Tables.
set(O:=YnU ws item bs pl rows n bo arr tx log builder fence first).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
destruct(Yfw8 s t bs tx msg fence first tab key value ret O BsR TxR MsgR M Tables Slot Q T K V Run)as(Post&Keep&_).
pose proof Tables as(hp&_&_&_&H&Al&Lim&_).
destruct(YqA s t hp ret M H Al Lim Run)as(_&stop&Ptr&_&Grow&Cap).
destruct P as((h&Old&_&_&Low&C) &A&Gap&_).
refine(YRo t ws item kb bs pl rows n bo arr tx log builder msg fence first _ A Gap Post).
unfold Yn in Old,H;rewrite H in Old;injection Old as<-.
destruct Post as(h' &_&_&_&Hp&Align&_).
unfold Yn in Hp,Ptr;rewrite Ptr in Hp;injection Hp as<-.
exists stop;refine(conj Ptr(conj Align(conj Cap(conj Low _)))).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(Yjd s t hp stop ws item C Grow _ D B _).
- exact(Yao _ _(proj1 decoder_keeps_ws) (_,s)(proj1 M)setter_ws _ _ Run).
- intros b len a Reg Cell;exact(Keep b len a(or_intror Reg)Cell).
Qed.
Lemma YfxV {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp ws cache kb:let builder:=BuilderKeyBuffer buf in YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp s ->YbV s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yaj bs tx ->mapped s ->Ya s(strlit "k")(YE bs) ->evaluate(Yep 24 "k",s)=(None,t) ->YbV t ws cache kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros builder Before Prefix Order M K Run.
pose proof(proj1(proj1 Before))as Tables.
set(spec:=Build_record_table 24 52 56 32).
assert(Member:List.In spec tx_rows)by(unfold spec,tx_rows;cbn[List.In];tauto).
pose proof Tables as(hp&os&fs&warm&H&A&Lim&_&_&_&_&_&_&Tsg&_&Tx&_).
destruct(Ybv s tx _ _ spec Tx Member)as(pre&item&post&Parts& (Slot&_)).
set(tab:=Yo item).
set(key:=YE bs).
destruct(Ymj s t 24 "k" tx tab key(proj1 M)Tsg Slot K Run)as(en&fin&ret&T&Key&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(SlotE:Yl en tx 24=Word tab)by(change(Yl(Yj en)tx 24=Word tab);rewrite Entry;exact(proj2 Slot)).
pose proof(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp s en Entry Before)as Pre.
assert(Mark:Yfw6 en bs tx tab)by(right;exists spec;split;[exact Member|split;[cbn;tauto|exact SlotE]]).
pose proof(active_key_region bs pl rows n bo arr tx log builder)as Reg.
apply(YcV fin t ws cache kb bs pl rows n bo arr tx log builder msg fence first Exit).
refine(YfxU en fin ws cache kb bs pl rows n bo arr tx log builder msg fence first tab key(n2w 1)ret(YcV s en ws cache kb bs pl rows n bo arr tx log builder msg fence first Entry Prefix)Mark _ Me T Key V Body).
refine(YfxR head en bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp tab _ Pre SlotE _ Order).
left;now left.
Qed.
Lemma YfxW {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ws cache kb key result:YbV s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yfv s bs key ->mapped s ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return result),t) ->YbV t ws cache kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Prefix Ready M K Run.
pose proof(YG4 s ws cache kb bs pl rows n bo arr tx log builder msg fence first Prefix)as Tables.
pose proof Tables as(hp&os&fs&warm&H&A&Lim&_&_&_&_&_&Bsg&_).
destruct(YfwE s bs key hp H A Ready)as(tab&Slot&Target).
destruct(Yp7 s t bs tab result(proj1 M)Bsg Slot Run)as(en&fin&ret&addr&Entry&Exit&Input&T&Key&V&Body).
unfold Ya in K,Input;rewrite K in Input;injection Input as<-.
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(SlotE:Yl en bs 72=Word tab)by(change(Yl(Yj en)bs 72=Word tab);rewrite Entry;exact(proj2 Slot)).
assert(TargetE:mark_key en tab key).
{ destruct Target as(h&r&P&Rq&Row&Q);exists h,r;split.
- change(Yn(Yj en)h);now rewrite Entry.
- exact(conj Rq(conj(YiZ s en h r Entry Row)Q)). }
apply(YcV fin t ws cache kb bs pl rows n bo arr tx log builder msg fence first Exit).
exact(YfxU en fin ws cache kb bs pl rows n bo arr tx log builder msg fence first tab key(n2w 1)ret(YcV s en ws cache kb bs pl rows n bo arr tx log builder msg fence first Entry Prefix) (or_introl SlotE) (Yfw2 en _ tab key TargetE)Me T Key V Body).
Qed.
End QbON.
Module QbOO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import panLang.
Import QbFj QZ QT Qa4 FirstDirectRows QwW Qaa QbQ Qap QFc QaG QgJ QdJ QQ Qba Qij Qct QJ QN Qaz Qbz.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import list.
Import ListNotations.
Local Example warm_globals:forallb(fun k=>call_global_check k(enabled(YHB k))(Yh guestFn_warm_storage_key))frame_keys=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YfxX {F}(x z:state 64 F)ev rec floor:YH ev ->floor<=w2n ev -> (forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) -> (forall addr,floor<=w2n addr ->memory z addr=memory x addr) ->Ya9 x ev rec ->Ya9 z ev rec.
Proof.
intros(_&Roof&_)Gap Gk Mem(V&C&B&Stack).
change(w2n ev+280<=2965299200)in Roof.
assert(Upper:forall i,i<=232 ->Yl z ev i=Yl x ev i).
{ intros i Small;unfold Yl;apply Mem;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[unfold YF;rewrite Gk by(cbn;tauto);exact V|split;[rewrite Gk by(cbn;tauto);exact C|split;[unfold empty_word in*;rewrite Gk by(cbn;tauto);exact B|]]].
destruct Stack as(base&h&cap&fp&top&Facts);exists base,h,cap,fp,top;rewrite !Upper by lia;rewrite !Gk by(cbn;tauto);exact Facts.
Qed.
Lemma YfxY {F}(x z:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec a b args p ls rt v:mapped x ->YH ev ->Ya9 x ev rec ->Ydk x bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals x)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx ->QJ.entry_call x(strlit "warm_storage_key")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->Ya9 z ev rec.
Proof.
intros M Fr Live(R&_&Links)K Order En Body.
pose proof(proj1 M)as C.
pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _ C En Yxg)as ->.
refine(YfxX x z ev rec scratchStart Fr(proj1 Fr)_ _ Live).
- intros k In;exact(YbU k _(@Yoh F k)_(proj1(forallb_forall _ _)warm_globals k In) (set_locals ls(dec_clock x))z _ C Body).
- pose proof(YgW x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ R eq_refl eq_refl eq_refl eq_refl)as R'.
exact(YfZA(set_locals ls(dec_clock x))z ev bs pl rows n bo arr tx log builder msg fence first v M R' (proj1 Live)Fr Links K Order Body).
Qed.
End QbOO.
Module Qql.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qam Qap Qab Qax QdH QZ QaK.
Import asm.
Import QaO QmZ QQ QaP Qf0 QpE QJ.
Import alignment.
Import Qbe QaK QaO Qam QU Qap QZ Qa7 Qaa QN QT QnC QQ.
Import Parameters SourceSemantics.
Import QaZ.
Import QQ Qab Q4b Qac QP5.
Import SourceAllocation.
Import QE1 Qbu Qa2 Qb1.
Import QT QN QU Qcf Qa4 Qbc QaQ Qap Qaa QZ QaG QeG QaH FrameIterationWork QJ Qab.
Import Parameters.
Import Qby Qam QZ Qgu Qak Qaq QbQ QEx Qa2.
Import Qfa QmC QaK QaO Qbr Qbu QaV QaG QV0 Qkh.
Import ProtectedGlobal QAB.
Import Qg2 QdU Qar QBh.
Import Qa4 Qcf QrV Qax Qmv Qe0 Qbf QbK QQ QBV Qjy SiteTracker Qbo Qaj QO8 QmM Qgp Qvj QeY QAb Qhq Qqb.
Import Qi9 Qaa QbD Qfx Qac Ql5 QwK Qb1.
Import SourceSemantics.
Import Qgp Qab QbEC QbEI Q7k Qlk QC7 Qbv QaK QJn Qa5z Qa4 Qbr Qco Qgu Qs6 QbEF QvD QsU QO8 QmM QaB.
Import QAB QdU Qar QbD QBV QjM QlI QrZ Qg0 Qli Qbf Qf2 Qmx QAb Qhq Qcf Qfx QbK QaO Qbe QrV Qi9 SiteTracker.
Import QbEJ QGj QaM Qq8.
Import QbEK Qkh.
Import QT QN Qam QU QQ QZ Qap Qa2 Qpy QaO QaK Qa7 QaZ QsU QC7 Qlk Qtj QaM QcA Qaj QmC Qbr Qa5 Qax Qlt Qak Qt9 Qac Qar Qbv Qco Qaa QbQ Qos QG QJ QHb Qqz.
Import MessageFields QaG.
Import QSe Ql4 QBF Qf2 QbEM Qji QdU QtB QO8 QeY QbEI Qs6.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Opaque Yi guestAst evaluate dispatcher.
  Lemma YfxZ {F}(s t o:state 64 F)ev rec:YH ev ->w2n rec+104<=w2n ev ->globals t=globals s -> (forall a,(forall i,List.In i Ykg ->a<>(ev+n2w i)%w) ->memory t a=memory s a) ->YdX o s ev rec ->YdX o t ev rec.
Proof.
intros Fe Gap Gl Keep(Sx&Os).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
pose proof(YcS s ev rec Sx)as Rlo.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Kp:forall a,(w2n a<w2n ev \/w2n ev+280<=w2n a \/exists j,List.In j[8;16;88;136;232] /\a=(ev+n2w j)%w) ->memory t a=memory s a).
{ intros a A;apply Keep;intros i I E;subst a.
assert(Ii:i<=216)by(cbn in I;intuition lia).
destruct A as[A|[A|(j&J&E)]];[rewrite Off in A by lia;lia|rewrite Off in A by lia;lia|].
apply(f_equal(@w2n 64))in E;rewrite !Off in E by(cbn in J;intuition lia);cbn in I,J;intuition lia. }
assert(Ro:forall off,off<64 ->w2n(rec+n2w off)%w=w2n rec+off)by(intros off O;apply Yq;change(dimword 64)with 18446744073709551616;lia).
split.
- apply(YfXB s t ev rec Fe Gap);[intros k _;rewrite Gl;reflexivity|intros i I;apply Kp;right;right;exists i;split;[cbn in*;intuition|reflexivity]|intros off O;apply Kp;left;rewrite Ro by lia;lia|exact Sx].
- intros a A;rewrite Kp;[exact(Os a A)|].
destruct A as([(off&L& ->)|Hi] &_);[left;rewrite Ro by lia;lia|right;left;exact Hi].
Qed.
Lemma Yfxa {F}(s t o:state 64 F)ev rec a e:YwN Ykg a e=true ->YH ev ->w2n rec+104<=w2n ev ->YdX o s ev rec ->evaluate(panLang.Store a e,s)=(None,t) ->YdX o t ev rec.
Proof.
intros Safe Fe Gap Bs Run;pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s a)as[[[dst]| |]|]eqn:A,(eval s e)as[v|]eqn:V;try discriminate E.
destruct(mem_stores _ _ _ _)eqn:St in E;try discriminate E.
destruct(YB8 _ _ _ s ev dst v Safe(proj1(proj1(proj1 Bs)))A V)as(i&scalar&In& -> & ->).
exact(YfxZ s t o ev rec Fe Gap(proj2(Ybr _ _ _ _ Run)) (fun addr Away=>proj2(proj2(YbT _ _ _ _ _ _ A V Run))addr(Away i In))Bs).
Qed.
Lemma Yfxb {F}(s t o:state 64 F)ev rec:mapped s ->YH ev ->w2n rec+104<=w2n ev ->YdX o s ev rec ->evaluate(YqQ,s)=(None,t) ->YdX o t ev rec.
Proof.
intros M Fr Gap Bs Run;pose proof(proj1(proj1(proj1 Bs)))as Ev.
assert(Gl:globals t=globals s).
{ apply fmap_eq_flookup;intro k;exact(YbU k _(YbM k 3)(YqQ)ltac:(vm_compute;reflexivity)s t None(proj1 M)Run). }
apply(YfxZ s t o ev rec Fr Gap Gl);[|exact Bs].
rewrite evaluate_eqn in Run;cbn[YqQ evaluate_body]in Run;destruct(eval s _)as[[[w]| |]|]eqn:Test;try discriminate Run.
destruct(negb _)in Run;[|rewrite evaluate_eqn in Run;injection Run as<-;reflexivity].
assert(Fn:FLOOKUP(panSem.code s)(strlit "credit_state_gas_refund")=Some([(strlit "amount",One)],(Yh guestFn_credit_state_gas_refund,One)))by(rewrite(proj1 M);vm_compute;reflexivity).
destruct(YYa s t _ _(panLang.Const(n2w 183600))(n2w 183600)_ Fn eq_refl Run)as(out&z&Call& ->).
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Dom:forall i,List.In i[64;72;192] ->memaddrs s(ev+n2w i)%w).
{ intros i I;apply(Ycr s ev i M Fr);destruct I as[<-|[<-|[<-|[]]]];lia||reflexivity. }
pose proof(YayZ entry z ev _ _ _(n2w 183600)out(proj1 M)Ev eq_refl Dom(Ybx entry ev 64)(Ybx entry ev 72)(Ybx entry ev 192)Call)as(_&_&_&Other).
intros addr Away;apply Other;apply Away;cbn[Ykg List.In];auto 8.
Qed.
Lemma Yfxc {F}(s t o:state 64 F)ev rec r:mapped s ->YH ev ->w2n rec+104<=w2n ev ->YdX o s ev rec ->evaluate(YLr,s)=(r,t) ->YaX r ->YdX o t ev rec.
Proof.
intros M Fr Gap Qs Run Flow.
set(Q:=fun x=>YdX o x ev rec).
assert(Transfer:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)by(intros x y E _ _ B;exact(YsT o x y ev rec E B)).
assert(Calls:forall site f args,YcN f=true ->YJ site f args ->YcR YLr s Q site f args)by(intros site f args Se Here;exact(Yli YLr s o ev rec site f args M Fr Gap Se Here)).
exact(YvW YLr s Q Transfer _(Yqm YLr s Q Transfer YcN Calls M 2)M YLr reject_push_effect s r t(reached_root _ _)Qs Run Flow).
Qed.
Lemma Yfxd {F}(s t o:state 64 F)ev rec rv:mapped s ->YH ev ->w2n rec+104<=w2n ev ->YdX o s ev rec ->evaluate(YTn,s)=(Some(panSem.Return rv),t) ->YdX o t ev rec.
Proof.
intros M Fr Gap Is Run;rewrite reject_refund_shape in Run.
destruct(YaG(Ywf 64 "gas")_ _ _ _ eq_refl Run)as(u&A&Rest).
destruct(YaG(Ywf 72 "reservoir")_ _ _ _ eq_refl Rest)as(v&B&End).
destruct(YaG YqQ _ _ _ _ eq_refl End)as(w&Cond&Push).
pose proof(Yfxa s u o ev rec(YfP(strlit "ev")64)(Op Add[Ybc(strlit "ev")64;Var Local(strlit "gas")])eq_refl Fr Gap Is A)as Iu.
pose proof(Yfxa u v o ev rec(YfP(strlit "ev")72)(Op Add[Ybc(strlit "ev")72;Var Local(strlit "reservoir")])eq_refl Fr Gap Iu B)as Iv.
pose proof(YI _ _ _ _ B(YI _ _ _ _ A M))as Mv.
pose proof(Yfxb v w o ev rec Mv Fr Gap Iv Cond)as Iw.
exact(Yfxc w t o ev rec _(YI _ _ _ _ Cond Mv)Fr Gap Iw Push Logic.I).
Qed.
  Theorem Yfxe {F}(s t:state 64 F)ev rec flag:mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->evaluate(Ybn,s)=(Some(panSem.Return flag),t) ->flag<>ValWord(n2w 1) ->flag=ValWord(n2w 0) /\YdX s t ev rec.
Proof.
intros M Fr Gap Sx Run Reject.
pose proof Sx as((Ev&Cur& (empty&Empty) &Placed) &_).
destruct(YfRH s t ev empty flag(proj1 M)Ev Empty Run Reject)as(Zero&u&last&At&Branch&End&Gl&Mem).
split;[exact Zero|].
pose proof(path_mapped _ _ _ _ M At)as Mu.
assert(Iu:YdX s u ev rec).
{ apply(YfxZ s u s ev rec Fr Gap Gl);[|exact(conj Sx(fun a _=>eq_refl))].
intros addr Away;apply Mem;intros i In;apply Away;cbn[Ykg List.In]in*;tauto. }
pose proof(Yfxd u last s ev rec flag Mu Fr Gap Iu Branch)as Il.
apply(YsT s last t ev rec);[|exact Il].
unfold Yx;rewrite(f_equal(@memory 64 F)End:memory t=memory last),(f_equal(@globals 64 F)End:globals t=globals last);reflexivity.
Qed.
Definition rjbL {F}(o:state 64 F)ev rec(x:state 64 F):=YdX o x ev rec/\Yad x ev/\YZ x.
Lemma rjbL_data {F}(o x y:state 64 F)ev rec:Yx y=Yx x ->rjbL o ev rec x ->rjbL o ev rec y.
Proof.
intros E(Ix&Bf&Ba);split;[exact(YsT o x y ev rec E Ix)|split].
- exact(Yem x y ev E Bf).
- unfold YZ,YaH in*;rewrite(f_equal snd E:globals y=globals x);exact Ba.
Qed.
Lemma Yfxf {F}(s t o:state 64 F)ev rec:YH ev ->w2n rec+104<=w2n ev ->globals t=globals s -> (forall a,(w2n a<w2n ev \/w2n ev+280<=w2n a \/exists j,List.In j[8;16;24;32;40;88;136;232] /\a=(ev+n2w j)%w) ->memory t a=memory s a) ->YdX o s ev rec ->YdX o t ev rec.
Proof.
intros Fe Gap Gl Kp(Sx&Os).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
pose proof(YcS s ev rec Sx)as Rlo.
assert(Ro:forall off,off<64 ->w2n(rec+n2w off)%w=w2n rec+off)by(intros off O;apply Yq;change(dimword 64)with 18446744073709551616;lia).
split.
- apply(YfXB s t ev rec Fe Gap);[intros k _;rewrite Gl;reflexivity|intros i I;apply Kp;right;right;exists i;split;[cbn in*;intuition|reflexivity]|intros off O;apply Kp;left;rewrite Ro by lia;lia|exact Sx].
- intros a A;rewrite Kp;[exact(Os a A)|].
destruct A as([(off&L& ->)|Hi] &_);[left;rewrite Ro by lia;lia|right;left;exact Hi].
Qed.
Lemma rjbL_write {F}(s t o:state 64 F)ev rec:YH ev ->w2n rec+104<=w2n ev ->globals t=globals s -> (forall a,(w2n a<w2n ev \/w2n ev+280<=w2n a \/exists j,List.In j[8;16;24;32;40;88;136;232] /\a=(ev+n2w j)%w) ->memory t a=memory s a) ->rjbL o ev rec s ->rjbL o ev rec t.
Proof.
intros Fe Gap Gl Kp(Ix&Bf&Ba).
split;[exact(Yfxf s t o ev rec Fe Gap Gl Kp Ix)|split].
- apply(YjP s t ev);[rewrite Gl;reflexivity| |exact Bf].
intros i I;unfold Yl;apply Kp;right;right;exists i;split;[destruct I as[->|[->| ->]];cbn;tauto|reflexivity].
- unfold YZ,YaH in*;rewrite Gl;exact Ba.
Qed.
Lemma Yfxg {F}(x z o:state 64 F)ev rec a e r:YwN[72;184]a e=true ->YH ev ->w2n rec+104<=w2n ev ->rjbL o ev rec x ->evaluate(panLang.Store a e,x)=(r,z) ->YaX r ->rjbL o ev rec z.
Proof.
intros Sq Fe Gap Ix Run Flow.
pose proof Ix as((Sx&_) &_);pose proof(proj1(proj1 Sx))as Ev.
pose proof Fe as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x a)as[[[dst]| |]|]eqn:A,(eval x e)as[v|]eqn:V;try(injection E as<- <-;cbn in Flow;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as<- <-;cbn in Flow;contradiction).
injection E as<- _.
destruct(YB8 _ _ _ x ev dst v Sq Ev A V)as(i&wv&In& -> & ->).
apply(rjbL_write x z o ev rec Fe Gap(proj2(Ybr _ _ _ _ Run)));[|exact Ix].
intros addr Aw;apply(proj2(proj2(YbT _ _ _ _ _ _ A V Run)));intro E0;subst addr.
destruct Aw as[Aw|[Aw|(j&J&E1)]]; [rewrite Off in Aw by(cbn in In;intuition lia);lia|rewrite Off in Aw by(cbn in In;intuition lia);cbn in In;intuition lia|apply(f_equal(@w2n 64))in E1;rewrite !Off in E1 by(cbn in In,J;intuition lia);cbn in In,J;intuition lia].
Qed.
Lemma YHO {F}(start x z o:state 64 F)site ev rec args p ls rt r:panSem.code start=Yi ->reached QG.entry_call start site x ->YJ site(strlit "extend_memory")args ->mapped x ->YH ev ->w2n rec+104<=w2n ev ->rjbL o ev rec x ->QJ.entry_call x(strlit "extend_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->rjbL o ev rec z.
Proof.
intros Cs Root Here Mx Fe Gap((Sx&Ox) &Bf&Ba)Enter Body Fl.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydm,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Ydm u).
{ eapply reached_child;[exact Root|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Ylq _(YkU 4)Ydm ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body). }
destruct(Ys4 start u Cs Hit)as(amount&Arg&Small).
destruct(YqL u z ev rec amount rv Mu Fe Gap Ba Bf Sx Arg Small Body)as(Sz&Bz&Az&_&Hz&_).
split;[split;[exact Sz|]|exact(conj Bz Az)].
intros a A;rewrite(Hz a);[exact(Ox a A)|..].
+destruct A as([(off&L& ->)|Hi] &_);[rewrite Yq by(change(dimword 64)with 18446744073709551616;pose proof Fe as(_&Rf&_);change scratchEnd with 2965299200 in Rf;lia);lia|pose proof(YcS x ev rec Sx);lia].
+intro E;destruct A as([(off&L& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;pose proof Fe as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf;change(scratchStart<=w2n ev)in Pf;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
+intro E;destruct A as([(off&L& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;pose proof Fe as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf;change(scratchStart<=w2n ev)in Pf;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
  Theorem Yfxh {F}(start e y o:state 64 F)f0 ev rec r: (f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->panSem.code start=Yi ->reached QG.entry_call start(Yh f0)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev -> (forall site f args,Ydz Yh4 f=true ->f<>strlit "extend_memory" ->YJ site f args ->YcR(Ydu(Yh f0))e(rjbL o ev rec)site f args) ->rjbL o ev rec e ->evaluate(Ydu(Yh f0),e)=(r,y) ->YaX r ->rjbL o ev rec y.
Proof.
intros Kind Cs Root M Fe Gap Writers Ie Run Flow.
set(Q:=rjbL o ev rec).
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)by(intros x z E _ _;exact(rjbL_data o x z ev rec E)).
assert(Check:Yjk Yns(effect_function YsO 5)(Ydu(Yh f0))=true)by(destruct Kind as[-> | ->];[exact(proj1 launch_prefix_checked)|exact(proj2 launch_prefix_checked)]).
refine(YCA _ e Q T _(Yqm _ _ Q T YsO _ M 5)M Yns _ _ Check e r y(reached_root _ _)Ie Run Flow).
- intros site f args B Here x p ls rt r0 z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as((Sx&Ox) &Bf&Ba).
pose proof(proj1(proj1 Sx))as Ev.
unfold YsO in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[Rd|Chg]|Cost]|Pop]|Mask]|Wr].
+assert(Ar:arithmetic_reader 5 f=true).
{ unfold YJw in Rd;apply Ync in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ e Q f Ar T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+apply bool_decide_spec in Chg;subst f.
pose proof(Yli _ e o ev rec site(strlit "charge_gas")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(YwD _ e ev rec M Fe site(strlit "charge_gas")args(or_intror(or_introl eq_refl))Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
exact(conj Bz0(conj Bz Az)).
+apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs&_&Found&_).
destruct r0 as[[| | | |rv|tag ex|evt]|];try contradiction.
*assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some( [(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])], (Yh guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(YTU(set_locals ls(dec_clock x))z ev(load_table(memory x)ev 32)rv(proj1 Mx)Ev(Ybx _ _ _)Body)as(Mf&Gf).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B0&_).
apply(T x z);[unfold Yx;rewrite Mf,Gf;reflexivity|exact D|exact B0|exact Ix].
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjH(p,set_locals ls(dec_clock x))(proj1 Mx)(YsZ x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
+apply bool_decide_spec in Pop;subst f.
pose proof(Yli _ e o ev rec site(strlit "stack_pop")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(YwD _ e ev rec M Fe site(strlit "stack_pop")args(or_introl eq_refl)Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
exact(conj Bz0(conj Bz Az)).
+apply bool_decide_spec in Mask;subst f.
pose proof Enter as(vs&_&Found&_).
assert(Lg:=Found);rewrite(proj1 Mx)in Lg.
destruct r0 as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Yn9 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
pose proof Fe as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(Yxy(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev ltac:(lia)Body)as(Gl&Mem).
apply(rjbL_write x z o ev rec Fe Gap Gl);[|exact Ix].
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
intros a[A|[A|(j&J& ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia].
+destruct(classic(f=strlit "extend_memory"))as[->|Ne];[|exact(Writers site f args Wr Ne Here x p ls rt r0 z At Ix Enter Body Fl)].
destruct(Yg4 YgI _ _ _ _ _ _ _ _ Root At Here)as(site' &Root' &Here').
exact(YHO start x z o site' ev rec args p ls rt r0 Cs Root' Here' Mx Fe Gap Ix Enter Body Fl).
- intros q Sp x r0 z At Ix Body Fl;destruct q;try discriminate Sp.
exact(Yfxg x z o ev rec _ _ r0 Sp Fe Gap Ix Body Fl).
Qed.
Lemma YOV {F}(s t o:state 64 F)ev rec stmt fuel r:Yeo(effect_function YcN fuel)stmt=true ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YdX o s ev rec ->evaluate(stmt,s)=(r,t) ->YaX r ->YdX o t ev rec.
Proof.
intros Check M Fr Gap Qs Run Flow.
set(Q:=fun x=>YdX o x ev rec).
assert(Transfer:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)by(intros x y E _ _ B;exact(YsT o x y ev rec E B)).
assert(Calls:forall site f args,YcN f=true ->YJ site f args ->YcR stmt s Q site f args)by(intros site f args Se Here;exact(Yli stmt s o ev rec site f args M Fr Gap Se Here)).
exact(YvW stmt s Q Transfer _(Yqm stmt s Q Transfer YcN Calls M fuel)M stmt Check s r t(reached_root _ _)Qs Run Flow).
Qed.
  Theorem Yfxi {F}(start e t:state 64 F)f0 ev rec ret: (f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->panSem.code start=Yi ->reached QG.entry_call start(Yh f0)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev -> (forall site f args,Ydz Yh4 f=true ->f<>strlit "extend_memory" ->YJ site f args ->YcR(Ydu(Yh f0))e(rjbL e ev rec)site f args) ->YaE e ev rec ->Yad e ev ->YZ e ->evaluate(Yh f0,e)=(Some(panSem.Return ret),t) ->exists en mid flag,reached(Yh f0)e(Yh guestFn_generic_call)en/\ evaluate(Yh guestFn_generic_call,en)=(Some(panSem.Return flag),mid) /\Ymc en/\ rjbL e ev rec en/\(flag=ValWord(n2w 1) ->Yj t=Yj mid) /\ (flag<>ValWord(n2w 1) ->YdX e t ev rec/\Yad t ev).
Proof.
intros Kind Cs Root M Fe Gap Writers Sx Bf Ba Run.
assert(K:exists op,(op=244 \/op=250) /\fst(Yls(Yh f0))=fst(Yls(YpE op)))by(destruct Kind as[->| ->];[exists 250|exists 244];auto).
destruct K as(op&Op&Args).
assert(Cut:prefix_target YgI[] (Yh f0)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Yls(Yh f0)))QGj.after_started))by(destruct Kind as[->| ->];reflexivity).
destruct(YfRT op _ e t ret Op Args Cut M Run)as(pre&en&mid&flag&post&fin&Pre&Data&Inner&Call&Qg&One&Fp&Mp&Tail&End).
assert(Ie:rjbL e ev rec e)by(split;[exact(conj Sx(fun a _=>eq_refl))|exact(conj Bf Ba)]).
pose proof(Yfxh start e pre e f0 ev rec None Kind Cs Root M Fe Gap Writers Ie Pre Logic.I)as Ipre.
assert(Ien:rjbL e ev rec en)by exact(rjbL_data e pre en ev rec(eq_sym Data)Ipre).
exists en,mid,flag;split;[exact Inner|split;[exact Call|split;[exact Qg|split;[exact Ien|split;[exact One|]]]]].
intro Rej.
pose proof(path_mapped _ _ _ _ M Inner)as Men.
pose proof Ien as((Sen&Oen) &Ben&_).
destruct(Yfxe en mid ev rec flag Men Fe Gap Sen Call Rej)as(_&Bm).
assert(Im:YdX e mid ev rec)by(split;[exact(proj1 Bm)|intros a A;rewrite(proj2 Bm a A);exact(Oen a A)]).
assert(Ipost:YdX e post ev rec).
{ apply(YsT e mid post ev rec);[|exact Im].
unfold Yx;rewrite(f_equal(@memory 64 F)Fp:memory post=memory mid),(f_equal(@globals 64 F)Fp:globals post=globals mid);reflexivity. }
pose proof(YOV post fin e ev rec QGj.after_started 1 _ started_tail_checked Mp Fe Gap Ipost Tail Logic.I)as Ifin.
destruct(YfRR en mid ev rec flag Men Fe(conj(proj1 Sen)Ben)Call Rej)as(_&Bmid).
assert(Bpost:YjK post ev rec).
{ apply(Yt5 mid post ev rec);[|exact Bmid].
unfold Yx;rewrite(f_equal(@memory 64 F)Fp:memory post=memory mid),(f_equal(@globals 64 F)Fp:globals post=globals mid);reflexivity. }
pose proof(Ytd QGj.after_started post fin ev rec 1 _ started_tail_checked Mp Fe Bpost Tail Logic.I)as Bfin.
assert(Et:Yx t=Yx fin)by(unfold Yx;rewrite(f_equal(@memory 64 F)End:memory t=memory fin),(f_equal(@globals 64 F)End:globals t=globals fin);reflexivity).
split;[exact(YsT e fin t ev rec Et Ifin)|exact(proj2(Yt5 fin t ev rec Et Bfin))].
Qed.
Import QbEK Qkh.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qf2.
Local Example refund_quiet_l:evm_free YeU YqQ=true.
Proof. vm_compute;reflexivity. Qed.
  Lemma Yfxj {F}(s t o:state 64 F)ev rec rv:mapped s ->YH ev ->w2n rec+104<=w2n ev ->YdX o s ev rec ->evaluate(YTn,s)=(Some(Exception evm_tag rv),t) ->YdX o t ev rec.
Proof.
intros M Fr Gap Is Run;rewrite reject_refund_shape in Run.
destruct(YH2(Ywf 64 "gas")_ s t rv(proj1 M)eq_refl Run)as(u&A&Rest).
destruct(YH2(Ywf 72 "reservoir")_ u t rv(proj1(YI _ _ _ _ A M))eq_refl Rest)as(v&B&End).
destruct(YH2 YqQ _ v t rv(proj1(YI _ _ _ _ B(YI _ _ _ _ A M)))refund_quiet_l End)as(w&Cond&Push).
pose proof(Yfxa s u o ev rec(YfP(strlit "ev")64)(Op Add[Ybc(strlit "ev")64;Var Local(strlit "gas")])eq_refl Fr Gap Is A)as Iu.
pose proof(Yfxa u v o ev rec(YfP(strlit "ev")72)(Op Add[Ybc(strlit "ev")72;Var Local(strlit "reservoir")])eq_refl Fr Gap Iu B)as Iv.
pose proof(YI _ _ _ _ B(YI _ _ _ _ A M))as Mv.
pose proof(Yfxb v w o ev rec Mv Fr Gap Iv Cond)as Iw.
exact(Yfxc w t o ev rec _(YI _ _ _ _ Cond Mv)Fr Gap Iw Push eq_refl).
Qed.
Lemma Yfxk {F}(x y o:state 64 F)ev rec fp sp m:YH ev ->w2n rec+104<=w2n ev ->YZ x ->FLOOKUP(globals x)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals x)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n fp<=w2n m ->w2n m<=w2n sp ->w2n sp<=w2n rec ->globals y=globals x|+ (strlit "scratch_ptr",ValWord m) -> (forall a,w2n a<w2n fp \/w2n sp<=w2n a ->memory y a=memory x a) ->YdX o x ev rec ->YdX o y ev rec.
Proof.
intros Fr Gap Ga Fp Sp Lo Hi SpR G Keep(Sx&Ox).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
destruct Ga as(hp&fp' &sp' & (Hpg&Fpg&Spg) & (HpLo&HpHi&FpLo&FS&SpHi&_)).
rewrite Fp in Fpg;injection Fpg as<-;rewrite Sp in Spg;injection Spg as<-.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
pose proof(YcS x ev rec Sx)as Rlo.
assert(Ro:forall i,i<64 ->w2n(rec+n2w i)%w=w2n rec+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hk:forall a,w2n sp<=w2n a ->memory y a=memory x a)by(intros a A;apply Keep;right;exact A).
assert(Kev:forall i,i<=232 ->memory y(ev+n2w i)%w=memory x(ev+n2w i)%w)by(intros i I;apply Hk;rewrite Off by lia;lia).
assert(Krec:forall i,i<64 ->memory y(rec+n2w i)%w=memory x(rec+n2w i)%w)by(intros i I;apply Hk;rewrite Ro by lia;lia).
assert(Gk:forall k,k<>strlit "scratch_ptr" ->FLOOKUP(globals y)k=FLOOKUP(globals x)k).
{ intros k Nk;rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[Eq|_];[contradiction Nk;exact(eq_sym Eq)|reflexivity]. }
assert(Sm:FLOOKUP(globals y)(strlit "scratch_ptr")=Some(ValWord m)).
{ rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|contradiction Ne;reflexivity]. }
pose proof Sx as((E&Cur&Em&Plc) &Bk&Rc).
assert(Ev':YF y ev)by(unfold YF in*;rewrite Gk by discriminate;exact E).
assert(Cur':FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Gk by discriminate;exact Cur).
split.
{ split;[split;[exact Ev'|split;[exact Cur'|split;[unfold empty_word in*;rewrite Gk by discriminate;exact Em|]]]|split].
- destruct Plc as(b&h&c&fp2&top&Bb&H&C&Size&Limit&Floor&Fit&Top&Fpp&Lo2&Order&End).
rewrite Fp in Fpp;injection Fpp as<-.
exists b,h,c,fp,m;unfold Yl in*;rewrite !Kev by lia;rewrite(Gk(strlit "frame_mem_ptr"))by discriminate;rewrite Sm.
repeat split;try assumption;try reflexivity;lia.
- destruct Bk as(base&cap&top' &B8&C232&T&TR&Side).
exists base,cap,m;unfold Yl in*;rewrite !Kev by lia;repeat split;try assumption;lia.
- destruct Rc as(e' &r' &A&C&Fe&Lr&Gr&V).
unfold YF in A,E;rewrite E in A;injection A as<-;rewrite Cur in C;injection C as<-.
exists ev,rec;split;[exact Ev'|split;[exact Cur'|split;[exact Fe|split;[exact Lr|split;[exact Gr|]]]]].
destruct V as[V|V];[left;unfold Yl in*;rewrite Krec by lia;exact V|right;unfold load_table in*;rewrite !Krec by lia;exact V]. }
intros a A;rewrite Hk;[exact(Ox a A)|].
destruct A as([(off&L& ->)|Hh] &_);[rewrite Ro by lia;lia|lia].
Qed.
Import QT QN Qam QU QQ QZ Qap Qa2 Qpy QaO QaK Qa7 QaZ QsU QC7 Qlk Qtj QaM QcA Qaj QmC Qbr Qa5 Qax Qlt Qak Qt9 Qac Qar Qbv Qco Qaa QbQ Qos QG QJ QHb Qqz.
Import MessageFields QaG.
Import QSe Ql4 QBF Qf2 QbEM Qji Qs6 QdU.
Local Opaque Yi guestAst evaluate dispatcher.
Lemma Yfxl {F}(s t o:state 64 F)ev rec err:mapped s ->YH ev ->w2n rec+104<=w2n ev ->YZ s ->child_arena s rec ->YdX o s ev rec ->evaluate(snd YxW,s)=(Some(Exception evm_tag err),t) ->YdX o t ev rec.
Proof.
intros M Fr Gap Ga Ar Is Run.
assert(Tr:forall x y,Yx y=Yx x ->YdX o x ev rec ->YdX o y ev rec)by(intros x y E;exact(YsT o x y ev rec E)).
destruct(YDG _ _ _ QHb.child_binding_cut _ _ _ _ _ _(reached_root _ s)Run)as[Early|(v&last&Path&Here&Bind)].
{ exact(Tr s t(YgH _(@Yd3s F)_ child_prefix_is_read_only s t _(proj1 M)Early)Is). }
destruct(Ykq _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfS _ _ _ _ _ Path)as(w&Prefix&Data).
pose proof(YgH _(@Yd3s F)_ child_prefix_is_read_only s w None(proj1 M)Prefix)as Keep0.
pose proof(path_mapped _ _ _ _ M Here)as Mv.
assert(MGv:Yx v=Yx s)by exact(eq_trans(eq_sym Data)Keep0).
assert(Iv:YdX o v ev rec)by exact(Tr s v MGv Is).
assert(Cv:code v=Yi)by(rewrite(YlT _ _ _ _ Here);exact(proj1 M)).
unfold child_msg_site,Ybn in Bind,Here;rewrite YapS in Bind,Here.
assert(Avoid:@YbOI F(strlit "child_message")).
{ intros vs p ls rt Look x y ex Code Bad;destruct(YI3 x vs p ls rt Look)as(-> &_).
exact(YjH(Yh guestFn_child_message,x)Code ltac:(vm_compute;reflexivity)_ _ Bad ex eq_refl). }
destruct(Yd6k true _ _ _ _(strlit "cm")One(strlit "child_message")YapR launch_tail err Cv Avoid Here Bind)as(vs&b&ls&rt&val&mid&fin&Args&Look&R&Body&Launch&Tail&End).
rewrite Cv in Look;destruct(YI3(dec_clock v)vs b ls rt Look)as(-> &gas&bank&Typed).
destruct Ar as(fp&sp&Fp&Sp&Ofs).
assert(Gv:globals v=globals s)by exact(f_equal snd MGv).
assert(Fpv:FLOOKUP(globals v)(strlit "frame_mem_ptr")=Some(ValWord fp))by(rewrite Gv;exact Fp).
assert(Spv:FLOOKUP(globals v)(strlit "scratch_ptr")=Some(ValWord sp))by(rewrite Gv;exact Sp).
destruct(YPx(set_locals ls(dec_clock v))mid fp sp val Cv Spv Fpv ltac:(lia)Body)as(m& -> &Lo&Hi&Gm).
destruct(YTT(set_locals ls(dec_clock v))mid fp sp gas bank(ValWord m)Cv Spv Fpv ltac:(lia)Typed Body)as(region&Rlo&Rhi&Outside).
lazymatch type of Tail with evaluate(_,?u)=_=>set(site:=u)in*end.
assert(Cm:Ya site(strlit "cm")m)by(unfold site,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Cs:code site=Yi)by(rewrite(YlT _ _ _ _ Launch);exact(proj1 M)).
pose proof(YfRY site fin m err Cs Cm Tail)as Same.
assert(Isite:YdX o site ev rec).
{ apply(Yfxk v site o ev rec fp sp m Fr Gap); [unfold YZ,YaH in*;rewrite Gv;exact Ga|exact Fpv|exact Spv|exact Lo|lia|lia|exact Gm| |exact Iv].
intros a A;apply Outside;unfold Yym;lia. }
pose proof(Tr site fin Same Isite)as Ifin.
pose proof(eq_trans Exit End)as SF.
apply(Tr fin t);[|exact Ifin].
unfold Yx;rewrite(f_equal(@memory 64 F)SF:memory t=memory fin),(f_equal(@globals 64 F)SF:globals t=globals fin);reflexivity.
Qed.
  Lemma Yfxm {F}(s t:state 64 F)ev rec err:mapped s ->YH ev ->w2n rec+104<=w2n ev ->YZ s ->child_arena s rec ->YaE s ev rec ->evaluate(Ybn,s)=(Some(Exception evm_tag err),t) ->YdX s t ev rec.
Proof.
intros M Fr Gap Ga Ar Sx Run.
pose proof Sx as((Ev&Cur& (empty&Empty) &_) &_).
destruct(YfRV s t ev empty err(proj1 M)Ev Empty Run)as(u&last&branch&Cases&At&Branch&End&Gl&Mem).
pose proof(path_mapped _ _ _ _ M At)as Mu.
assert(Iu:YdX s u ev rec).
{ apply(YfxZ s u s ev rec Fr Gap Gl);[|exact(conj Sx(fun a _=>eq_refl))].
intros addr Away;apply Mem;intros i In;apply Away;cbn[Ykg List.In]in*;tauto. }
assert(Il:YdX s last ev rec).
{ destruct Cases as[-> | ->].
- exact(Yfxj u last s ev rec err Mu Fr Gap Iu Branch).
- apply(Yfxl u last s ev rec err Mu Fr Gap);[| |exact Iu|exact Branch].
+unfold YZ,YaH in*;rewrite Gl;exact Ga.
+unfold child_arena in*;rewrite Gl;exact Ar. }
apply(YsT s last t ev rec);[|exact Il].
unfold Yx;rewrite(f_equal(@memory 64 F)End:memory t=memory last),(f_equal(@globals 64 F)End:globals t=globals last);reflexivity.
Qed.
Import QbIF QbEJ.
Local Opaque Yi guestAst evaluate dispatcher.
  Theorem Yfxn {F}(start e t:state 64 F)f0 ev rec exn: (f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->panSem.code start=Yi ->reached QG.entry_call start(Yh f0)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev -> (forall site f args,Ydz Yh4 f=true ->f<>strlit "extend_memory" ->YJ site f args ->YcR(Ydu(Yh f0))e(rjbL e ev rec)site f args) ->YaE e ev rec ->Yad e ev ->YZ e ->evaluate(Yh f0,e)=(Some(Exception(strlit "EvmErr")exn),t) ->YdX e t ev rec/\YjK t ev rec.
Proof.
intros Kind Cs Root M Fe Gap Writers Sx Bf Ba Run.
assert(K:exists op,(op=244 \/op=250) /\fst(Yls(Yh f0))=fst(Yls(YpE op)))by(destruct Kind as[->| ->];[exists 250|exists 244];auto).
destruct K as(op&Op&Args).
assert(Cut:prefix_target YgI[] (Yh f0)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Yls(Yh f0)))QGj.after_started))by(destruct Kind as[->| ->];reflexivity).
assert(Ie:rjbL e ev rec e)by(split;[exact(conj Sx(fun a _=>eq_refl))|exact(conj Bf Ba)]).
destruct(YfRU op _ e t exn Op Args Cut M Run)as[Early|(pre&en&mid&Prefix&Data&Inner&_&Throw&End)].
- destruct(Yfxh start e t e f0 ev rec _ Kind Cs Root M Fe Gap Writers Ie Early eq_refl)as(Bw&Bt&_).
exact(conj Bw(conj(proj1(proj1 Bw))Bt)).
- pose proof(Yfxh start e pre e f0 ev rec None Kind Cs Root M Fe Gap Writers Ie Prefix Logic.I)as Ipre.
pose proof(rjbL_data e pre en ev rec(eq_sym Data)Ipre)as Ien.
destruct Ien as((Sen&Oen) &Ben&Aen).
assert(Ca:child_arena en rec).
{ destruct Aen as(hp&fp&sp& (_&Fp&Sp) & (_&_&_&Le&_)).
destruct(proj1(proj2 Sen))as(base&cap&top&_&_&Top&TR&_).
rewrite Sp in Top;injection Top as<-.
exists fp,sp;split;[exact Fp|split;[exact Sp|lia]]. }
pose proof(path_mapped _ _ _ _ M Inner)as Men.
pose proof(Yfxm en mid ev rec exn Men Fe Gap Aen Ca Sen Throw)as(Sm&Om).
pose proof(YfeY en mid ev rec exn Men Fe(conj(proj1 Sen)Ben)Throw)as Bm.
assert(Et:Yx t=Yx mid)by exact(f_equal(@Yx F)End).
split.
+apply(YsT e mid t ev rec Et);split;[exact Sm|intros a A;rewrite(Om a A);exact(Oen a A)].
+exact(Yt5 mid t ev rec Et Bm).
Qed.
End Qql.
Module Qj7.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaC QT QN QU Qap Qab QdH QZ.
Import asm.
Import QmZ QQ QaP Qf0 QpE QJ.
Import alignment.
Import Qbe QU QaA Qap QZ Qa7 Qaa QaC QN QT QnC QQ.
Import Parameters SourceSemantics.
Import QaZ.
Import QQ Qab Q4b Qac QP5.
Import SourceAllocation.
Import QE1 Qbu Qa2 Qb1.
Import QT QN QU Qcf Qbc QaQ Qap Qaa QZ QeG QaH FrameIterationWork QJ Qab.
Import Parameters.
Import Qby QZ Qgu Qak Qaq QEx Qa2.
Import Qfa QmC Qbu QV0 Qkh.
Import ProtectedGlobal QAB.
Import Qg2 QdU Qar QBh.
Import Qcf QCw Qmv Qe0 Qbf QbK QQ QBV QaA Qjy SiteTracker Qbo Qaj QO8 QmM Qgp Qvj Qqb.
Import Qaa QbD Qfx Qac Ql5 QwK Qb1.
Import SourceSemantics.
Import Qgp Qab QbEI Q7k Qbv QbEH Qco Qgu Qs6 QO8 QmM QaB.
Import QAB QdU Qar QbD QBV QjM QrZ Qg0 Qli Qbf Qf2 Qmx Qcf Qfx QbK Qbe SiteTracker.
Import QGj QaM.
Import Qpy Qbl Qak.
Import QO8 QbIF QzG QBV QaM Qcf Qf2 Qe0 Q0m.
Import QmZ QkO Q7k Qat Qa9.
Import QEx QPT Qj5 Qbp QG QaP Qa3.
Import Qbo.
Import Qap QZ Qab.
Import QaQ Qa7 Qkz ProtectedGlobal QU Qco.
Import Qaa QaA.
Import QCu MessageFields.
Import QbF Qwz QiK Qil QjF QN QT QJ Qac Qaq QGo QmC.
Import QE1 Q4b Qkh QR7 QwK Qbv Qvj Qbe QQ Qb1.
Import Qgp FrameIterationWork QmM.
Import QBh Qbu QbFP QmD QQi QjM QbK QbD Qar.
Import Qa2 QbFQ QtB QaB QSe Qmx Qaj Qbf QcA Qji QRF QCw QbEI Qql QCM QbEH QpT QdU Qs6 QaC QaZ.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
  Theorem Yfxo {F}(start e y o:state 64 F)ev rec r:panSem.code start=Yi ->reached QG.entry_call start(Yh guestFn_op_callcode)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev -> (forall site f args,(Ydz Yh4 f||bool_decide(f=strlit "get_account"))=true ->f<>strlit "extend_memory" ->YJ site f args ->YcR(before_mark Yb8(Yh guestFn_op_callcode))e(rjbL o ev rec)site f args) ->rjbL o ev rec e ->evaluate(before_mark Yb8(Yh guestFn_op_callcode),e)=(r,y) ->YaX r ->rjbL o ev rec y.
Proof.
intros Cs Root M Fe Gap Writers Ie Run Flow.
set(Q:=rjbL o ev rec).
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)by(intros x z E _ _;exact(rjbL_data o x z ev rec E)).
assert(Check:Yjk Yns(effect_function cc_bnd 5)(before_mark Yb8(Yh guestFn_op_callcode))=true)by exact cc_prefix_checked.
refine(YCA _ e Q T _(Yqm _ _ Q T cc_bnd _ M 5)M Yns _ _ Check e r y(reached_root _ _)Ie Run Flow).
- intros site f args B Here x p ls rt r0 z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as((Sx&Ox) &Bf&Ba).
pose proof(proj1(proj1 Sx))as Ev.
unfold cc_bnd,YsO in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[[[[Rd|Chg]|Cost]|Pop]|Mask]|Wr]|Zr]|Lt]|Ga].
+assert(Ar:arithmetic_reader 5 f=true).
{ unfold YJw in Rd;apply Ync in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ e Q f Ar T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+apply bool_decide_spec in Chg;subst f.
pose proof(Yli _ e o ev rec site(strlit "charge_gas")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(YwD _ e ev rec M Fe site(strlit "charge_gas")args(or_intror(or_introl eq_refl))Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
exact(conj Bz0(conj Bz Az)).
+apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs&_&Found&_).
destruct r0 as[[| | | |rv|tag ex|evt]|];try contradiction.
*assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some( [(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])], (Yh guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(YTU(set_locals ls(dec_clock x))z ev(load_table(memory x)ev 32)rv(proj1 Mx)Ev(Ybx _ _ _)Body)as(Mf&Gf).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B0&_).
apply(T x z);[unfold Yx;rewrite Mf,Gf;reflexivity|exact D|exact B0|exact Ix].
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjH(p,set_locals ls(dec_clock x))(proj1 Mx)(YsZ x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
+apply bool_decide_spec in Pop;subst f.
pose proof(Yli _ e o ev rec site(strlit "stack_pop")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(YwD _ e ev rec M Fe site(strlit "stack_pop")args(or_introl eq_refl)Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
exact(conj Bz0(conj Bz Az)).
+apply bool_decide_spec in Mask;subst f.
pose proof Enter as(vs&_&Found&_).
assert(Lg:=Found);rewrite(proj1 Mx)in Lg.
destruct r0 as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Yn9 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
pose proof Fe as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(Yxy(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev ltac:(lia)Body)as(Gl&Mem).
apply(rjbL_write x z o ev rec Fe Gap Gl);[|exact Ix].
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
intros a[A|[A|(j&J& ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia].
+destruct(classic(f=strlit "extend_memory"))as[->|Ne];[|exact(Writers site f args ltac:(rewrite Wr;reflexivity)Ne Here x p ls rt r0 z At Ix Enter Body Fl)].
destruct(Yg4 Yb8 _ _ _ _ _ _ _ _ Root At Here)as(site' &Root' &Here').
exact(YHO start x z o site' ev rec args p ls rt r0 Cs Root' Here' Mx Fe Gap Ix Enter Body Fl).
+apply bool_decide_spec in Zr;subst f.
assert(Az:arithmetic_reader 5(strlit "u256_is_zero")=true)by(vm_compute;reflexivity).
exact(reader_invocation _ e Q(strlit "u256_is_zero")Az T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+apply bool_decide_spec in Lt;subst f.
assert(Al:arithmetic_reader 5(strlit "u256_lt")=true)by(vm_compute;reflexivity).
exact(reader_invocation _ e Q(strlit "u256_lt")Al T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+apply bool_decide_spec in Ga;subst f.
assert(Wg:(Ydz Yh4(strlit "get_account") ||bool_decide(strlit "get_account"=strlit "get_account"))=true)by(rewrite Bool.orb_true_iff;right;apply bool_decide_spec;reflexivity).
exact(Writers site(strlit "get_account")args Wg ltac:(discriminate)Here x p ls rt r0 z At Ix Enter Body Fl).
- intros q Sp x r0 z At Ix Body Fl;destruct q;try discriminate Sp.
exact(Yfxg x z o ev rec _ _ r0 Sp Fe Gap Ix Body Fl).
Qed.
Definition qbb {F}(o:state 64 F)ev rec(x:state 64 F):=YdX o x ev rec/\Yad x ev.
  Lemma Yfxp {F}(x z o:state 64 F)ev rec:mapped x ->YH ev ->w2n rec+104<=w2n ev ->qbb o ev rec x ->evaluate(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)],x)=(None,z) ->qbb o ev rec z.
Proof.
intros Mx Fe Gap((Sx&Ox) &Bx)Run.
pose proof(proj1 Sx)as(Ev&Cur& (empty&Empty) &_).
assert(NR:QaA.normal_or_return(@None(result 64)))by(cbn;auto).
destruct(YbP _ _ x z None Run NR)as(vs&p&ls&sh&out&u&Args&Look&Body&_& ->).
cbn[extra.OPT_MMAP eval]in Args.
destruct(FLOOKUP(locals x)(strlit "empty"))as[ve|]eqn:Le;[|discriminate Args].
injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(Yh guestFn_set_retdata,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?entry)=_=>destruct(Y9C entry u ev empty out ltac:(unfold Ya;cbn[set_locals locals];vm_compute;reflexivity)Ev Empty Body)as(G&Keep)end.
split.
- apply(YfxZ x(set_locals(locals x)u)o ev rec Fe Gap G);[|exact(conj Sx Ox)].
intros a Away;apply Keep;intros i In;apply Away;cbn[Ykg List.In]in*;tauto.
- apply(YjP x(set_locals(locals x)u)ev);[change(FLOOKUP(globals u)(strlit "frame_mem_ptr")=FLOOKUP(globals x)(strlit "frame_mem_ptr"));rewrite G;reflexivity| |exact Bx].
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
intros i I;unfold Yl;change(memory u(ev+n2w i)%w=memory x(ev+n2w i)%w);apply Keep;intros j J E.
apply(f_equal(@w2n 64))in E;rewrite !Yq in E by(unfold Yn8 in I;cbn in J,I;change(dimword 64)with 18446744073709551616;intuition lia).
unfold Yn8 in I;cbn in J,I;intuition lia.
Qed.
  Lemma Yfxq {F}(s t o:state 64 F)ev rec:mapped s ->YH ev ->w2n rec+104<=w2n ev ->qbb o ev rec s ->evaluate(YAh,s)=(None,t) ->qbb o ev rec t.
Proof.
intros M Fe Gap(Bs&Bf)Run.
change YAh with(Seq(match YAh with Seq a _=>a|_=>panLang.Skip end)(match YAh with Seq _ b=>b|_=>panLang.Skip end))in Run.
destruct(Ya5 _ _ _ _ Run)as(m1&Push&Rest).
assert(Ck1:Yeo(effect_function YcN 1)(match YAh with Seq a _=>a|_=>panLang.Skip end)=true)by(vm_compute;reflexivity).
pose proof(YOV s m1 o ev rec _ 1 None Ck1 M Fe Gap Bs Push Logic.I)as Bm1.
pose proof(Ytd _ s m1 ev rec 1 None Ck1 M Fe(conj(proj1(proj1 Bs))Bf)Push Logic.I)as Wm1.
pose proof(YI _ _ _ _ Push M)as M1.
change(match YAh with Seq _ b=>b|_=>panLang.Skip end)with(Dec(strlit "empty")One(Var Global(strlit "evm_empty")) (Seq(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)]) (Seq(match YAh with Seq _(Dec _ _ _(Seq _(Seq a _)))=>a|_=>panLang.Skip end)(match YAh with Seq _(Dec _ _ _(Seq _(Seq _ b)))=>b|_=>panLang.Skip end))))in Rest.
destruct(Yd3 _ _ _ _ _ _ Rest)as(v&u&V&Eu& ->).
set(d:=set_var(strlit "empty")v m1)in*.
destruct(Ya5 _ _ _ _ Eu)as(m2&Rc&Stores).
assert(Qd:qbb o ev rec d)by exact(conj Bm1(proj2 Wm1)).
pose proof(Yfxp d m2 o ev rec M1 Fe Gap Qd Rc)as Q2.
pose proof(YI _ _ _ _ Rc M1)as M2.
destruct(Ya5 _ _ _ _ Stores)as(m3&St1&St2).
assert(W1:YwN Ykg(match YAh with Seq _(Dec _ _ _(Seq _(Seq a _)))=>match a with panLang.Store x _=>x|_=>panLang.Const(n2w 0)end|_=>panLang.Const(n2w 0)end) (match YAh with Seq _(Dec _ _ _(Seq _(Seq a _)))=>match a with panLang.Store _ y=>y|_=>panLang.Const(n2w 0)end|_=>panLang.Const(n2w 0)end)=true)by(vm_compute;reflexivity).
assert(W2:YwN Ykg(match YAh with Seq _(Dec _ _ _(Seq _(Seq _ b)))=>match b with panLang.Store x _=>x|_=>panLang.Const(n2w 0)end|_=>panLang.Const(n2w 0)end) (match YAh with Seq _(Dec _ _ _(Seq _(Seq _ b)))=>match b with panLang.Store _ y=>y|_=>panLang.Const(n2w 0)end|_=>panLang.Const(n2w 0)end)=true)by(vm_compute;reflexivity).
change(match YAh with Seq _(Dec _ _ _(Seq _(Seq a _)))=>a|_=>panLang.Skip end)with(panLang.Store(match YAh with Seq _(Dec _ _ _(Seq _(Seq a _)))=>match a with panLang.Store x _=>x|_=>panLang.Const(n2w 0)end|_=>panLang.Const(n2w 0)end) (match YAh with Seq _(Dec _ _ _(Seq _(Seq a _)))=>match a with panLang.Store _ y=>y|_=>panLang.Const(n2w 0)end|_=>panLang.Const(n2w 0)end))in St1.
change(match YAh with Seq _(Dec _ _ _(Seq _(Seq _ b)))=>b|_=>panLang.Skip end)with(panLang.Store(match YAh with Seq _(Dec _ _ _(Seq _(Seq _ b)))=>match b with panLang.Store x _=>x|_=>panLang.Const(n2w 0)end|_=>panLang.Const(n2w 0)end) (match YAh with Seq _(Dec _ _ _(Seq _(Seq _ b)))=>match b with panLang.Store _ y=>y|_=>panLang.Const(n2w 0)end|_=>panLang.Const(n2w 0)end))in St2.
destruct Q2 as(B2&P2).
pose proof(Yfxa m2 m3 o ev rec _ _ W1 Fe Gap B2 St1)as B3.
pose proof(YfRO m2 m3 ev rec _ _ W1 Fe(conj(proj1(proj1 B2))P2)St1)as P3.
pose proof(Yfxa m3 _ o ev rec _ _ W2 Fe Gap B3 St2)as B4.
pose proof(YfRO m3 _ ev rec _ _ W2 Fe P3 St2)as P4.
assert(E:Yx(YcX m1 u(strlit "empty"))=Yx u)by reflexivity.
split;[exact(YsT o u _ ev rec E B4)|exact(proj2(Yt5 u _ ev rec E P4))].
Qed.
  Lemma Yfxr {F}(s t o:state 64 F)ev rec ex:mapped s ->YH ev ->w2n rec+104<=w2n ev ->qbb o ev rec s ->evaluate(YAh,s)=(Some(Exception evm_tag ex),t) ->qbb o ev rec t.
Proof.
intros M Fe Gap(Bs&Bf)Run.
change YAh with(Seq(match YAh with Seq a _=>a|_=>panLang.Skip end)(match YAh with Seq _ b=>b|_=>panLang.Skip end))in Run.
assert(Ck1:Yeo(effect_function YcN 1)(match YAh with Seq a _=>a|_=>panLang.Skip end)=true)by(vm_compute;reflexivity).
destruct(seq_split _ _ _ _ _ Run)as[(m&Push&Rest)|(_&Push)].
- exfalso.
assert(Ck:evm_error_free(evm_safe_callee 16)(match YAh with Seq _ b=>b|_=>panLang.Skip end)=true)by(vm_compute;reflexivity).
exact(YBJ _(Yn9 16)_ Ck m t ex(proj1(YI _ _ _ _ Push M))Rest).
- split;[exact(YOV s t o ev rec _ 1 _ Ck1 M Fe Gap Bs Push eq_refl)|].
exact(proj2(Ytd _ s t ev rec 1 _ Ck1 M Fe(conj(proj1(proj1 Bs))Bf)Push eq_refl)).
Qed.
  Theorem Yfxs {F}(start e t:state 64 F)ev rec ret:panSem.code start=Yi ->reached QG.entry_call start(Yh guestFn_op_callcode)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev -> (forall site f args,(Ydz Yh4 f||bool_decide(f=strlit "get_account"))=true ->f<>strlit "extend_memory" ->YJ site f args ->YcR(before_mark Yb8(Yh guestFn_op_callcode))e(rjbL e ev rec)site f args) ->YaE e ev rec ->Yad e ev ->YZ e ->evaluate(Yh guestFn_op_callcode,e)=(Some(panSem.Return ret),t) -> (YdX e t ev rec/\Yad t ev) \/ (exists en mid,reached(Yh guestFn_op_callcode)e(Yh guestFn_generic_call)en/\ evaluate(Yh guestFn_generic_call,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) /\Yj t=Yj mid).
Proof.
intros Cs Root M Fe Gap Writers Sx Bf Ba Run.
destruct cc_cut as(Cut0&Sh&FT).
destruct(Yhh _ _ _ _ Cut0 _ _ _ _ _(reached_root _ e)Run)as(u&last&Path&Site&_&Bind).
destruct(Ykq _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfS _ _ _ _ _ Path)as(pre&Exec&Data).
assert(Ie:rjbL e ev rec e)by(split;[exact(conj Sx(fun a _=>eq_refl))|exact(conj Bf Ba)]).
pose proof(Yfxo start e pre e ev rec None Cs Root M Fe Gap Writers Ie Exec Logic.I)as Ipre.
pose proof(rjbL_data e pre u ev rec(eq_sym Data)Ipre)as Iu.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
rewrite Sh in Bind,Site.
destruct(YaG _ _ _ _ _ FT Bind)as(m&IfRun&TailRun).
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as SiteIf.
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ IfRun))as SiteT.
pose proof(path_mapped _ _ _ _ M SiteT)as Mm.
rewrite cc_tail_shape in TailRun.
assert(Tail:qbb e ev rec m ->YdX e t ev rec/\Yad t ev).
{ intros(Bm&Pm).
pose proof(YOV m last e ev rec QGj.after_started 1 _ started_tail_checked Mm Fe Gap Bm TailRun Logic.I)as Bl.
pose proof(Ytd QGj.after_started m last ev rec 1 _ started_tail_checked Mm Fe(conj(proj1(proj1 Bm))Pm)TailRun Logic.I)as Pl.
assert(Et:Yx t=Yx last)by exact(f_equal(@Yx F)Exit).
exact(conj(YsT e last t ev rec Et Bl)(proj2(Yt5 last t ev rec Et Pl))). }
rewrite evaluate_eqn in IfRun;cbn[evaluate_body]in IfRun.
destruct(eval u Yy0)as[[[w]| |]|]eqn:G;try discriminate IfRun.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in IfRun,SiteB.
- left;exact(Tail(Yfxq u m e ev rec Mu Fe Gap(conj(proj1 Iu)(proj1(proj2 Iu)))IfRun)).
- destruct(YfYF _ _ _ _(proj1 Mu)SiteB IfRun)as(en&flag&mid&Inner&MGen&Call&SFm&Sm).
pose proof(rjbL_data e u en ev rec MGen Iu)as Ien.
pose proof Ien as((Sen&Oen) &Ben&_).
pose proof(path_mapped _ _ _ _ M Inner)as Men.
destruct(classic(flag=ValWord(n2w 1)))as[F1|F1].
+right;subst flag.
assert(Hs:Ya m(strlit "started")(n2w 1))by(unfold Ya;exact Sm).
pose proof(QGj.started_skip m last ret Hs TailRun)as Lm.
exists en,mid;split;[exact Inner|split;[exact Call|rewrite Exit,Lm;exact SFm]].
+left.
destruct(Yfxe en mid ev rec flag Men Fe Gap Sen Call F1)as(_&Bm).
destruct(YfRR en mid ev rec flag Men Fe(conj(proj1 Sen)Ben)Call F1)as(_&Pm).
assert(Em:Yx m=Yx mid)by exact(f_equal(@Yx F)SFm).
apply Tail;split.
*apply(YsT e mid m ev rec Em);split;[exact(proj1 Bm)|intros a A;rewrite(proj2 Bm a A);exact(Oen a A)].
*exact(proj2(Yt5 mid m ev rec Em Pm)).
Qed.
  Theorem Yfxt {F}(start e t:state 64 F)ev rec exn:panSem.code start=Yi ->reached QG.entry_call start(Yh guestFn_op_callcode)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev -> (forall site f args,(Ydz Yh4 f||bool_decide(f=strlit "get_account"))=true ->f<>strlit "extend_memory" ->YJ site f args ->YcR(before_mark Yb8(Yh guestFn_op_callcode))e(rjbL e ev rec)site f args) ->YaE e ev rec ->Yad e ev ->YZ e ->evaluate(Yh guestFn_op_callcode,e)=(Some(Exception(strlit "EvmErr")exn),t) ->YdX e t ev rec/\YjK t ev rec.
Proof.
intros Cs Root M Fe Gap Writers Sx Bf Ba Run.
destruct cc_cut as(Cut0&Sh&FT).
assert(Ie:rjbL e ev rec e)by(split;[exact(conj Sx(fun a _=>eq_refl))|exact(conj Bf Ba)]).
assert(FromQ:forall x,Yj t=Yj x ->qbb e ev rec x ->YdX e t ev rec/\YjK t ev rec).
{ intros x SF(Bx&Px);assert(Et:Yx t=Yx x)by exact(f_equal(@Yx F)SF).
exact(conj(YsT e x t ev rec Et Bx)(Yt5 x t ev rec Et(conj(proj1(proj1 Bx))Px))). }
destruct(YDG _ _ _ Cut0 _ _ _ _ _ _(reached_root _ e)Run)as[Early|(u&last&Path&Site&Bind)].
{ destruct(Yfxo start e t e ev rec _ Cs Root M Fe Gap Writers Ie Early eq_refl)as(Bt&Pt&_).
exact(conj Bt(conj(proj1(proj1 Bt))Pt)). }
destruct(Ykq _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfS _ _ _ _ _ Path)as(pre&Exec&Data).
pose proof(Yfxo start e pre e ev rec None Cs Root M Fe Gap Writers Ie Exec Logic.I)as Ipre.
pose proof(rjbL_data e pre u ev rec(eq_sym Data)Ipre)as Iu.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
rewrite Sh in Bind,Site.
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as SiteIf.
assert(Ca:forall x,rjbL e ev rec x ->child_arena x rec).
{ intros x((Sx' &_) &_&Ar).
destruct Ar as(hp&fp&sp& (_&Fp&Sp) & (_&_&_&Le' &_)).
destruct(proj1(proj2 Sx'))as(base&cap&top&_&_&Top&TR&_).
rewrite Sp in Top;injection Top as<-.
exists fp,sp;split;[exact Fp|split;[exact Sp|lia]]. }
destruct(seq_split _ _ _ _ _ Bind)as[(m&IfRun&TailRun)|(_&IfThrow)].
- pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ IfRun))as SiteT.
pose proof(path_mapped _ _ _ _ M SiteT)as Mm.
rewrite cc_tail_shape in TailRun.
assert(Tail:qbb e ev rec m ->YdX e t ev rec/\YjK t ev rec).
{ intros(Bm&Pm);apply(FromQ last(f_equal(fun x=>x)Exit));split.
- exact(YOV m last e ev rec QGj.after_started 1 _ started_tail_checked Mm Fe Gap Bm TailRun eq_refl).
- exact(proj2(Ytd QGj.after_started m last ev rec 1 _ started_tail_checked Mm Fe(conj(proj1(proj1 Bm))Pm)TailRun eq_refl)). }
rewrite evaluate_eqn in IfRun;cbn[evaluate_body]in IfRun.
destruct(eval u Yy0)as[[[w]| |]|]eqn:G;try discriminate IfRun.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in IfRun,SiteB.
+exact(Tail(Yfxq u m e ev rec Mu Fe Gap(conj(proj1 Iu)(proj1(proj2 Iu)))IfRun)).
+destruct(YfYF _ _ _ _(proj1 Mu)SiteB IfRun)as(en&flag&mid&Inner&MGen&Call&SFm&Sm).
destruct(classic(flag=ValWord(n2w 1)))as[F1|F1].
*subst flag;assert(Hs:Ya m(strlit "started")(n2w 1))by(unfold Ya;exact Sm).
destruct(Y2x m last _ Hs TailRun)as(v&Bad);discriminate Bad.
*pose proof(rjbL_data e u en ev rec MGen Iu)as Ien.
pose proof Ien as((Sen&Oen) &Ben&_).
pose proof(path_mapped _ _ _ _ M Inner)as Men.
destruct(Yfxe en mid ev rec flag Men Fe Gap Sen Call F1)as(_&Bm).
destruct(YfRR en mid ev rec flag Men Fe(conj(proj1 Sen)Ben)Call F1)as(_&Pm).
assert(Em:Yx m=Yx mid)by exact(f_equal(@Yx F)SFm).
apply Tail;split.
{ apply(YsT e mid m ev rec Em);split;[exact(proj1 Bm)|intros a A;rewrite(proj2 Bm a A);exact(Oen a A)]. }
{ exact(proj2(Yt5 mid m ev rec Em Pm)). }
- rewrite evaluate_eqn in IfThrow;cbn[evaluate_body]in IfThrow.
destruct(eval u Yy0)as[[[w]| |]|]eqn:G;try discriminate IfThrow.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in IfThrow,SiteB.
+exact(FromQ last Exit(Yfxr u last e ev rec exn Mu Fe Gap(conj(proj1 Iu)(proj1(proj2 Iu)))IfThrow)).
+destruct(YfYH _ _ _ _ exn(proj1 Mu)SiteB IfThrow)as(en&mid&Inner&MGen&GT&SF).
pose proof(rjbL_data e u en ev rec MGen Iu)as Ien.
pose proof Ien as((Sen&Oen) &Ben&Aen).
pose proof(path_mapped _ _ _ _ M Inner)as Men.
destruct(Yfxm en mid ev rec exn Men Fe Gap Aen(Ca en Ien)Sen GT)as(Sm&Om).
pose proof(YfeY en mid ev rec exn Men Fe(conj(proj1 Sen)Ben)GT)as Bm.
assert(SFt:Yj t=Yj mid)by(rewrite Exit;exact SF).
apply(FromQ mid SFt);split.
*split;[exact Sm|intros a A;rewrite(Om a A);exact(Oen a A)].
*exact(proj2 Bm).
Qed.
End Qj7.
Module QbOP.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaC QT QN QU Qap Qab QdH QZ.
Import asm.
Import QmZ QQ QaP Qf0 QpE QJ.
Import alignment.
Import Qbe QU Qap QZ Qa7 Qaa QaC QN QT QnC QQ.
Import Parameters SourceSemantics.
Import QaZ.
Import QQ Qab Q4b Qac QP5.
Import SourceAllocation.
Import QE1 Qbu Qa2 Qb1.
Import QT QN QU Qcf Qa4 QbI Qbc QaQ Qap Qaa QZ QeG QaH FrameIterationWork QJ Qab.
Import Parameters.
Import Qby QZ Qgu Qak Qaq QEx Qa2.
Import Qfa QmC Qbu QV0 Qkh.
Import ProtectedGlobal QAB.
Import Qg2 QdU Qar QBh.
Import Qa4 Qcf QCw Qmv Qe0 Qbf QbK QQ QBV Qjy SiteTracker Qbo Qaj QO8 QmM Qgp Qvj Qqb.
Import Qaa QbD Qfx Qac Ql5 QwK Qb1.
Import SourceSemantics.
Import Qgp Qab QbEI Q7k Qbv QbEH Qa4 Qco Qgu Qs6 QO8 QmM QaB.
Import QAB QdU Qar QbD QBV QjM QrZ Qg0 Qli Qbf Qf2 Qmx Qcf Qfx QbK Qbe SiteTracker.
Import QGj QaM.
Import Qpy Qbl.
Import QO8 QbIF QzG QBV QaM Qf2 Qe0 Q0m.
Import QmZ QkO Q7k Qat Qa9.
Import QEx QPT Qj5 Qbp QaP.
Import QaQ Qa7 Qco.
Import Qaa.
Import MessageFields.
Import QbF Qwz QiK Qil QjF Qac QGo QmC.
Import QE1 Q4b Qkh QR7 QwK Qbv Qvj Qbe Qb1 Qgp QmM QBh Qbu QbFP QmD QQi QjM QbK QbD Qar.
Import QSe Qmx Qbf QcA Qji QCw QbEI Qql QbEH QdU Qs6 QaZ.
Import QN QT QJ QU QPP QG QQh Qow Qaq Quj QbX QZ Qak QCu QQ Qcs QtL QVW Qa3 Qab QaC.
Import QbI Qkz.
Import FrameIterationWork Qbc.
Import Qbo Qa9G Qa2 Qcf Qap QF7.
Import Qa4 QUj ProtectedGlobal Qa3C Qaj.
Import QbFQ QtB QCM QRF QaB Qj7 QV1 QFJ Q3r.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
  Lemma Yfxu {F}(x z:state 64 F)ev body leaves r:code x=Yi ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->YH ev ->List.forallb(YbOV(Ydz leaves)[64;72;192])leaves=true ->List.forallb(preserves_key(strlit "ev")4)leaves=true ->bound_frame_writes(Ydz leaves)[64;72;192]body=true ->YqZ body=true ->evaluate(body,x)=(r,z) ->forall a,(w2n a<w2n ev \/w2n ev+280<=w2n a \/exists j,List.In j[8;16;24;32;40;88;136;232] /\a=(ev+n2w j)%w) ->memory z a=memory x a.
Proof.
intros C Ev Fe Calls Glob Slots CW Body.
pose proof Fe as(_&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
pose proof(YHt x z ev body leaves r C Ev Calls Glob Slots CW Body)as Keep.
intros a A;apply Keep;intros i I E;subst a.
destruct A as[A|[A|(j&J&E)]]; [rewrite Off in A by(cbn in I;intuition lia);lia|rewrite Off in A by(cbn in I;intuition lia);cbn in I;intuition lia|apply(f_equal(@w2n 64))in E;rewrite !Off in E by(cbn in I,J;intuition lia);cbn in I,J;intuition lia].
Qed.
  Lemma Yfxv {F} root(start o:state 64 F)ev rec site args:mapped start ->YH ev ->w2n rec+104<=w2n ev ->YJ site(strlit "charge_state_gas")args ->YcR root start(rjbL o ev rec)site(strlit "charge_state_gas")args.
Proof.
intros M Fe Gap Here x p ls rt r z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)charge_lookup Look)as ->.
pose proof Ix as((Sx&_) &_).
pose proof(proj1(proj1 Sx))as Ev.
pose proof(Yfxu(set_locals ls(dec_clock x))z ev _ YbOb r(proj1 Mx)Ev Fe(proj1 state_charge_writes_checked)(proj1(proj2 state_charge_writes_checked))(proj2(proj2 state_charge_writes_checked))charge_cw Body)as Kp.
exact(rjbL_write x z o ev rec Fe Gap(YfYJ(set_locals ls(dec_clock x))z r(proj1 Mx)Body)Kp Ix).
Qed.
Definition qbbC {F}(o:state 64 F)ev rec(x:state 64 F):=YdX o x ev rec/\Yad x ev.
  Lemma Yfxw {F} root(start o:state 64 F)ev rec site args:mapped start ->YH ev ->w2n rec+104<=w2n ev ->YJ site(strlit "credit_state_gas_refund")args ->YcR root start(qbbC o ev rec)site(strlit "credit_state_gas_refund")args.
Proof.
intros M Fe Gap Here x p ls rt r z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)YfYI Look)as ->.
destruct Ix as((Sx&Ox) &Bf).
pose proof(proj1(proj1 Sx))as Ev.
pose proof(Yfxu(set_locals ls(dec_clock x))z ev _[strlit "min"]r(proj1 Mx)Ev Fe(proj1 credit_writes_checked)(proj1(proj2 credit_writes_checked))(proj2(proj2 credit_writes_checked))credit_cw Body)as Kp.
pose proof(YfYK(set_locals ls(dec_clock x))z r(proj1 Mx)Body)as Gl.
split;[exact(Yfxf x z o ev rec Fe Gap Gl Kp(conj Sx Ox))|].
apply(YjP x z ev);[rewrite Gl;reflexivity| |exact Bf].
intros i I;unfold Yl;apply Kp;right;right;exists i;split;[destruct I as[->|[->| ->]];cbn;tauto|reflexivity].
Qed.
  Theorem Yfxx {F}(start e y o:state 64 F)ev rec r:panSem.code start=Yi ->reached QG.entry_call start(Yh guestFn_op_call)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev -> (forall site f args,(Ydz Yh4 f||bool_decide(f=strlit "get_account") ||bool_decide(f=strlit "is_account_alive"))=true ->f<>strlit "extend_memory" ->YJ site f args ->YcR(before_mark Yb8(Yh guestFn_op_call))e(rjbL o ev rec)site f args) ->rjbL o ev rec e ->evaluate(before_mark Yb8(Yh guestFn_op_call),e)=(r,y) ->YaX r ->rjbL o ev rec y.
Proof.
intros Cs Root M Fe Gap Writers Ie Run Flow.
set(Q:=rjbL o ev rec).
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)by(intros x z E _ _;exact(rjbL_data o x z ev rec E)).
assert(Check:Yjk Yns(effect_function YEm 5)(before_mark Yb8(Yh guestFn_op_call))=true)by exact call_prefix_checked.
refine(YCA _ e Q T _(Yqm _ _ Q T YEm _ M 5)M Yns _ _ Check e r y(reached_root _ _)Ie Run Flow).
- intros site f args B Here x p ls rt r0 z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as((Sx&Ox) &Bf&Ba).
pose proof(proj1(proj1 Sx))as Ev.
unfold YEm,cc_bnd,YsO in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[[[[[[Rd|Chg]|Cost]|Pop]|Mask]|Wr]|Zr]|Lt]|Ga]|Ia]|Cg].
+assert(Ar:arithmetic_reader 5 f=true).
{ unfold YJw in Rd;apply Ync in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ e Q f Ar T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+apply bool_decide_spec in Chg;subst f.
pose proof(Yli _ e o ev rec site(strlit "charge_gas")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(YwD _ e ev rec M Fe site(strlit "charge_gas")args(or_intror(or_introl eq_refl))Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
exact(conj Bz0(conj Bz Az)).
+apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs&_&Found&_).
destruct r0 as[[| | | |rv|tag ex|evt]|];try contradiction.
*assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some( [(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])], (Yh guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(YTU(set_locals ls(dec_clock x))z ev(load_table(memory x)ev 32)rv(proj1 Mx)Ev(Ybx _ _ _)Body)as(Mf&Gf).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B0&_).
apply(T x z);[unfold Yx;rewrite Mf,Gf;reflexivity|exact D|exact B0|exact Ix].
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjH(p,set_locals ls(dec_clock x))(proj1 Mx)(YsZ x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
+apply bool_decide_spec in Pop;subst f.
pose proof(Yli _ e o ev rec site(strlit "stack_pop")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(YwD _ e ev rec M Fe site(strlit "stack_pop")args(or_introl eq_refl)Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
exact(conj Bz0(conj Bz Az)).
+apply bool_decide_spec in Mask;subst f.
pose proof Enter as(vs&_&Found&_).
assert(Lg:=Found);rewrite(proj1 Mx)in Lg.
destruct r0 as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Yn9 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
pose proof Fe as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(Yxy(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev ltac:(lia)Body)as(Gl&Mem).
apply(rjbL_write x z o ev rec Fe Gap Gl);[|exact Ix].
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
intros a[A|[A|(j&J& ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia].
+destruct(classic(f=strlit "extend_memory"))as[->|Ne];[|exact(Writers site f args ltac:(rewrite Wr;reflexivity)Ne Here x p ls rt r0 z At Ix Enter Body Fl)].
destruct(Yg4 Yb8 _ _ _ _ _ _ _ _ Root At Here)as(site' &Root' &Here').
exact(YHO start x z o site' ev rec args p ls rt r0 Cs Root' Here' Mx Fe Gap Ix Enter Body Fl).
+apply bool_decide_spec in Zr;subst f.
assert(Az:arithmetic_reader 5(strlit "u256_is_zero")=true)by(vm_compute;reflexivity).
exact(reader_invocation _ e Q(strlit "u256_is_zero")Az T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+apply bool_decide_spec in Lt;subst f.
assert(Al:arithmetic_reader 5(strlit "u256_lt")=true)by(vm_compute;reflexivity).
exact(reader_invocation _ e Q(strlit "u256_lt")Al T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+apply bool_decide_spec in Ga;subst f.
assert(Wg:(Ydz Yh4(strlit "get_account") ||bool_decide(strlit "get_account"=strlit "get_account") ||bool_decide(strlit "get_account"=strlit "is_account_alive"))=true)by(rewrite !Bool.orb_true_iff;left;right;apply bool_decide_spec;reflexivity).
exact(Writers site(strlit "get_account")args Wg ltac:(discriminate)Here x p ls rt r0 z At Ix Enter Body Fl).
+apply bool_decide_spec in Ia;subst f.
assert(Wa:(Ydz Yh4(strlit "is_account_alive") ||bool_decide(strlit "is_account_alive"=strlit "get_account") ||bool_decide(strlit "is_account_alive"=strlit "is_account_alive"))=true)by(rewrite !Bool.orb_true_iff;right;apply bool_decide_spec;reflexivity).
exact(Writers site(strlit "is_account_alive")args Wa ltac:(discriminate)Here x p ls rt r0 z At Ix Enter Body Fl).
+apply bool_decide_spec in Cg;subst f.
exact(Yfxv _ e o ev rec site args M Fe Gap Here x p ls rt r0 z At Ix Enter Body Fl).
- intros q Sp x r0 z At Ix Body Fl;destruct q;try discriminate Sp.
exact(Yfxg x z o ev rec _ _ r0 Sp Fe Gap Ix Body Fl).
Qed.
Definition Yfxy:=match YCZ with Seq a _=>a|_=>panLang.Skip end.
Definition Yfxz:=match YCZ with Seq _(Dec _ _ _(Seq _ q))=>q|_=>panLang.Skip end.
Definition cr_s1:=match Yfxz with Seq a _=>a|_=>panLang.Skip end.
Definition cr_s2:=match Yfxz with Seq _(Seq a _)=>a|_=>panLang.Skip end.
Definition cr_if:=match Yfxz with Seq _(Seq _ c)=>c|_=>panLang.Skip end.
Definition st_a(p:panLang.prog 64):=match p with panLang.Store a _=>a|_=>panLang.Const(n2w 0)end.
Definition st_v(p:panLang.prog 64):=match p with panLang.Store _ v=>v|_=>panLang.Const(n2w 0)end.
Example cr_shape:YCZ=Seq Yfxy(Dec(strlit "empty")One(Var Global(strlit "evm_empty")) (Seq(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])(Seq cr_s1(Seq cr_s2 cr_if)))) /\ cr_s1=panLang.Store(st_a cr_s1)(st_v cr_s1) /\cr_s2=panLang.Store(st_a cr_s2)(st_v cr_s2).
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition Yfy0 f:=bool_decide(f=strlit "credit_state_gas_refund").
Example cr_checks:Yeo(effect_function YcN 1)Yfxy=true/\Yeo(effect_function Yfy0 5)cr_if=true/\ YwN Ykg(st_a cr_s1)(st_v cr_s1)=true/\YwN Ykg(st_a cr_s2)(st_v cr_s2)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
  Lemma Yfy1 {F}(s t o:state 64 F)ev rec:mapped s ->YH ev ->w2n rec+104<=w2n ev ->qbb o ev rec s ->evaluate(YCZ,s)=(None,t) ->qbb o ev rec t.
Proof.
intros M Fe Gap(Bs&Bf)Run.
destruct cr_shape as(Sh&S1&S2).
destruct cr_checks as(Ck1&Ckf&W1&W2).
rewrite Sh in Run.
destruct(Ya5 _ _ _ _ Run)as(m1&Push&Rest).
pose proof(YOV s m1 o ev rec _ 1 None Ck1 M Fe Gap Bs Push Logic.I)as Bm1.
pose proof(Ytd _ s m1 ev rec 1 None Ck1 M Fe(conj(proj1(proj1 Bs))Bf)Push Logic.I)as Wm1.
pose proof(YI _ _ _ _ Push M)as M1.
destruct(Yd3 _ _ _ _ _ _ Rest)as(v&u&V&Eu& ->).
set(d:=set_var(strlit "empty")v m1)in*.
destruct(Ya5 _ _ _ _ Eu)as(m2&Rc&Stores).
pose proof(Yfxp d m2 o ev rec M1 Fe Gap(conj Bm1(proj2 Wm1))Rc)as(B2&P2).
pose proof(YI _ _ _ _ Rc M1)as M2.
destruct(Ya5 _ _ _ _ Stores)as(m3&St1&Rest2).
destruct(Ya5 _ _ _ _ Rest2)as(m4&St2&IfR).
rewrite S1 in St1;rewrite S2 in St2.
pose proof(YI _ _ _ _ St1 M2)as M3.
pose proof(YI _ _ _ _ St2 M3)as M4.
pose proof(Yfxa m2 m3 o ev rec _ _ W1 Fe Gap B2 St1)as B3.
pose proof(YfRO m2 m3 ev rec _ _ W1 Fe(conj(proj1(proj1 B2))P2)St1)as P3.
pose proof(Yfxa m3 m4 o ev rec _ _ W2 Fe Gap B3 St2)as B4.
pose proof(YfRO m3 m4 ev rec _ _ W2 Fe P3 St2)as P4.
set(Q:=qbbC o ev rec).
assert(T:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)by(intros x y E _ _(Bx&Px);exact(conj(YsT o x y ev rec E Bx)(Yem x y ev E Px))).
assert(Calls:forall site f args,Yfy0 f=true ->YJ site f args ->YcR cr_if m4 Q site f args)by(intros site f args B Here;apply bool_decide_spec in B;subst f;exact(Yfxw cr_if m4 o ev rec site args M4 Fe Gap Here)).
pose proof(YvW cr_if m4 Q T _(Yqm cr_if m4 Q T Yfy0 Calls M4 5)M4 cr_if Ckf m4 None u(reached_root _ _)(conj B4(proj2 P4))IfR Logic.I)as(B5&P5).
assert(E:Yx(YcX m1 u(strlit "empty"))=Yx u)by reflexivity.
split;[exact(YsT o u _ ev rec E B5)|exact(Yem u _ ev E P5)].
Qed.
Lemma Yfy2 {F}(s t o:state 64 F)ev rec ex:mapped s ->YH ev ->w2n rec+104<=w2n ev ->qbb o ev rec s ->evaluate(YCZ,s)=(Some(Exception evm_tag ex),t) ->qbb o ev rec t.
Proof.
intros M Fe Gap(Bs&Bf)Run.
change YCZ with(Seq(match YCZ with Seq a _=>a|_=>panLang.Skip end)(match YCZ with Seq _ b=>b|_=>panLang.Skip end))in Run.
assert(Ck1:Yeo(effect_function YcN 1)(match YCZ with Seq a _=>a|_=>panLang.Skip end)=true)by(vm_compute;reflexivity).
destruct(seq_split _ _ _ _ _ Run)as[(m&Push&Rest)|(_&Push)].
- exfalso.
assert(Ck:evm_error_free(evm_safe_callee 16)(match YCZ with Seq _ b=>b|_=>panLang.Skip end)=true)by(vm_compute;reflexivity).
exact(YBJ _(Yn9 16)_ Ck m t ex(proj1(YI _ _ _ _ Push M))Rest).
- split;[exact(YOV s t o ev rec _ 1 _ Ck1 M Fe Gap Bs Push eq_refl)|].
exact(proj2(Ytd _ s t ev rec 1 _ Ck1 M Fe(conj(proj1(proj1 Bs))Bf)Push eq_refl)).
Qed.
Theorem Yfy3 {F}(start e t:state 64 F)ev rec ret:panSem.code start=Yi ->reached QG.entry_call start(Yh guestFn_op_call)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev -> (forall site f args,(Ydz Yh4 f||bool_decide(f=strlit "get_account") ||bool_decide(f=strlit "is_account_alive"))=true ->f<>strlit "extend_memory" ->YJ site f args ->YcR(before_mark Yb8(Yh guestFn_op_call))e(rjbL e ev rec)site f args) ->YaE e ev rec ->Yad e ev ->YZ e ->evaluate(Yh guestFn_op_call,e)=(Some(panSem.Return ret),t) -> (YdX e t ev rec/\Yad t ev) \/ (exists en mid,reached(Yh guestFn_op_call)e(Yh guestFn_generic_call)en/\ evaluate(Yh guestFn_generic_call,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) /\Yj t=Yj mid).
Proof.
intros Cs Root M Fe Gap Writers Sx Bf Ba Run.
destruct Y41 as(Cut0&Sh&FT).
destruct(Yhh _ _ _ _ Cut0 _ _ _ _ _(reached_root _ e)Run)as(u&last&Path&Site&_&Bind).
destruct(Ykq _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfS _ _ _ _ _ Path)as(pre&Exec&Data).
assert(Ie:rjbL e ev rec e)by(split;[exact(conj Sx(fun a _=>eq_refl))|exact(conj Bf Ba)]).
pose proof(Yfxx start e pre e ev rec None Cs Root M Fe Gap Writers Ie Exec Logic.I)as Ipre.
pose proof(rjbL_data e pre u ev rec(eq_sym Data)Ipre)as Iu.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
rewrite Sh in Bind,Site.
destruct(YaG _ _ _ _ _ FT Bind)as(m&IfRun&TailRun).
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as SiteIf.
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ IfRun))as SiteT.
pose proof(path_mapped _ _ _ _ M SiteT)as Mm.
rewrite call_tail_shape in TailRun.
assert(Tail:qbb e ev rec m ->YdX e t ev rec/\Yad t ev).
{ intros(Bm&Pm).
pose proof(YOV m last e ev rec QGj.after_started 1 _ started_tail_checked Mm Fe Gap Bm TailRun Logic.I)as Bl.
pose proof(Ytd QGj.after_started m last ev rec 1 _ started_tail_checked Mm Fe(conj(proj1(proj1 Bm))Pm)TailRun Logic.I)as Pl.
assert(Et:Yx t=Yx last)by exact(f_equal(@Yx F)Exit).
exact(conj(YsT e last t ev rec Et Bl)(proj2(Yt5 last t ev rec Et Pl))). }
rewrite evaluate_eqn in IfRun;cbn[evaluate_body]in IfRun.
destruct(eval u Yy0)as[[[w]| |]|]eqn:G;try discriminate IfRun.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in IfRun,SiteB.
- left;exact(Tail(Yfy1 u m e ev rec Mu Fe Gap(conj(proj1 Iu)(proj1(proj2 Iu)))IfRun)).
- destruct(YfYT _ _ _ _(proj1 Mu)SiteB IfRun)as(en&flag&mid&Inner&MGen&Call&SFm&Sm).
pose proof(rjbL_data e u en ev rec MGen Iu)as Ien.
pose proof Ien as((Sen&Oen) &Ben&_).
pose proof(path_mapped _ _ _ _ M Inner)as Men.
destruct(classic(flag=ValWord(n2w 1)))as[F1|F1].
+right;subst flag.
assert(Hs:Ya m(strlit "started")(n2w 1))by(unfold Ya;exact Sm).
pose proof(QGj.started_skip m last ret Hs TailRun)as Lm.
exists en,mid;split;[exact Inner|split;[exact Call|rewrite Exit,Lm;exact SFm]].
+left.
destruct(Yfxe en mid ev rec flag Men Fe Gap Sen Call F1)as(_&Bm).
destruct(YfRR en mid ev rec flag Men Fe(conj(proj1 Sen)Ben)Call F1)as(_&Pm).
assert(Em:Yx m=Yx mid)by exact(f_equal(@Yx F)SFm).
apply Tail;split.
*apply(YsT e mid m ev rec Em);split;[exact(proj1 Bm)|intros a A;rewrite(proj2 Bm a A);exact(Oen a A)].
*exact(proj2(Yt5 mid m ev rec Em Pm)).
Qed.
Theorem Yfy4 {F}(start e t:state 64 F)ev rec exn:panSem.code start=Yi ->reached QG.entry_call start(Yh guestFn_op_call)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev -> (forall site f args,(Ydz Yh4 f||bool_decide(f=strlit "get_account") ||bool_decide(f=strlit "is_account_alive"))=true ->f<>strlit "extend_memory" ->YJ site f args ->YcR(before_mark Yb8(Yh guestFn_op_call))e(rjbL e ev rec)site f args) ->YaE e ev rec ->Yad e ev ->YZ e ->evaluate(Yh guestFn_op_call,e)=(Some(Exception(strlit "EvmErr")exn),t) ->YdX e t ev rec/\YjK t ev rec.
Proof.
intros Cs Root M Fe Gap Writers Sx Bf Ba Run.
destruct Y41 as(Cut0&Sh&FT).
assert(Ie:rjbL e ev rec e)by(split;[exact(conj Sx(fun a _=>eq_refl))|exact(conj Bf Ba)]).
assert(FromQ:forall x,Yj t=Yj x ->qbb e ev rec x ->YdX e t ev rec/\YjK t ev rec).
{ intros x SF(Bx&Px);assert(Et:Yx t=Yx x)by exact(f_equal(@Yx F)SF).
exact(conj(YsT e x t ev rec Et Bx)(Yt5 x t ev rec Et(conj(proj1(proj1 Bx))Px))). }
destruct(YDG _ _ _ Cut0 _ _ _ _ _ _(reached_root _ e)Run)as[Early|(u&last&Path&Site&Bind)].
{ destruct(Yfxx start e t e ev rec _ Cs Root M Fe Gap Writers Ie Early eq_refl)as(Bt&Pt&_).
exact(conj Bt(conj(proj1(proj1 Bt))Pt)). }
destruct(Ykq _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfS _ _ _ _ _ Path)as(pre&Exec&Data).
pose proof(Yfxx start e pre e ev rec None Cs Root M Fe Gap Writers Ie Exec Logic.I)as Ipre.
pose proof(rjbL_data e pre u ev rec(eq_sym Data)Ipre)as Iu.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
rewrite Sh in Bind,Site.
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as SiteIf.
assert(Ca:forall x,rjbL e ev rec x ->child_arena x rec).
{ intros x((Sx' &_) &_&Ar).
destruct Ar as(hp&fp&sp& (_&Fp&Sp) & (_&_&_&Le' &_)).
destruct(proj1(proj2 Sx'))as(base&cap&top&_&_&Top&TR&_).
rewrite Sp in Top;injection Top as<-.
exists fp,sp;split;[exact Fp|split;[exact Sp|lia]]. }
destruct(seq_split _ _ _ _ _ Bind)as[(m&IfRun&TailRun)|(_&IfThrow)].
- pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ IfRun))as SiteT.
pose proof(path_mapped _ _ _ _ M SiteT)as Mm.
rewrite call_tail_shape in TailRun.
assert(Tail:qbb e ev rec m ->YdX e t ev rec/\YjK t ev rec).
{ intros(Bm&Pm);apply(FromQ last(f_equal(fun x=>x)Exit));split.
- exact(YOV m last e ev rec QGj.after_started 1 _ started_tail_checked Mm Fe Gap Bm TailRun eq_refl).
- exact(proj2(Ytd QGj.after_started m last ev rec 1 _ started_tail_checked Mm Fe(conj(proj1(proj1 Bm))Pm)TailRun eq_refl)). }
rewrite evaluate_eqn in IfRun;cbn[evaluate_body]in IfRun.
destruct(eval u Yy0)as[[[w]| |]|]eqn:G;try discriminate IfRun.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in IfRun,SiteB.
+exact(Tail(Yfy1 u m e ev rec Mu Fe Gap(conj(proj1 Iu)(proj1(proj2 Iu)))IfRun)).
+destruct(YfYT _ _ _ _(proj1 Mu)SiteB IfRun)as(en&flag&mid&Inner&MGen&Call&SFm&Sm).
destruct(classic(flag=ValWord(n2w 1)))as[F1|F1].
*subst flag;assert(Hs:Ya m(strlit "started")(n2w 1))by(unfold Ya;exact Sm).
destruct(Y2x m last _ Hs TailRun)as(v&Bad);discriminate Bad.
*pose proof(rjbL_data e u en ev rec MGen Iu)as Ien.
pose proof Ien as((Sen&Oen) &Ben&_).
pose proof(path_mapped _ _ _ _ M Inner)as Men.
destruct(Yfxe en mid ev rec flag Men Fe Gap Sen Call F1)as(_&Bm).
destruct(YfRR en mid ev rec flag Men Fe(conj(proj1 Sen)Ben)Call F1)as(_&Pm).
assert(Em:Yx m=Yx mid)by exact(f_equal(@Yx F)SFm).
apply Tail;split.
{ apply(YsT e mid m ev rec Em);split;[exact(proj1 Bm)|intros a A;rewrite(proj2 Bm a A);exact(Oen a A)]. }
{ exact(proj2(Yt5 mid m ev rec Em Pm)). }
- rewrite evaluate_eqn in IfThrow;cbn[evaluate_body]in IfThrow.
destruct(eval u Yy0)as[[[w]| |]|]eqn:G;try discriminate IfThrow.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in IfThrow,SiteB.
+exact(FromQ last Exit(Yfy2 u last e ev rec exn Mu Fe Gap(conj(proj1 Iu)(proj1(proj2 Iu)))IfThrow)).
+destruct(YfYU _ _ _ _ exn(proj1 Mu)SiteB IfThrow)as(en&mid&Inner&MGen&GT&SF).
pose proof(rjbL_data e u en ev rec MGen Iu)as Ien.
pose proof Ien as((Sen&Oen) &Ben&Aen).
pose proof(path_mapped _ _ _ _ M Inner)as Men.
destruct(Yfxm en mid ev rec exn Men Fe Gap Aen(Ca en Ien)Sen GT)as(Sm&Om).
pose proof(YfeY en mid ev rec exn Men Fe(conj(proj1 Sen)Ben)GT)as Bm.
assert(SFt:Yj t=Yj mid)by(rewrite Exit;exact SF).
apply(FromQ mid SFt);split.
*split;[exact Sm|intros a A;rewrite(Om a A);exact(Oen a A)].
*exact(proj2 Bm).
Qed.
End QbOP.
Module QwB.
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
Import QdH QmZ.
Import QaP Qf0 QpE.
Import QnC Q4b QP5 QE1.
Import Qbc QaQ QeG QaH FrameIterationWork.
Import Qby.
Import QEx.
Import Qbu.
Import QV0.
Import ProtectedGlobal.
Import Qg2 QBh Qmv Qjy Qvj Qqb Ql5 QwK Qgp Qab.
Import Qbe SiteTracker.
Import Qkh.
Import QT QN Qap Qa2 Qpy Qa7 QJ.
Import MessageFields.
Import QaM Qe0 Q0m.
Import asm.
Import Qat Qa9.
Import QEx QPT Qj5 Qbp QaP.
Import QaQ.
Import MessageFields.
Import QbF Qwz QiK Qil QjF.
Import QE1 Q4b Qkh QR7 Qa7 QwK Qvj Qbe Qgp QBh Qbu QmD QQi.
Import QbFQ.
Import QN QT QJ QPP QQh Qow Quj QbX QCu Qcs QtL QVW Qa3 Qab.
Import Qkz.
Import FrameIterationWork Qbc.
Import Qa9G Qa2 Qap QF7.
Import ProtectedGlobal Qa3C.
Import Base.
Import QT QaM QbM QSF QN QJ.
Import alignment.
Import SourceAllocation.
Import Parameters.
Import SourceSemantics.
Import Qkq.
Local Opaque Yi guestAst evaluate dispatcher.
  Fixpoint lr2(p:prog 64):option(list(exp 64)):=match p with|panLang.Skip=>Some[] |panLang.Return e=>Some[e] |Seq a b|If _ a b=>match lr2 a,lr2 b with Some xs,Some ys=>Some(xs++ys)%list|_,_=>None end|Dec _ _ _ p|DecCall _ _ _ _ p=>lr2 p|panLang.Store _ _=>Some[] |panLang.Call(Some(None,None))_ _=>Some[] |_=>None end.
Theorem Yfy5 {F} p xs:lr2 p=Some xs ->forall(root:prog 64)(start s t:state 64 F)ret,reached root start p s ->evaluate(p,s)=(Some(panSem.Return ret),t) ->exists expr st,List.In expr xs/\ reached root start(panLang.Return expr)st/\eval st expr=Some ret.
Proof.
revert xs;induction p;intros xs Check;cbn[lr2]in Check;repeat match type of Check with context[match ?x with Some _=>_|None=>_ end]=>match x with lr2 _=>fail 1|_=>destruct x end end;try discriminate Check;intros root start st0 t ret At Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite ?fix_clock_evaluate in Run.
all:try solve[repeat match type of Run with context[match ?x with _=>_ end]=>destruct x end;try discriminate Run;repeat match type of Run with context[if ?c then _ else _]=>destruct c end;try discriminate Run;try(injection Run as Run _;discriminate Run)].
all:lazymatch goal with At:reached _ _(Dec _ _ _ _)_|- _=>destruct(eval st0 e)as[val|]eqn:E;[|discriminate Run];destruct(bool_decide _)eqn:Sh;[apply bool_decide_spec in Sh|discriminate Run];destruct(evaluate(p,_))as[o u]eqn:Body;injection Run as ->_;eapply IHp;[exact Check|eapply reached_child;[exact At|eapply dec_run;[eassumption|first[eassumption|symmetry;eassumption]]]|exact Body] |_=>idtac end.
all:lazymatch goal with At:reached _ _(DecCall _ _ _ _ _)_|- _=>destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate Run];destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate Run];destruct(clock st0=?0)eqn:Cl;[discriminate Run|apply N.eqb_neq in Cl];rewrite fix_clock_evaluate in Run;destruct(evaluate(b,_))as[[r|]u]eqn:B;[destruct r|];try discriminate Run;destruct(_&&_)%bool eqn:Sh;[|discriminate Run];apply andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T;destruct(evaluate(p,_))as[o z]eqn:Body;injection Run as ->_;eapply IHp;[exact Check|eapply reached_child;[exact At|eapply continuation_run;[exists vs;split;[exact A|split;[exact L|exact Cl]]|exact B|exact S|exact T]]|exact Body] |_=>idtac end.
all:try solve[destruct(eval st0 e)as[val|]eqn:E;[|discriminate Run];destruct(bool_decide _)eqn:Sh;[apply bool_decide_spec in Sh|discriminate Run];destruct(evaluate(p,_))as[o u]eqn:Body;injection Run as ->_;eapply IHp;[exact Check|eapply reached_child;[exact At|eapply dec_run;[eassumption|first[eassumption|symmetry;eassumption]]]|exact Body]].
all:try solve[destruct(lr2 p1)as[lefts|];[|discriminate Check];destruct(lr2 p2)as[rights|];[injection Check as<-|discriminate Check];destruct(evaluate(p1,st0))as[[r|]u]eqn:First; [injection Run as -> <-;destruct(IHp1 _ eq_refl _ _ _ _ _(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))First)as(x&st&In&R&E);exists x,st;split;[apply in_or_app;left;exact In|auto] |destruct(IHp2 _ eq_refl _ _ _ _ _(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ First))Run)as(x&st&In&R&E);exists x,st;split;[apply in_or_app;right;exact In|auto]]].
all:try solve[destruct(lr2 p1)as[lefts|];[|discriminate Check];destruct(lr2 p2)as[rights|];[injection Check as<-|discriminate Check];destruct(eval st0 e)as[[[w]| | ]|]eqn:G;try discriminate Run;pose proof(reached_child _ _ _ _ _ _ At(branch_run _ p1 p2 _ _ G))as Branch;destruct(negb _)eqn:Z in Run,Branch; [destruct(IHp1 _ eq_refl _ _ _ _ _ Branch Run)as(x&st&In&R&E);exists x,st;split;[apply in_or_app;left;exact In|auto] |destruct(IHp2 _ eq_refl _ _ _ _ _ Branch Run)as(x&st&In&R&E);exists x,st;split;[apply in_or_app;right;exact In|auto]]].
all:try solve[destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate Run];destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate Run];destruct(clock st0=?0)eqn:Cl;[discriminate Run|apply N.eqb_neq in Cl];rewrite fix_clock_evaluate in Run;destruct(evaluate(b,_))as[[r|]u]eqn:B;[destruct r|];try discriminate Run;destruct(_&&_)%bool eqn:Sh;[|discriminate Run];apply andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T;destruct(evaluate(p,_))as[o z]eqn:Body;injection Run as ->_;eapply IHp;[exact Check|eapply reached_child;[exact At|eapply continuation_run;[exists vs;auto|exact B|exact S|exact T]]|exact Body]].
all:try solve[injection Check as<-;destruct(eval st0 e)eqn:E;[|discriminate Run];destruct(_<=?_)in Run;[injection Run as ->_|discriminate Run];exists e,st0;split;[now left|auto]].
all:repeat match goal with q:(_*_)%type|- _=>destruct q end;repeat match type of Check with context[match ?x with _=>_ end]=>destruct x end;try discriminate Check;cbn in Run;repeat match type of Run with context[match ?x with _=>_ end]=>destruct x end;try discriminate Run;repeat match type of Run with context[if ?c then _ else _]=>destruct c end;try discriminate Run.
Qed.
  Example gc_rest2_returns:lr2 YcK=Some[panLang.Const(n2w 1)].
Proof. vm_compute;reflexivity. Qed.
Lemma Yfy6 {F}(u last:state 64 F)v:evaluate(YcK,u)=(Some(panSem.Return v),last) ->v=ValWord(n2w 1).
Proof.
intro Run;destruct(Yfy5 _ _ gc_rest2_returns YcK u u last v(reached_root _ _)Run)as(e&st& [<-|[]] &_&Read).
cbn in Read;injection Read as<-;reflexivity.
Qed.
  Definition Yp8(p:prog 64):bool:=match p with Seq(panLang.Call _ f _)_=>bool_decide(f=strlit "start_child") |_=>false end.
Definition YZq:=match prefix_target Yp8[]YcK with Some(Seq(panLang.Call _ _ a)_)=>a|_=>[]end.
Definition YhP:prog 64:=panLang.Call(Some(None,None))(strlit "start_child")YZq.
Example sc_cut:prefix_target Yp8[]YcK=Some(Seq YhP(panLang.Return(panLang.Const(n2w 1)))).
Proof. vm_compute;reflexivity. Qed.
  End QwB.
Module Qs4.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qap Qab QdH QZ QaK.
Import asm.
Import QaO QmZ QQ QaP Qf0 QpE QJ.
Import alignment.
Import Qbe QaK QaO QU QaA Qap QZ Qa7 Qaa QN QT QnC QQ.
Import Parameters SourceSemantics.
Import QQ Qab Q4b Qac QP5.
Import SourceAllocation.
Import QE1 Qbu Qa2 Qb1 Qct Qes.
Import QT QN QU Qcf Qa4 Qbc QaQ Qap Qaa QZ QaG QeG QaH FrameIterationWork QJ Qab.
Import Parameters.
Import Qby QZ Qak Qaq QbQ Qob QlK QEx Qa2.
Import Qnh Qfa QaK QaO Qm7 Qbu Qct Qes QaG QV0 Qkh.
Import ProtectedGlobal QAB.
Import Qg2 QdU Qar QBh.
Import Qa4 Qcf QCw Qmv Qe0 Qbf QbK QQ QBV QaA Qjy SiteTracker Qbo Qaj QO8 QmM Qgp Qvj Qqb.
Import Qaa QbD Qfx Qac QY Ql5 QwK Qb1.
Import SourceSemantics.
Import Qgp Qab Q7k Qbv QbEH QaK Qa4 Qco Qs6 QO8 QmM.
Import QAB QdU Qar QbD QBV QjM QrZ Qg0 Qli Qbf Qf2 Qmx Qcf Qfx QbK QaO Qbe SiteTracker.
Import QGj QaM.
Import Qpy Qbl.
Import QO8 QBV QaM Qf2 Qe0 Q0m.
Import QmZ QkO QaO Q7k Qat Qa9.
Import QEx QPT Qj5 Qbp QaP.
Import QaQ Qa7 Qm7 Qco.
Import Qaa.
Import QaA.
Import MessageFields.
Import QbF Qwz QiK Qil QjF Qac QGo QaG.
Import QE1 Q4b Qkh Qes QR7 QwK Qbv Qvj Qbe Qb1 Qgp QmM QBh Qbu QmD QQi QjM QbK Qar.
Import QSe Qmx QvE Qbf QcA Qji QCw Qql QbEH QpT Qs6.
Import QN QT QJ QU QPP QG QQh Qow Qaq Quj QbX QZ Qak QCu QQ QbQ Qcs QtL QVW QY Qa3 Qab.
Import Qkz.
Import FrameIterationWork Qbc.
Import Qbo Qa9G Qa2 Qcf Qap QaK QF7.
Import Qa4 ProtectedGlobal Qa3C Qaj.
Import QbFQ QtB QCM QRF Qj7 QV1 Q3r QdU QbD Qct.
Import Base.
Import Qbl QT QaM QbM QQ QSF QN QJ.
Import QCM QV1 Q6b QCw.
Import QbOP Qj7 Qs6 Qkq QwB QbFW QVx QRF.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Lemma YqP {F}(o x y:state 64 F)ev rec:Yx y=Yx x ->qbb o ev rec x ->qbb o ev rec y.
Proof. intros E(B&P);exact(conj(YsT o x y ev rec E B)(Yem x y ev E P)). Qed.
Lemma Yho {F}(o x y:state 64 F)ev rec:Yj y=Yj x ->qbb o ev rec x ->qbb o ev rec y.
Proof. intro E;exact(YqP o x y ev rec(f_equal(@Yx F)E)). Qed.
  Lemma Yfy7 {F}(s t o:state 64 F)ev rec:YH ev ->w2n rec+104<=w2n ev ->globals t=globals s -> (forall a,(w2n a<w2n ev \/w2n ev+280<=w2n a \/exists j,List.In j[8;16;24;32;40;88;136;232] /\a=(ev+n2w j)%w) ->memory t a=memory s a) ->qbb o ev rec s ->qbb o ev rec t.
Proof.
intros Fe Gap Gl Kp(Bx&Bf).
split;[exact(Yfxf s t o ev rec Fe Gap Gl Kp Bx)|].
apply(YjP s t ev);[rewrite Gl;reflexivity| |exact Bf].
intros i I;unfold Yl;apply Kp;right;right;exists i;split;[destruct I as[->|[->| ->]];cbn;tauto|reflexivity].
Qed.
  Lemma Yfy8 {F} root(start:state 64 F)ev rec site f args:mapped start ->YH ev ->YcN f=true ->YJ site f args ->YcR root start(fun x=>YjK x ev rec)site f args.
Proof.
intros M Fr Check Here x body ls rt o z Visit((Ex&Cur&Empty&Sx) &Gx)Enter Body Good;pose proof(path_mapped _ _ _ _ M Visit)as Mx.
pose proof Enter as(vs&_&L&_);rewrite(proj1 Mx)in L.
assert(Keys:forall key,List.In key Yd96 ->FLOOKUP(globals z)key=FLOOKUP(globals x)key).
{ intros key I;pose proof((proj1(forallb_forall _ _))effect_handler_keys key I)as A.
pose proof((proj1(forallb_forall _ _))A f(YCc f Check))as K.
exact(YbM key 7 f K vs body ls rt L(set_locals ls(dec_clock x))z o(proj1 Mx)Body). }
assert(Global:YF z ev/\FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) /\empty_word z).
{ split;[unfold YF;rewrite Keys by(left;reflexivity);exact Ex|split;[rewrite Keys by(right;left;reflexivity);exact Cur|destruct Empty as(w&Val);exists w;rewrite Keys by(right;right;left;reflexivity);exact Val]]. }
assert(Finish:Yhs z ev ->Yad z ev ->YjK z ev rec)by(intros St Buf;split;[unfold Ya9;tauto|exact Buf]).
unfold YcN in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
+apply Finish;[exact(Yd9Q x z f args body ls rt ev o Slot Mx Ex Sx Enter Body)|exact(YdcJ x z f args body ls rt ev o Slot Mx Ex Enter Body Gx)].
+apply bool_decide_spec in Pop;subst f.
assert(D:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Enter as(_vs&_&Look&_);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)D Look)as ->.
apply Finish;[exact(Yd9P(set_locals ls(dec_clock x))z ev o Mx Fr Ex Sx Body Good)|exact(YdcK(set_locals ls(dec_clock x))z ev o Mx Fr Ex Body Good(Yem x _ ev eq_refl Gx))].
+apply bool_decide_spec in Push;subst f;destruct(YFr x args body ls rt(proj1 Mx)Enter)as(-> &Width).
apply Finish;[exact(Yd9O(set_locals ls(dec_clock x))z ev o Mx Fr Ex Sx Width Body Good)|].
exact(YdcL(set_locals ls(dec_clock x))z ev o Mx Fr Ex Sx Width Body Good(Yem x _ ev eq_refl Gx)).
Qed.
Lemma YX5 {F} root(start o:state 64 F)ev rec site f args:mapped start ->YH ev ->w2n rec+104<=w2n ev ->YcN f=true ->YJ site f args ->YcR root start(qbb o ev rec)site f args.
Proof.
intros M Fe Gap Se Here x p ls rt r z At(Bx&Px)Enter Body Fl.
pose proof(Yli root start o ev rec site f args M Fe Gap Se Here x p ls rt r z At Bx Enter Body Fl)as Bz.
pose proof(Yfy8 root start ev rec site f args M Fe Se Here x p ls rt r z At(conj(proj1(proj1 Bx))Px)Enter Body Fl)as Pz.
exact(conj Bz(proj2 Pz)).
Qed.
  Lemma Yfy9 {F} root(start o:state 64 F)ev rec site args:mapped start ->YH ev ->w2n rec+104<=w2n ev ->YJ site(strlit "charge_state_gas")args ->YcR root start(qbb o ev rec)site(strlit "charge_state_gas")args.
Proof.
intros M Fe Gap Here x p ls rt r z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)charge_lookup Look)as ->.
pose proof Ix as((Sx&_) &_).
pose proof(proj1(proj1 Sx))as Ev.
pose proof(Yfxu(set_locals ls(dec_clock x))z ev _ YbOb r(proj1 Mx)Ev Fe(proj1 state_charge_writes_checked)(proj1(proj2 state_charge_writes_checked))(proj2(proj2 state_charge_writes_checked))charge_cw Body)as Kp.
exact(Yfy7 x z o ev rec Fe Gap(YfYJ(set_locals ls(dec_clock x))z r(proj1 Mx)Body)Kp Ix).
Qed.
  Lemma YfyA {F}(x z o:state 64 F)ev rec r:mapped x ->YH ev ->w2n rec+104<=w2n ev ->qbb o ev rec x ->evaluate(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)],x)=(r,z) ->YaX r ->qbb o ev rec z.
Proof.
intros Mx Fe Gap((Sx&Ox) &Bx)Run Flow.
pose proof(proj1 Sx)as(Ev&Cur& (empty&Empty) &_).
assert(Safe:@YEX F(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])).
{ assert(Ck:evm_error_free(evm_safe_callee 16)(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])=true)by(vm_compute;reflexivity).
exact(YBJ _(Yn9 16)(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])Ck). }
assert(NR:QaA.normal_or_return r).
{ destruct r as[[| | | |rv|tag ex|evt]|];cbn;auto;try contradiction Flow.
change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(Safe x z ex(proj1 Mx)Run). }
destruct(YbP _ _ x z r Run NR)as(vs&p&ls&sh&out&u&Args&Look&Body&_& ->).
cbn[extra.OPT_MMAP eval]in Args.
destruct(FLOOKUP(locals x)(strlit "empty"))as[ve|]eqn:Le;[|discriminate Args].
injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(Yh guestFn_set_retdata,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?entry)=_=>destruct(Y9C entry u ev empty out ltac:(unfold Ya;cbn[set_locals locals];vm_compute;reflexivity)Ev Empty Body)as(G&Keep)end.
split.
- apply(YfxZ x(set_locals(locals x)u)o ev rec Fe Gap G);[|exact(conj Sx Ox)].
intros a Away;apply Keep;intros i In;apply Away;cbn[Ykg List.In]in*;tauto.
- apply(YjP x(set_locals(locals x)u)ev);[change(FLOOKUP(globals u)(strlit "frame_mem_ptr")=FLOOKUP(globals x)(strlit "frame_mem_ptr"));rewrite G;reflexivity| |exact Bx].
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
intros i I;unfold Yl;change(memory u(ev+n2w i)%w=memory x(ev+n2w i)%w);apply Keep;intros j J E.
apply(f_equal(@w2n 64))in E;rewrite !Yq in E by(unfold Yn8 in I;cbn in J,I;change(dimword 64)with 18446744073709551616;intuition lia).
unfold Yn8 in I;cbn in J,I;intuition lia.
Qed.
  Lemma YfyB {F}(x z o:state 64 F)ev rec a e r:YwN[64;72;184]a e=true ->YH ev ->w2n rec+104<=w2n ev ->qbb o ev rec x ->evaluate(panLang.Store a e,x)=(r,z) ->YaX r ->qbb o ev rec z.
Proof.
intros Sq Fe Gap Ix Run Flow.
pose proof Ix as((Sx&_) &_);pose proof(proj1(proj1 Sx))as Ev.
pose proof Fe as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x a)as[[[dst]| |]|]eqn:A,(eval x e)as[v|]eqn:V;try(injection E as<- <-;cbn in Flow;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as<- <-;cbn in Flow;contradiction).
injection E as<- _.
destruct(YB8 _ _ _ x ev dst v Sq Ev A V)as(i&wv&In& -> & ->).
apply(Yfy7 x z o ev rec Fe Gap(proj2(Ybr _ _ _ _ Run)));[|exact Ix].
intros addr Aw;apply(proj2(proj2(YbT _ _ _ _ _ _ A V Run)));intro E0;subst addr.
destruct Aw as[Aw|[Aw|(j&J&E1)]]; [rewrite Off in Aw by(cbn in In;intuition lia);lia|rewrite Off in Aw by(cbn in In;intuition lia);cbn in In;intuition lia|apply(f_equal(@w2n 64))in E1;rewrite !Off in E1 by(cbn in In,J;intuition lia);cbn in In,J;intuition lia].
Qed.
  Definition gcw {F}(o:state 64 F)ev rec(q:panLang.prog 64)(s:state 64 F):=forall site f args,gc_wr f=true ->YJ site f args ->YcR q s(qbb o ev rec)site f args.
  Lemma YfyC {F}(s t o:state 64 F)ev rec stmt r:Yjk YfYb(effect_function gc_bnd 5)stmt=true ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->gcw o ev rec stmt s ->qbb o ev rec s ->evaluate(stmt,s)=(r,t) ->YaX r ->qbb o ev rec t.
Proof.
intros Check M Fr Gap W Qs Run Flow.
set(Q:=qbb o ev rec).
assert(Transfer:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)by(intros x y E _ _;exact(YqP o x y ev rec E)).
assert(Calls:forall site f args,gc_bnd f=true ->YJ site f args ->YcR stmt s Q site f args).
{ intros site f args B Here.
unfold gc_bnd in B;rewrite !Bool.orb_true_iff in B;destruct B as[[[[Se|Lt]|Cg]|Cr]|Wg].
- exact(YX5 stmt s o ev rec site f args M Fr Gap Se Here).
- apply bool_decide_spec in Lt;subst f.
assert(Al:arithmetic_reader 5(strlit "u256_lt")=true)by(vm_compute;reflexivity).
exact(reader_invocation stmt s Q(strlit "u256_lt")Al Transfer M site args Here).
- apply bool_decide_spec in Cg;subst f;exact(Yfy9 stmt s o ev rec site args M Fr Gap Here).
- apply bool_decide_spec in Cr;subst f;exact(Yfxw stmt s o ev rec site args M Fr Gap Here).
- exact(W site f args Wg Here). }
refine(YCA stmt s Q Transfer _(Yqm stmt s Q Transfer gc_bnd Calls M 5)M YfYb _ stmt Check s r t(reached_root _ _)Qs Run Flow).
intros q Sp x r0 z At Ix Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
unfold YfYb,YfYC in Sp;rewrite !Bool.orb_true_iff in Sp;destruct Sp as[[Rc|Sp]|Sp].
- apply YfYA in Rc;subst q.
exact(YfyA x z o ev rec r0 Mx Fr Gap Ix Body Fl).
- destruct q;try discriminate Sp.
assert(R0:r0=None).
{ pose proof Body as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x e)as[[[dst]| |]|],(eval x e0);try(injection E as<- <-;cbn in Fl;contradiction).
destruct(mem_stores _ _ _ _);try(injection E as<- <-;cbn in Fl;contradiction).
injection E as<- _;reflexivity. }
subst r0;destruct Ix as(Bx&Px).
split;[exact(Yfxa x z o ev rec _ _ Sp Fr Gap Bx Body)|exact(proj2(YfRO x z ev rec _ _ Sp Fr(conj(proj1(proj1 Bx))Px)Body))].
- destruct q;try discriminate Sp.
exact(YfyB x z o ev rec _ _ r0 Sp Fr Gap Ix Body Fl).
Qed.
  Lemma YfyD {F}(en u last o:state 64 F)ev rec c a b ret:Yjk YfYb(effect_function gc_bnd 5)a=true ->mapped u ->YH ev ->w2n rec+104<=w2n ev ->reached Yby en(Seq(If c a panLang.Skip)b)u ->(forall s,reached Yby en a s ->gcw o ev rec a s) ->qbb o ev rec u ->evaluate(Seq(If c a panLang.Skip)b,u)=(Some(panSem.Return ret),last) ->qbb o ev rec last \/exists m,evaluate(If c a panLang.Skip,u)=(None,m) /\qbb o ev rec m/\evaluate(b,m)=(Some(panSem.Return ret),last).
Proof.
intros Ck Mu Fe Gap Site Wa Iu Run.
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as SiteIf.
destruct(seq_split _ _ _ _ _ Run)as[(m&IfRun&Rest)|(_&IfRun)].
- right;exists m;split;[exact IfRun|split;[|exact Rest]].
pose proof IfRun as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u c)as[[[w]| |]|]eqn:G;try discriminate E.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in E,SiteB.
+exact(YfyC u m o ev rec a None Ck Mu Fe Gap(Wa u SiteB)Iu E Logic.I).
+rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as<-;exact Iu.
- left;pose proof IfRun as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u c)as[[[w]| |]|]eqn:G;try discriminate E.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in E,SiteB.
+exact(YfyC u last o ev rec a _ Ck Mu Fe Gap(Wa u SiteB)Iu E Logic.I).
+rewrite evaluate_eqn in E;cbn[evaluate_body]in E;discriminate E.
Qed.
Lemma YfyE {F}(en u last o:state 64 F)ev rec c a b ex:Yjk YfYb(effect_function gc_bnd 5)a=true ->mapped u ->YH ev ->w2n rec+104<=w2n ev ->reached Yby en(Seq(If c a panLang.Skip)b)u ->(forall s,reached Yby en a s ->gcw o ev rec a s) ->qbb o ev rec u ->evaluate(Seq(If c a panLang.Skip)b,u)=(Some(Exception(strlit "EvmErr")ex),last) ->qbb o ev rec last \/exists m,evaluate(If c a panLang.Skip,u)=(None,m) /\qbb o ev rec m/\evaluate(b,m)=(Some(Exception(strlit "EvmErr")ex),last).
Proof.
intros Ck Mu Fe Gap Site Wa Iu Run.
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as SiteIf.
destruct(seq_split _ _ _ _ _ Run)as[(m&IfRun&Rest)|(_&IfRun)].
- right;exists m;split;[exact IfRun|split;[|exact Rest]].
pose proof IfRun as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u c)as[[[w]| |]|]eqn:G;try discriminate E.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in E,SiteB.
+exact(YfyC u m o ev rec a None Ck Mu Fe Gap(Wa u SiteB)Iu E Logic.I).
+rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as<-;exact Iu.
- left;pose proof IfRun as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u c)as[[[w]| |]|]eqn:G;try discriminate E.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in E,SiteB.
+exact(YfyC u last o ev rec a _ Ck Mu Fe Gap(Wa u SiteB)Iu E eq_refl).
+rewrite evaluate_eqn in E;cbn[evaluate_body]in E;discriminate E.
Qed.
  Definition YfyF {F}(o:state 64 F)ev rec(en:state 64 F):=gcw o ev rec(before_mark gc_m1 Yby)en/\ (forall q s,reached Yby en q s ->gcw o ev rec q s) /\ (forall s,reached Yby en Ygg s ->gcw o ev rec(before_mark gc_m2 Ygg)s).
  Theorem YfyG {F}(en t o:state 64 F)ev rec ret:mapped en ->YH ev ->w2n rec+104<=w2n ev ->YfyF o ev rec en ->qbb o ev rec en ->evaluate(Yby,en)=(Some(panSem.Return ret),t) ->qbb o ev rec t \/exists u last,reached Yby en YcK u/\qbb o ev rec u/\ evaluate(YcK,u)=(Some(panSem.Return ret),last) /\Yj t=Yj last.
Proof.
intros M Fe Gap(W1&Wr&W2)Ien Run.
destruct gc_checked as(K1&K2&K3&K4).
destruct gc_cut1 as(C1&S1).
destruct(Yhh _ _ _ _ C1 _ _ _ _ _(reached_root Yby en)Run)as(u&last&Path&Site&_&Bind).
destruct(Ykq _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfS _ _ _ _ _ Path)as(pre&Exec&Data).
pose proof(YfyC en pre o ev rec _ None K1 M Fe Gap W1 Ien Exec Logic.I)as Ipre.
pose proof(YqP o pre u ev rec(eq_sym Data)Ipre)as Iu.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
rewrite S1 in Bind,Site.
destruct(YfyD en u last o ev rec _ _ _ _ K2 Mu Fe Gap Site(fun s R=>Wr _ s R)Iu Bind)as[Il|(m&IfRun&Im&Rest)].
{ left;exact(Yho o last t ev rec Exit Il). }
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ IfRun))as SiteR.
pose proof(path_mapped _ _ _ _ M SiteR)as Mm.
destruct gc_cut2 as(C2&S2).
destruct(Yhh _ _ _ _ C2 _ _ _ _ _ SiteR Rest)as(u2&last2&Path2&Site2&_&Bind2).
destruct(Ykq _ _ _ _ _ Path2 _ _ Bind2)as(z2&Back2&Exit2);rewrite Rest in Back2;injection Back2 as<-.
destruct(YfS _ _ _ _ _ Path2)as(pre2&Exec2&Data2).
pose proof(YfyC m pre2 o ev rec _ None K3 Mm Fe Gap(W2 m SiteR)Im Exec2 Logic.I)as Ipre2.
pose proof(YqP o pre2 u2 ev rec(eq_sym Data2)Ipre2)as Iu2.
pose proof(path_mapped _ _ _ _ M Site2)as Mu2.
rewrite S2 in Bind2,Site2.
assert(Ex:Yj t=Yj last2)by(rewrite Exit;exact Exit2).
destruct(YfyD en u2 last2 o ev rec _ _ _ _ K4 Mu2 Fe Gap Site2(fun s R=>Wr _ s R)Iu2 Bind2)as[Il|(m2&IfRun2&Im2&Rest2)].
{ left;exact(Yho o last2 t ev rec Ex Il). }
right;exists m2,last2;split;[exact(reached_child _ _ _ _ _ _ Site2(seq_right_run _ _ _ _ IfRun2))|split;[exact Im2|split;[exact Rest2|exact Ex]]].
Qed.
  Theorem YfyH {F}(en t o:state 64 F)ev rec ex:mapped en ->YH ev ->w2n rec+104<=w2n ev ->YfyF o ev rec en ->qbb o ev rec en ->evaluate(Yby,en)=(Some(Exception(strlit "EvmErr")ex),t) ->qbb o ev rec t \/exists u last,reached Yby en YcK u/\qbb o ev rec u/\ evaluate(YcK,u)=(Some(Exception(strlit "EvmErr")ex),last) /\Yj t=Yj last.
Proof.
intros M Fe Gap(W1&Wr&W2)Ien Run.
destruct gc_checked as(K1&K2&K3&K4).
destruct gc_cut1 as(C1&S1).
destruct(YDG _ _ _ C1 Yby en en t _ ex(reached_root Yby en)Run)as[Pre|(u&last&Path&Site&Bind)].
{ left;exact(YfyC en t o ev rec _ _ K1 M Fe Gap W1 Ien Pre eq_refl). }
destruct(Ykq _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfS _ _ _ _ _ Path)as(pre&Exec&Data).
pose proof(YfyC en pre o ev rec _ None K1 M Fe Gap W1 Ien Exec Logic.I)as Ipre.
pose proof(YqP o pre u ev rec(eq_sym Data)Ipre)as Iu.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
rewrite S1 in Bind,Site.
destruct(YfyE en u last o ev rec _ _ _ _ K2 Mu Fe Gap Site(fun s R=>Wr _ s R)Iu Bind)as[Il|(m&IfRun&Im&Rest)].
{ left;exact(Yho o last t ev rec Exit Il). }
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ IfRun))as SiteR.
pose proof(path_mapped _ _ _ _ M SiteR)as Mm.
destruct gc_cut2 as(C2&S2).
destruct(YDG _ _ _ C2 Yby en m last _ ex SiteR Rest)as[Pre2|(u2&last2&Path2&Site2&Bind2)].
{ left;exact(Yho o last t ev rec Exit(YfyC m last o ev rec _ _ K3 Mm Fe Gap(W2 m SiteR)Im Pre2 eq_refl)). }
destruct(Ykq _ _ _ _ _ Path2 _ _ Bind2)as(z2&Back2&Exit2);rewrite Rest in Back2;injection Back2 as<-.
destruct(YfS _ _ _ _ _ Path2)as(pre2&Exec2&Data2).
pose proof(YfyC m pre2 o ev rec _ None K3 Mm Fe Gap(W2 m SiteR)Im Exec2 Logic.I)as Ipre2.
pose proof(YqP o pre2 u2 ev rec(eq_sym Data2)Ipre2)as Iu2.
pose proof(path_mapped _ _ _ _ M Site2)as Mu2.
rewrite S2 in Bind2,Site2.
assert(Ex:Yj t=Yj last2)by(rewrite Exit;exact Exit2).
destruct(YfyE en u2 last2 o ev rec _ _ _ _ K4 Mu2 Fe Gap Site2(fun s R=>Wr _ s R)Iu2 Bind2)as[Il|(m2&IfRun2&Im2&Rest2)].
{ left;exact(Yho o last2 t ev rec Ex Il). }
right;exists m2,last2;split;[exact(reached_child _ _ _ _ _ _ Site2(seq_right_run _ _ _ _ IfRun2))|split;[exact Im2|split;[exact Rest2|exact Ex]]].
Qed.
  Theorem YfyI {F}(start e y o:state 64 F)ev rec r:panSem.code start=Yi ->reached QG.entry_call start(Yh guestFn_op_create)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev -> (forall site f args,(Ydz Yh4 f||bool_decide(f=strlit "get_account"))=true ->f<>strlit "extend_memory" ->YJ site f args ->YcR(before_mark YjM(Yh guestFn_op_create))e(rjbL o ev rec)site f args) -> (forall site f args,YfYY f=true ->YJ site f args ->YcR(before_mark YjM(Yh guestFn_op_create))e(rjbL o ev rec)site f args) ->rjbL o ev rec e ->evaluate(before_mark YjM(Yh guestFn_op_create),e)=(r,y) ->YaX r ->rjbL o ev rec y.
Proof.
intros Cs Root M Fe Gap Writers Fresh Ie Run Flow.
set(Q:=rjbL o ev rec).
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)by(intros x z E _ _;exact(rjbL_data o x z ev rec E)).
assert(Check:Yjk Yns(effect_function YfYZ 5)(before_mark YjM(Yh guestFn_op_create))=true)by exact create_prefix_checked.
refine(YCA _ e Q T _(Yqm _ _ Q T YfYZ _ M 5)M Yns _ _ Check e r y(reached_root _ _)Ie Run Flow).
- intros site f args B Here x p ls rt r0 z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as((Sx&Ox) &Bf&Ba).
pose proof(proj1(proj1 Sx))as Ev.
unfold YfYZ in B;rewrite !orb_true_iff in B;destruct B as[[B|Cr]|Cw].
3:exact(Fresh site f args Cw Here x p ls rt r0 z At Ix Enter Body Fl).
2:{ assert(Ar:arithmetic_reader 5 f=true)by(unfold YfYX in Cr;rewrite !orb_true_iff in Cr;destruct Cr as[[C|C]|C];apply bool_decide_spec in C;subst f;vm_compute;reflexivity).
exact(reader_invocation _ e Q f Ar T M site args Here x p ls rt r0 z At Ix Enter Body Fl). }
unfold cc_bnd,YsO in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[[[[Rd|Chg]|Cost]|Pop]|Mask]|Wr]|Zr]|Lt]|Ga].
+assert(Ar:arithmetic_reader 5 f=true).
{ unfold YJw in Rd;apply Ync in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ e Q f Ar T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+apply bool_decide_spec in Chg;subst f.
pose proof(Yli _ e o ev rec site(strlit "charge_gas")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(YwD _ e ev rec M Fe site(strlit "charge_gas")args(or_intror(or_introl eq_refl))Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
exact(conj Bz0(conj Bz Az)).
+apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs&_&Found&_).
destruct r0 as[[| | | |rv|tag ex|evt]|];try contradiction.
*assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some( [(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])], (Yh guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(YTU(set_locals ls(dec_clock x))z ev(load_table(memory x)ev 32)rv(proj1 Mx)Ev(Ybx _ _ _)Body)as(Mf&Gf).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B0&_).
apply(T x z);[unfold Yx;rewrite Mf,Gf;reflexivity|exact D|exact B0|exact Ix].
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjH(p,set_locals ls(dec_clock x))(proj1 Mx)(YsZ x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
+apply bool_decide_spec in Pop;subst f.
pose proof(Yli _ e o ev rec site(strlit "stack_pop")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(YwD _ e ev rec M Fe site(strlit "stack_pop")args(or_introl eq_refl)Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
exact(conj Bz0(conj Bz Az)).
+apply bool_decide_spec in Mask;subst f.
pose proof Enter as(vs&_&Found&_).
assert(Lg:=Found);rewrite(proj1 Mx)in Lg.
destruct r0 as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Yn9 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
pose proof Fe as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(Yxy(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev ltac:(lia)Body)as(Gl&Mem).
apply(rjbL_write x z o ev rec Fe Gap Gl);[|exact Ix].
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
intros a[A|[A|(j&J& ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia].
+destruct(classic(f=strlit "extend_memory"))as[->|Ne];[|exact(Writers site f args ltac:(rewrite Wr;reflexivity)Ne Here x p ls rt r0 z At Ix Enter Body Fl)].
destruct(Yg4 YjM _ _ _ _ _ _ _ _ Root At Here)as(site' &Root' &Here').
exact(YHO start x z o site' ev rec args p ls rt r0 Cs Root' Here' Mx Fe Gap Ix Enter Body Fl).
+apply bool_decide_spec in Zr;subst f.
assert(Az:arithmetic_reader 5(strlit "u256_is_zero")=true)by(vm_compute;reflexivity).
exact(reader_invocation _ e Q(strlit "u256_is_zero")Az T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+apply bool_decide_spec in Lt;subst f.
assert(Al:arithmetic_reader 5(strlit "u256_lt")=true)by(vm_compute;reflexivity).
exact(reader_invocation _ e Q(strlit "u256_lt")Al T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+apply bool_decide_spec in Ga;subst f.
assert(Wg:(Ydz Yh4(strlit "get_account") ||bool_decide(strlit "get_account"=strlit "get_account"))=true)by(rewrite Bool.orb_true_iff;right;apply bool_decide_spec;reflexivity).
exact(Writers site(strlit "get_account")args Wg ltac:(discriminate)Here x p ls rt r0 z At Ix Enter Body Fl).
- intros q Sp x r0 z At Ix Body Fl;destruct q;try discriminate Sp.
exact(Yfxg x z o ev rec _ _ r0 Sp Fe Gap Ix Body Fl).
Qed.
  Theorem YfyJ {F}(start e t:state 64 F)ev rec ret:panSem.code start=Yi ->reached QG.entry_call start(Yh guestFn_op_create)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev -> (forall site f args,(Ydz Yh4 f||bool_decide(f=strlit "get_account"))=true ->f<>strlit "extend_memory" ->YJ site f args ->YcR(before_mark YjM(Yh guestFn_op_create))e(rjbL e ev rec)site f args) -> (forall site f args,YfYY f=true ->YJ site f args ->YcR(before_mark YjM(Yh guestFn_op_create))e(rjbL e ev rec)site f args) -> (forall en,reached(Yh guestFn_op_create)e Yby en ->YfyF e ev rec en) ->YaE e ev rec ->Yad e ev ->YZ e ->evaluate(Yh guestFn_op_create,e)=(Some(panSem.Return ret),t) ->qbb e ev rec t \/ (exists u2 last2,reached(Yh guestFn_op_create)e YcK u2/\qbb e ev rec u2/\ evaluate(YcK,u2)=(Some(panSem.Return(ValWord(n2w 1))),last2) /\Yj t=Yj last2).
Proof.
intros Cs Root M Fe Gap Writers Fresh WG Sx Bf Ba Run.
assert(Ie:rjbL e ev rec e)by(split;[exact(conj Sx(fun a _=>eq_refl))|exact(conj Bf Ba)]).
destruct(Yhh _ _ _ _ create_cut _ _ _ _ _(reached_root _ e)Run)as(u&last&Path&Site&_&Bind).
destruct(Ykq _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfS _ _ _ _ _ Path)as(pre&Exec&Data).
pose proof(YfyI start e pre e ev rec None Cs Root M Fe Gap Writers Fresh Ie Exec Logic.I)as Ipre.
pose proof(rjbL_data e pre u ev rec(eq_sym Data)Ipre)as Iu.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
destruct(dcall_ret _ _ _ _ _ _ _ _ Bind)as(b&ls&rt&z0&v&w' &En&Body&Sh1&Sh2&TailRun&SFw).
pose proof(YfYe u b ls rt(proj1 Mu)En)as ->.
set(en:=set_locals ls(dec_clock u))in*.
pose proof(reached_child _ _ _ _ _ _ Site(bound_run _ _ _ _ _ u _ _ _ En))as SiteG.
pose proof(path_mapped _ _ _ _ M SiteG)as Men.
assert(Ien:qbb e ev rec en)by exact(YqP e u en ev rec eq_refl(conj(proj1 Iu)(proj1(proj2 Iu)))).
assert(SFt:Yj t=Yj w')by(rewrite Exit;exact SFw).
destruct(YfyG en z0 e ev rec v Men Fe Gap(WG en SiteG)Ien Body)as[Iz|(u2&last2&At2&Iu2&Rest&SF2)].
- left.
set(post:=set_var(strlit "started")v(set_locals(locals u)z0))in*.
assert(Ip:qbb e ev rec post)by exact(Yho e z0 post ev rec(frame_set_var z0 _ v _)Iz).
assert(Mp:mapped post)by exact(path_mapped _ _ _ _ M(reached_child _ _ _ _ _ _ Site(continuation_run _ _ _ _ _ u _ _ _ _ _ En Body Sh1 Sh2))).
destruct Ip as(Bp&Pp).
pose proof(YOV post w' e ev rec QGj.after_started 1 _ started_tail_checked Mp Fe Gap Bp TailRun Logic.I)as Bw.
pose proof(Ytd QGj.after_started post w' ev rec 1 _ started_tail_checked Mp Fe(conj(proj1(proj1 Bp))Pp)TailRun Logic.I)as Pw.
exact(Yho e w' t ev rec SFt(conj Bw(proj2 Pw))).
- right.
pose proof(Yfy6 u2 last2 v Rest)as ->.
assert(Hs:Ya(set_var(strlit "started")(ValWord(n2w 1))(set_locals(locals u)z0))(strlit "started")(n2w 1))by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(QGj.started_skip _ _ ret Hs TailRun)as Lw.
exists u2,last2;split;[exact(reached_trans _ _ _ _ _ _ SiteG At2)|split;[exact Iu2|split;[exact Rest|rewrite SFt,Lw;exact SF2]]].
Qed.
  Theorem YfyK {F}(start e t:state 64 F)ev rec ex:panSem.code start=Yi ->reached QG.entry_call start(Yh guestFn_op_create)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev -> (forall site f args,(Ydz Yh4 f||bool_decide(f=strlit "get_account"))=true ->f<>strlit "extend_memory" ->YJ site f args ->YcR(before_mark YjM(Yh guestFn_op_create))e(rjbL e ev rec)site f args) -> (forall site f args,YfYY f=true ->YJ site f args ->YcR(before_mark YjM(Yh guestFn_op_create))e(rjbL e ev rec)site f args) -> (forall en,reached(Yh guestFn_op_create)e Yby en ->YfyF e ev rec en) ->YaE e ev rec ->Yad e ev ->YZ e -> (forall u2 last2 exn,reached(Yh guestFn_op_create)e YcK u2 ->qbb e ev rec u2 ->evaluate(YcK,u2)=(Some(Exception(strlit "EvmErr")exn),last2) ->qbb e ev rec last2) ->evaluate(Yh guestFn_op_create,e)=(Some(Exception(strlit "EvmErr")ex),t) ->qbb e ev rec t.
Proof.
intros Cs Root M Fe Gap Writers Fresh WG Sx Bf Ba CX Run.
assert(Ie:rjbL e ev rec e)by(split;[exact(conj Sx(fun a _=>eq_refl))|exact(conj Bf Ba)]).
destruct(YDG _ _ _ create_cut _ _ _ _ _ _(reached_root _ e)Run)as[Early|(u&last&Path&Site&Bind)].
{ destruct(YfyI start e t e ev rec _ Cs Root M Fe Gap Writers Fresh Ie Early eq_refl)as(Bt&Pt&_);exact(conj Bt Pt). }
destruct(Ykq _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfS _ _ _ _ _ Path)as(pre&Exec&Data).
pose proof(YfyI start e pre e ev rec None Cs Root M Fe Gap Writers Fresh Ie Exec Logic.I)as Ipre.
pose proof(rjbL_data e pre u ev rec(eq_sym Data)Ipre)as Iu.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
destruct(YfYd _ _ _ _ _ _ _ _ _ Bind)as(b&ls&rt&z0&En&Cases).
pose proof(YfYe u b ls rt(proj1 Mu)En)as ->.
set(en:=set_locals ls(dec_clock u))in*.
pose proof(reached_child _ _ _ _ _ _ Site(bound_run _ _ _ _ _ u _ _ _ En))as SiteG.
pose proof(path_mapped _ _ _ _ M SiteG)as Men.
assert(Ien:qbb e ev rec en)by exact(YqP e u en ev rec eq_refl(conj(proj1 Iu)(proj1(proj2 Iu)))).
destruct Cases as[(Body&SFw)|(v&w' &Body&Sh1&Sh2&TailRun&SFw)].
- assert(SFt:Yj t=Yj z0)by(rewrite Exit;exact SFw).
destruct(YfyH en z0 e ev rec ex Men Fe Gap(WG en SiteG)Ien Body)as[Iz|(u2&last2&At2&Iu2&Rest&SF2)].
+exact(Yho e z0 t ev rec SFt Iz).
+assert(SF3:Yj t=Yj last2)by(rewrite SFt;exact SF2).
exact(Yho e last2 t ev rec SF3(CX u2 last2 ex(reached_trans _ _ _ _ _ _ SiteG At2)Iu2 Rest)).
- assert(SFt:Yj t=Yj w')by(rewrite Exit;exact SFw).
destruct(YfyG en z0 e ev rec v Men Fe Gap(WG en SiteG)Ien Body)as[Iz|(u2&last2&At2&Iu2&Rest&SF2)].
+set(post:=set_var(strlit "started")v(set_locals(locals u)z0))in*.
assert(Ip:qbb e ev rec post)by exact(Yho e z0 post ev rec(frame_set_var z0 _ v _)Iz).
assert(Mp:mapped post)by exact(path_mapped _ _ _ _ M(reached_child _ _ _ _ _ _ Site(continuation_run _ _ _ _ _ u _ _ _ _ _ En Body Sh1 Sh2))).
destruct Ip as(Bp&Pp).
pose proof(YOV post w' e ev rec QGj.after_started 1 _ started_tail_checked Mp Fe Gap Bp TailRun eq_refl)as Bw.
pose proof(Ytd QGj.after_started post w' ev rec 1 _ started_tail_checked Mp Fe(conj(proj1(proj1 Bp))Pp)TailRun eq_refl)as Pw.
exact(Yho e w' t ev rec SFt(conj Bw(proj2 Pw))).
+pose proof(Yfy6 u2 last2 v Rest)as ->.
assert(Hs:Ya(set_var(strlit "started")(ValWord(n2w 1))(set_locals(locals u)z0))(strlit "started")(n2w 1))by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Y2x _ _ _ Hs TailRun)as(v' &Bad);discriminate Bad.
Qed.
End Qs4.
Module QbOQ.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qap Qab QdH QZ.
Import asm.
Import QmZ QaP Qf0 QpE QJ.
Import alignment.
Import Qbe Qap QZ Qa7 Qaa QN QT QnC.
Import Parameters SourceSemantics.
Import QaZ Qab Q4b QP5.
Import SourceAllocation.
Import QE1 Qbu Qa2.
Import QT QN Qbc QaQ Qap Qaa QZ QeG QaH FrameIterationWork QJ Qab.
Import Parameters.
Import QZ QEx Qa2.
Import Qbu.
Import Qby.
Import Qbe Qa7.
Import QV0 Qkh.
Import ProtectedGlobal.
Import Qg2 QdU QBh.
Import Qmv Qe0 Qjy SiteTracker QmM Qgp Qvj Qqb.
Import Qaa QbD Ql5 QwK.
Import SourceSemantics.
Import Qab.
Import QbD SiteTracker.
Import QT QN QZ Qap Qpy QaZ QaM Qaa QJ.
Import MessageFields.
Import QdU Qkh Qa7 QEx QwK Qkz QPT Qj5 QaP Qa3 QR7 Qbe.
Import FrameIterationWork QmM.
Import QBh Qbu Qgp Qa2 Qvj Qbp.
Import SourceSemantics Parameters.
Import Qat Qa9 Qwz QiK Qil QjF.
Import QmM Qfp Qgp QbCW Q1E QfW Ql5 QXc.
Import SiteTracker.
Import Qvj QaQ Qa7.
Import Qaa.
Import MessageFields.
Import QbF.
Import QE1 Q4b Qbu QmD QQi QbD.
Import QaM Qe0 Q0m.
Import QbFQ.
Import QN QT QJ QPP QQh Qow Quj QbX QZ QCu Qcs QtL QVW Qa3 Qab.
Import Qkz.
Import FrameIterationWork Qbc.
Import Qa9G Qa2 Qap QF7.
Import ProtectedGlobal Qa3C.
Import QBh.
Local Opaque Yi guestAst evaluate dispatcher.
Import QFc QmM QdU QbD Qvj.
Open Scope N_scope.
  Lemma YDV {F}(origin s t:state 64 F)ev rec:YH ev ->w2n rec+104<=w2n ev -> (forall k,List.In k frame_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->(forall addr,w2n rec<=w2n addr ->memory t addr=memory s addr) ->YdX origin s ev rec ->Yad s ev ->YdX origin t ev rec/\Yad t ev.
Proof.
intros Fr Gap Gk Mem(Sx&Ob)Buf.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
split;[split|].
- exact(YKu s t ev rec Fr Gap Gk Mem Sx).
- intros a A;rewrite Mem;[exact(Ob a A)|].
destruct A as([(off&L& ->)|Hi] &_);[rewrite Yq by(pose proof(w2n_lt ev);change(dimword 64)with 18446744073709551616;lia);lia|lia].
- apply(YjP s t ev);[apply Gk;cbn;tauto| |exact Buf].
intros i I;unfold Yn8 in I;unfold Yl;apply Mem;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QbOQ.
Module Qsl.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qap Qab QdH QZ.
Import asm.
Import QmZ QQ QaP Qf0 QpE QJ.
Import alignment.
Import Qae Qad Qbe QU Qap QZ Qa7 QN QT QnC QQ.
Import Parameters SourceSemantics.
Import QQ Qab Q4b Qac QP5.
Import SourceAllocation.
Import QE1 Qbu Qa2.
Import QT QN QU Qa4 Qbc QaQ Qap QZ QeG QaH QaF FrameIterationWork QJ Qab.
Import Parameters.
Import Qby QZ Qak Qaq QaF QEx Qa2.
Import Qbr Qc9 Qbu Qae QaJ QV0 Qkh.
Import ProtectedGlobal.
Import Qg2 QBh.
Import Qa4 Qad Qmv Qe0 QbK QQ Qjy SiteTracker Qgp Qvj Qqb.
Import Qac Ql5 QwK.
Import SourceSemantics.
Import QaF Qgp Qab Qbv Qa4 Qbr Qco QaB.
Import Qli Qmx QbK Qbe SiteTracker.
Import QaM.
Import Qpy Qbl.
Import QaM Qe0 Q0m.
Import QmZ QkO Qat Qa9 QcU.
Import QEx QPT Qj5 Qai Qbp QaP Qah.
Import QaQ Qa7 Qco.
Import MessageFields.
Import QbF Qwz QiK Qil QjF Qac.
Import QE1 Q4b Qad Qkh QR7 QwK Qbv Qvj Qbe Qae Qgp QBh Qbu QmD QQi QbK.
Import Qmx.
Import QN QT QJ QU QPP QG QQh Qow Qaq Quj QbX QZ Qak QCu QQ Qcs QtL QVW Qa3 Qab.
Import Qkz.
Import FrameIterationWork Qbc QaF.
Import Qa9G Qa2 Qc9 Qbr Qap Qjf QF7.
Import Qa4 ProtectedGlobal Qa3C.
Import QbFQ QaB Qj7.
Import Base.
Import Qbl QaM QbM QSF.
Import Qj7 QN QT QJ QG QQ QaT Qae Qad Qab QU QZ QiP QhA Qbj QaB QaX Qak Qac QbX Qbe QaJ Qhl Qat.
Import Qa9 QcU Qas.
Import words alignment.
Import panSem.
Import QaJ Qat QaT Qae Qad.
Import SourceSemantics Parameters.
Import Qai.
Import QN QT QJ QaM Qdc ProtectedGlobal.
Import QQ QaX Qae Qad Qaq Qah QaT QG QZ QU Qac Qak QhI QaB Qbl QbY Qab Qat QfS Qa9 QaJ Qby.
Import Ast HostMemory.
Import Qah QG Qak QMs QaM Qbl QKr QbK Qae2.
Import QaB QU QQ Qnz Qac QJ Qab Qhl.
Import Qbv.
Import Qaq Qbj Qap.
Import QN QT QnC QZ QaJ Qat Qa9 QaT Qae Qad QcU Q6t Qby.
Import extra.
Import QaQ QiF Qef Qnj Qai Qha QgV Qkb QiP Qbj QaT QZ Qbl Qac QaYQ.
Import Qby.
Import QaJ QN QT Qad Qae Qak QaB QG QQ QbK QJ QaM Qab QU QbA9 QbF.
Import option.
Import Qa4 ProtectedGlobal QaH.
Import Qad QN QU QQ QT QJ.
Import alist.
Import panProps.
Import QgM Qa4 QaM Qwt.
Import Qaq Qae Qdc Qlc QV0 Qby Qad Qmv Qe0 Qqb.
Import Qbp Qai QG QbFQ QbF Qak Qbc QaF QoL Qa3 QbCW Q1E QfW Ql5 QXc.
Import SiteTracker Qab.
Import Qbl QBh QFc.
Import Qah QPT QbK.
Import ProtectedGlobal.
Import Qmx.
Import FrameIterationWork QeG.
Import Qdx Qkh Qfp QwK QN QT QU QZ Qap QQ Qbv Qa7 Qgp Qvj Qbe Qa2 Qarr QJ Qac Qco Qbr Qjf Qc9.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qgr QmN.
Import QG QZ Qgk QaH Qa3 QaP Qab QaB Qak.
Import QaF Qac FrameIterationWork Qbc.
Import Qbp QaX Qcs Qef Qai.
Import Q1E Qah QbCq QbCu QbCt QfW QbK Qaq QbCW QbCl.
Import Qa4 ProtectedGlobal.
Import QT QN QJ Qap QU QQ QbD0 Qqf QbD6 Qjy Qbr Qc9 Qco Qjf Qarr Qbv Qee.
Import Qe0 SiteTracker.
Import Qr7 QbDl Qqb QBh Qbu QaJ Qbe.
Import list.
Import QbDp QXc QbK Qbu QBh QdH QoT.
Import QmZ.
Import Qjf QkO Qf0.
Import QIY.
Import Q4G QT QN QU QZ QQ Qa7 Qap.
Import ProtectedGlobal Qa4 Qab.
Import QP5 QE1.
Import ffi.
Import QAw QeG Qww.
Import QP5 QnC.
Import QiN.
Import QE1 QtL.
Import Qby QiF Qbe QgI.
Import QaQ QP6 QYL Qadc QwK Qgp QbCT Qmx.
Import QbDO QbCW Qfp Qkh Qbu QkM.
Import QfF Qg2 Qil QiK Qar5.
Import QiB Qdx QjF QBh Qj5 Qdc Qak QaX Qac QhI QbY QfS Qa9 Qjf Qc9 Qa2 Qpy Qco Qa4 QMs.
Import QbK QKr.
Import Q1c.
Import QaH QaF FrameIterationWork.
Import QaP Qa3 QK4 QCO.
Import QT QU QkO QbX Qbc QtK QmZ.
Import MessageFields.
Import QIY QQ.
Import QZ Qab Qae.
Import Qah QG Qbr Qa7 Qai Qbp Qad QoL Qkc Qat Qbj QaB QCk QR6 QFc Qvj.
Import QaJ Qhl ProtectedGlobal.
Import QcU Qbv QaT Q8O QJ QaM Qbl QN Qaq Qap QgV Qs4 QOS QbOQ Qjr QoG Qli QbF.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Lemma YXd {F}(x z:state 64 F)r:panSem.code x=Yi ->evaluate(Yh guestFn_htab_set,x)=(r,z) ->forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k.
Proof.
intros C Run k I;cbn[frame_keys map List.In]in I.
repeat destruct I as[<-|I];try match goal with|- FLOOKUP _ ?k=_=>exact(YbU k _(YbM k 7)(Yh guestFn_htab_set)ltac:(vm_compute;reflexivity)x z r C Run)end.
all:contradiction.
Qed.
  Theorem YfyL {F}(s t o:state 64 F)ev rec r hp addr ret:YH ev ->w2n rec+104<=w2n ev ->w2n Yy<=w2n rec ->mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Yl s ev 168=Word(Yo r) ->YaT s hp r ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "addr")addr ->qbb o ev rec s ->evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->qbb o ev rec t.
Proof.
intros Fr Gap HL M Ev S168 Row Hp Lim Addr(Bs&Ps)Run.
set(tab:=Yo r)in*.
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(Ycr s ev 168 M Fr);[lia|reflexivity]).
assert(Slot:Yl s ev 168=Word(load_table(memory s)ev 168))by apply Ybx.
assert(Tab:load_table(memory s)ev 168=tab)by(rewrite S168 in Slot;injection Slot as E;exact(eq_sym E)).
change(evaluate(Seq warm_mark(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(YaG warm_mark _ s t ret eq_refl Run)as(mid&Write&End).
assert(EndFrame:Yj t=Yj mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
destruct(Ydh s mid None _ _ Write)as(pc&l0&rt&rv&fin& (vals&Read&L&_) &SetCall&Inner&_).
change(extra.OPT_MMAP(eval s)[Yhb 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(Yfl s ev 168(load_table(memory s)ev 168)Ev D(Ybx s ev 168))in Read.
rewrite Tab in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fs:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Men:mapped en)by exact M.
pose proof(YeXG en fin hp r addr(n2w 1)rv(Yh6 s en hp r eq_refl eq_refl eq_refl Row)Hp Lim Men eq_refl eq_refl eq_refl SetCall)as High.
pose proof(YXd en fin _(proj1 Men)SetCall)as G.
assert(FrT:Yj t=Yj fin)by(now rewrite EndFrame,Inner).
destruct(YDV o s fin ev rec Fr Gap G(fun a A=>High a ltac:(lia))Bs Ps)as(Bf&Pf).
exact(Yho o fin t ev rec FrT(conj Bf Pf)).
Qed.
  Theorem YfyM input ctxt s0 k(en z o:state 64 HostMemory.HostMemory)ev rec ret sp lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_get_account)en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_get_account,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->YH ev ->w2n rec+104<=w2n ev ->Yak en bs pl rows n bo arr tx log builder msg fence first ->forall key,account_key_phase true en tx key ->Ya en(strlit "addr")key ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->w2n sp<=w2n rec ->qbb o ev rec en ->qbb o ev rec z.
Proof.
intros D start At U P Run Low Fe Gap RM key Kp Ka Sp SpLo SpRec(Bs&Ps).
assert(C0:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Men.
assert(High:forall a,w2n rec<=w2n a ->memory z a=memory en a)by(intros a A;exact(Y7G input ctxt s0 k en z ret a sp lower bs pl rows n bo arr tx log builder msg fence first D At RM key Kp Ka Sp ltac:(lia)ltac:(lia)U P Run Low)).
assert(Gk:forall k0,List.In k0 frame_keys ->FLOOKUP(globals z)k0=FLOOKUP(globals en)k0).
{ intros k0 Ik;cbn[frame_keys List.map List.In]in Ik.
destruct Ik as[<-|[<-|[<-|[<-|[<-|[]]]]]].
+exact(Yua en z _(proj1 Men)Run _(or_introl eq_refl)).
+exact(Yua en z _(proj1 Men)Run _(or_intror(or_introl eq_refl))).
+exact(Yua en z _(proj1 Men)Run _(or_intror(or_intror(or_introl eq_refl)))).
+exact(Yua en z _(proj1 Men)Run _(or_intror(or_intror(or_intror eq_refl)))).
+pose proof(YK9 en z sp ret Men Sp Run)as Sz;transitivity(Some(ValWord sp));[exact Sz|symmetry;exact Sp]. }
exact(YDV o en z ev rec Fe Gap Gk High Bs Ps).
Qed.
Lemma Y2F {F}(s t:state 64 F)ex:panSem.code s=Yi ->evaluate(Yh guestFn_warm_address,s)=(Some(Exception(strlit "EvmErr")ex),t) ->False.
Proof.
intros C Run.
assert(Ck:evm_error_free(evm_safe_callee 16)(Yh guestFn_warm_address)=true)by(vm_compute;reflexivity).
exact(YBJ _(Yn9 16)_ Ck s t ex C Run).
Qed.
  Definition Y9b {F}(rec:word 64)(x:state 64 F):=exists ev r hp addr,FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) /\Yl x ev 168=Word(Yo r) /\ YaT x hp r/\Yn x hp/\w2n hp<=w2n Yy/\Ya x(strlit "addr")addr/\w2n Yy<=w2n rec.
  Lemma YfyN {F} root(start o:state 64 F)ev rec site args:mapped start ->YH ev ->w2n rec+104<=w2n ev ->YJ site(strlit "warm_address")args -> (forall x p ls rt,reached root start site x ->QJ.entry_call x(strlit "warm_address")args p ls rt ->Y9b rec(set_locals ls(dec_clock x))) ->YcR root start(qbb o ev rec)site(strlit "warm_address")args.
Proof.
intros M Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
destruct(Seeds x _ ls rt At Enter)as(ev' &r0&hp&addr&Ev' &S168&Row&Hp&Lim&Addr&HL).
pose proof Ix as((Sx&_) &_).
assert(Ev:FLOOKUP(globals(set_locals ls(dec_clock x)))(strlit "ev")=Some(ValWord ev))by exact(proj1(proj1 Sx)).
rewrite Ev in Ev';injection Ev' as<-.
assert(Ien:qbb o ev rec(set_locals ls(dec_clock x)))by exact(YqP o x _ ev rec eq_refl Ix).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(YfyL(set_locals ls(dec_clock x))z o ev rec r0 hp addr rv Fe Gap HL Mx Ev S168 Row Hp Lim Addr Ien Body).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Y2F(set_locals ls(dec_clock x))z ex(proj1 Mx)Body).
Qed.
    Definition ga_rt(en:state 64 HostMemory.HostMemory):=exists bs pl rows n bo arr tx log builder msg fence first key,Yak en bs pl rows n bo arr tx log builder msg fence first/\account_key_phase true en tx key/\Ya en(strlit "addr")key.
  Lemma YfyO input ctxt s0 k lower root(start' o:state 64 HostMemory.HostMemory)ev rec site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->mapped start' ->YH ev ->w2n rec+104<=w2n ev ->YJ site(strlit "get_account")args -> (forall x p ls rt r z,reached root start' site x ->QJ.entry_call x(strlit "get_account")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->reached QG.entry_call start(Yh guestFn_get_account)(set_locals ls(dec_clock x)) /\lower<=clock z/\ ga_rt(set_locals ls(dec_clock x))) ->YcR root start'(qbb o ev rec)site(strlit "get_account")args.
Proof.
intros D start U P M Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.
destruct(Seeds x _ ls rt r z At Enter Body)as(Re&Low& (bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&key&RM&Kp&Ka)).
assert(Ien:qbb o ev rec(set_locals ls(dec_clock x)))by exact(YqP o x _ ev rec eq_refl Ix).
destruct(Yft _ ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(YfyM input ctxt s0 k(set_locals ls(dec_clock x))z o ev rec rv sp lower bs pl rows n bo arr tx log builder msg fence first D Re U P Body Low Fe Gap RM key Kp Ka Spen SpLo SpRec Ien).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:YpA(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(Yip(strlit "get_account")Dn _ _ _ _ Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body).
Qed.
  Lemma YLW {F}(x:state 64 F)site f args p ls rt:YJ site f args ->QJ.entry_call x f args p ls rt ->child_run site x p(set_locals ls(dec_clock x)).
Proof.
intros Here Enter.
destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];first[eapply(called_run _ _ _ _ _ ls rt)|eapply(bound_run _ _ _ _ _ _ _ ls rt)];exact Enter.
Qed.
  Lemma Ysk {F}(a u e x z:state 64 F)mark body site f args p ls rt r lower:reached Yz a body e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->reached(before_mark mark body)e site x ->YJ site f args ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->lower<=clock z/\reached Yz a p(set_locals ls(dec_clock x)).
Proof.
intros Rd DRun Low At Here Enter Body.
destruct(Yg4 mark _ _ _ _ _ _ _ _ Rd At Here)as(site' &R' &H').
assert(Rp:reached Yz a p(set_locals ls(dec_clock x)))by exact(reached_child _ _ _ _ _ _ R'(YLW x site' f args p ls rt H' Enter)).
pose proof(Ya7 _ _ _ _ _ _ _ _ Rp DRun Body)as Ck.
split;[lia|exact Rp].
Qed.
End Qsl.
Module QbOR.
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
Import QbNn QA1 Qup QFa QbO5 QbOM QbFk QbFi Qas QT QU Qbg Qeu QwW Qvo QgJ QaE QQ Qba Qab QN SiteTracker Qaz Qbz QIJ QaA.
Import QbOG QbA4 QtJ FirstDirectRows QEW QbNm.
Import QbON Qju QD4 Q9L QbOO QbFj Qap Qct Qsl Qac QanS Qad QJ.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Theorem storage_read_prefix {F}(head c t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws cache kb:let builder:=BuilderKeyBuffer buf in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun x=>YbN x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in mapped c ->Ya c(strlit "addr")addr ->FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->YbV c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yfv c bs addr ->G c ->R c ->evaluate(Ygf,c)=(Some(panSem.Return v),t) ->exists mid last,lreach Ygf c YDz mid/\ evaluate(YDz,mid)=(Some(panSem.Return v),last) /\Yj t=Yj last/\ (forall ev rec,YH ev ->Ya9 c ev rec ->Ya9 mid ev rec) /\ Ya mid(strlit "addr")addr/\Yfv mid bs addr/\YbV mid ws cache kb bs pl rows n bo arr tx log builder msg fence first/\G mid/\R mid.
Proof.
intros builder G R M Addr Sk Order PL Gap After O BA Low Cache Key Gc Rc Run.
pose proof(proj1 M)as C.
pose proof(proj1 Order)as BL.
assert(Before:w2n bs+80<=w2n log)by lia.
cbn[Ygf Yh guestFn_get_storage body]in Run.
destruct(Yxm Ygf c c t _ _ _ _ _ v(lr0 _ _)Run)as(b&ls&rt&val&z1&last&En&Run1&L&Tail& ->).
pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _ C En YCn)as ->.
set(c1:=set_locals ls(dec_clock c))in*.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(YE bs)))by exact Sk.
assert(Fit:w2n(YE bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(YGf c1 z1 _ val C Sk1 Fit Run1)as ->.
destruct(YjU c1 z1 _ _ C Sk1 Fit Run1)as(G1&U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1&_&B1&_).
set(x1:=set_var(strlit "k")(ValWord(YE bs))(set_locals(locals c)z1))in*.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(mid&Mark&End).
exists mid,last;split;[exact(lrs _ _ _ _ _ _ L(l_seqr _ _ _ _ Mark))|split;[exact End|split;[reflexivity|split]]].
- intros ev rec Fr Stack.
pose proof(Yk5 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc)as Rc0.
pose proof Rc0 as(hp&_&_&_&_&_&Lim&_&TF&FM&MF&FH&_).
assert(Bound:w2n(YE bs)+52<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;destruct Order;lia).
pose proof(lrs _ _ _ _ _ _ L(l_seql _ _ _))as Site.
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ Site))as Mx.
destruct(YbP _ _ x1 mid None Mark Logic.I)as(vs&b2&ls2&rt2&rv&y&A&D&E&_& ->).
lazymatch type of Mark with evaluate(panLang.Call _ _ ?xs,_)=_=>assert(Enter:QJ.entry_call x1(strlit "htab_set")xs b2 ls2 rt2)end.
{ exists vs;exact(conj A(conj D(Y2O _ _ _ _ _ Mark))). }
pose proof(YeWH c x1 _ _ _ b2 ls2 rt2 bs pl rows n bo arr tx log builder msg fence first _ _ M Rc0 Sk Order(N.le_refl _) (N.le_refl _)Site(conj eq_refl eq_refl)(or_introl eq_refl)Enter)as Ready.
refine(YfxX c(set_locals(locals x1)y)ev rec scratchStart Fr(proj1 Fr)_ _ Stack).
+intros key I.
pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)Enter QwW.YeXI)as ->.
exact(eq_trans(YXd(set_locals ls2(dec_clock x1))y _(proj1 Mx)E key I) (f_equal(fun gs=>FLOOKUP gs key)G1)).
+intros a High;exact(eq_trans(YfZ8 x1 y _ b2 ls2 rt2 rv _ _ Mx Enter Ready E a High) (U1 a(or_intror(N.le_trans _ _ _ Bound High)))).
- split.
+destruct(YbP _ _ x1 mid None Mark Logic.I)as(vs&p2&ls2&rt2&v2&u2&_&_&_&_& ->).
change(Ya x1(strlit "addr")addr);apply Yat;[discriminate|exact Addr].
+split.
{ pose proof(Yk5 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc)as Rc0.
pose proof(YgW c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rc0 eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(YIL c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
pose proof(YfxE c1 z1 bs pl rows n bo arr tx log builder msg fence first addr Rc1 Order G1 D1 B1 U1(Yi7 c c1 bs addr eq_refl Key))as Kz.
exact(YfxF x1 mid bs pl rows n bo arr tx log builder msg fence first addr(YE bs) (YgW z1 x1 _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl) (Yi7 z1 x1 bs addr eq_refl Kz) (YI _ _ _ _ Run1 M) (YaS _ _ _)Mark). }
assert(Mx:mapped x1)by exact(YI _ _ _ _ Run1 M).
assert(Gx:G x1).
{ apply(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z1 x1 eq_refl).
exact(Y1D head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c1 z1 M(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c c1 eq_refl Gc)PL BL Gap ltac:(lia)O BA Low G1 D1 B1 U1). }
split.
*pose proof(Y68 c1 z1 ws cache kb bs pl rows n bo arr tx log builder msg fence first(YcV c c1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cache)Order G1 D1 B1 U1)as Cz.
exact(YfxV head x1 mid bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ws cache kb Gx(YcV z1 x1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cz)Order Mx(YaS _ _ _)Mark).
*refine(YfxT head x1 mid bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items Mx After Order Gx _(YaS _ _ _)Mark).
apply(Yc2 z1 x1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl).
exact(YD2 c1 z1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items BL Gap After G1 D1 B1 U1(Yc2 c c1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rc)).
Qed.
End QbOR.
Module QbOS.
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
Import QaB QbFk QT QU Qbg QaM Qax Q6S QJ Qab Qbj QN QgM Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation record_call:=(Call(Some(None,None))(strlit "record_pre_state_read")[Var Local(strlit "addr")]:prog 64).
Local Abbreviation hit:= (If(Cmp NotEqual(RField 0(Var Local(strlit "v")))(Const(n2w 0)))(panLang.Return(panLang.Load(Comb[One;One;One;One])(RField 1(Var Local(strlit "v")))))Skip:prog 64).
Local Abbreviation lookup:= (Call(Some(Some(Local,strlit "v"),None))(strlit "stor_lookup") [panLang.Load One(Op Add[Var Global(strlit "bs");Const(n2w 32)]);Var Local(strlit "addr");Var Local(strlit "key")]:prog 64).
Local Abbreviation miss:= (Seq record_call Ycy).
Lemma YfyP {F} root(start s t:state 64 F)tail val:reached root start(Seq hit tail)s ->evaluate(Seq hit tail,s)=(Some(panSem.Return val),t) ->Yj t=Yj s \/ (reached root start tail s/\evaluate(tail,s)=(Some(panSem.Return val),t)).
Proof.
intros P Tail.
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Tail;cbn[evaluate_body]in Tail.
destruct(eval s(Cmp NotEqual(RField 0(Var Local(strlit "v")))(Const(n2w 0))))as[[[w]| |]|]eqn:W;try discriminate Tail.
destruct(negb _)eqn:Zero in Tail.
- rewrite(evaluate_eqn(panLang.Return _))in Tail;cbn[evaluate_body]in Tail;destruct(eval s _)as[x|]in Tail;try discriminate Tail;destruct(_<=? 32)in Tail;try discriminate Tail;injection Tail as _<-;now left.
- right;split;[eapply reached_child;[exact P|apply seq_right_run;rewrite evaluate_eqn;cbn[evaluate_body];rewrite W,Zero;reflexivity]|exact Tail].
Qed.
Theorem YfyQ {F} root(start s t:state 64 F)addr val:reached root start YDz s ->code s=Yi ->Ya s(strlit "addr")addr ->evaluate(YDz,s)=(Some(panSem.Return val),t) ->Yj t=Yj s \/exists en fin before last rv,reached root start(Yh guestFn_record_pre_state_read)en/\Yj en=Yj s/\Ya en(strlit "addr")addr/\ evaluate(Yh guestFn_record_pre_state_read,en)=(Some(panSem.Return rv),fin) /\ Yj before=Yj fin/\Ya before(strlit "addr")addr/\ reached root start Ycy before/\evaluate(Ycy,before)=(Some(panSem.Return val),last) /\Yj t=Yj last.
Proof.
intros At C Key Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&p&ls&rt&v&mid&last&A&L&Get&Tail& ->).
destruct(Yz3 _ _ _ _ _ _ _ _ _ _ At Run)as(vs1&b1&ls1&rt1&v1&mid1&last1&A1&L1&ReachEntry&Get1&Post&Tail1).
rewrite A in A1;injection A1 as<-;rewrite L in L1;injection L1 as<- <- <-;rewrite Get in Get1;injection Get1 as<- <-.
assert(D:FLOOKUP Yi(strlit "stor_lookup")=Some([(strlit "outer",One);(strlit "addr",One);(strlit "key",One)],(Yh guestFn_stor_lookup,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ C D L)as ->.
lazymatch type of Get with evaluate(_,?st)=_=>pose proof(Ydzr st mid v C Get)as Frame end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(after:=st)in*end.
assert(K:Ya after(strlit "addr")addr)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Key).
destruct(YfyP root start after last(Seq lookup(Seq hit miss))val Post Tail)as[Same|(Visit0&More)].
{ left;exact(eq_trans Same Frame). }
destruct(YaG lookup _ _ _ _ eq_refl More)as(step&Call&Next).
assert(Visit1:reached root start(Seq hit miss)step)by(eapply reached_child;[exact Visit0|apply seq_right_run;exact Call]).
assert(C0:code after=Yi)by(change(code mid=Yi);rewrite(evaluate_code_invariant _ _ _ _ Get);exact C).
assert(Data:Yj step=Yj s/\Ya step(strlit "addr")addr).
{ destruct(YqI _ _ _ _ _ Call)as(vv&pc&ll&sh&v2&u&_&Lk&R& ->).
pose proof(Yal _ _ _ _ _ _ _ _ _ C0 D Lk)as ->.
split;[exact(eq_trans(Ydzr(set_locals ll(dec_clock after))u v2 C0 R)Frame)|apply Yat;[discriminate|exact K]]. }
destruct Data as(Frame2&K2).
destruct(YfyP root start step last miss val Visit1 Next)as[Same|(SeqVisit&Miss)].
{ left;exact(eq_trans Same Frame2). }
assert(Ca:code step=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Call);exact C0).
destruct(YaG record_call _ _ _ _ eq_refl Miss)as(before&Mark&End).
assert(Visit:reached root start Ycy before)by(eapply reached_child;[exact SeqVisit|apply seq_right_run;exact Mark]).
destruct(Ydh step before None _ _ Mark)as(pc&l&sh&rv&fin& (vs' &Args&Lookup&Tick) &Body&Exit&Loc).
assert(Enter:QJ.entry_call step(strlit "record_pre_state_read") [Var Local(strlit "addr")]pc l sh)by(exists vs';auto).
cbn[extra.OPT_MMAP eval]in Args;rewrite K2 in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "record_pre_state_read")=Some([(strlit "addr",One)],(Yh guestFn_record_pre_state_read,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite Ca,Fn in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of Body with evaluate(_,?en)=_=>right;exists en,fin,before,last,rv end.
split;[eapply reached_child;[eapply reached_child;[exact SeqVisit|apply seq_left_run]|eapply called_run;exact Enter]|].
split;[exact Frame2|split;[reflexivity|split;[exact Body|split;[exact Exit|split;[unfold Ya;rewrite Loc;exact K2|auto]]]]].
Qed.
End QbOS.
Module QbOT.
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
Import QA1 Qup QFa QbOL QbFk QbOR QbOS Qas QT QU Qvo QaE QQ Qba QtJ Qac Q6S QgV QJ Qab QN SiteTracker Qaz Qbz.
Import QbA4 QbON Qju QD4.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Theorem YfyR {F}(head c t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws cache kb:let builder:=BuilderKeyBuffer buf in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun x=>YbN x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in mapped c ->Ya c(strlit "addr")addr ->FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->YbV c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yfv c bs addr -> (forall before last,reached Ygf c Ycy before ->Ya before(strlit "addr")addr ->YbV before ws cache kb bs pl rows n bo arr tx log builder msg fence first ->G before ->R before ->evaluate(Ycy,before)=(Some(panSem.Return v),last) ->clock t<=clock last ->G last/\R last) ->G c ->R c ->evaluate(Ygf,c)=(Some(panSem.Return v),t) ->G t/\R t.
Proof.
intros builder G R M Addr Sk Order PL Gap After O BA Low Cache Key Witness Gc Rc Run.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
assert(Move:forall x y,Yj y=Yj x ->G x/\R x ->G y/\R y).
{ intros x y Eq(Gx&Rx);split.
- exact(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx).
- exact(Yc2 x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Rx). }
destruct(storage_read_prefix head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws cache kb M Addr Sk Order PL Gap After O BA Low Cache Key Gc Rc Run)as(mid&last&L&End&Close&_&A&Km&Cm&Gm&Rm).
apply(Move last t Close).
pose proof(Y8 _ _ _ _ L)as Visit.
destruct(YfyQ Ygf c mid last addr v Visit(proj1(path_mapped _ _ _ _ M Visit))A End)as[Frame|(mark&marked&before&done_&value&AtMark&Entry&K&Write&Next&Ab&AtWitness&Read&Exit)].
- exact(Move mid last Frame(conj Gm Rm)).
- destruct(Move mid mark Entry(conj Gm Rm))as(Gk&Rk).
pose proof(YfxQ head mark marked bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr value(path_mapped _ _ _ _ M AtMark)After(Yi7 mid mark bs addr Entry Km)Gk Rk K Write)as(Slab&W).
destruct(Move marked before Next W)as(Gb&Rb).
apply(Move done_ last Exit).
pose proof(YfxW mark marked bs pl rows n bo arr tx log builder msg fence first ws cache kb addr value(YcV mid mark ws cache kb bs pl rows n bo arr tx log builder msg fence first Entry Cm) (Yi7 mid mark bs addr Entry Km) (path_mapped _ _ _ _ M AtMark)K Write)as Ck.
apply(Witness before done_ AtWitness Ab(YcV marked before ws cache kb bs pl rows n bo arr tx log builder msg fence first Next Ck)Gb Rb Read).
assert(Bound:clock(snd(evaluate(Ygf,c)))<=clock(snd(evaluate(Ycy,before)))).
{ clear -AtWitness;induction AtWitness;[reflexivity|].
eapply N.le_trans;[exact IHAtWitness|exact(YF5 _ _ _ _ H)]. }
rewrite Run,Read in Bound;exact Bound.
Qed.
End QbOT.
Module QbOU.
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
Import QDG Qat Qa9 Qau Qa0 Qdq QbE QaT Qbm QZ QQ QJ Qab QU QT QpZ.
Open Scope N_scope.
Import Qkv QdO QGd.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QBC QaD Qb3 QJq QlO Qe2 QKz Q0I.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QfO Qb4W Q5t Qrz QKz Qab QaT QU.
Theorem YfyS {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw ret:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in mapped s ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->Ya s(strlit "addr")addr ->Yl s tx 32=Word aw ->YiB s aw addr ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->registered_scan_tables t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns/\ forall b len a,owns b len ->YD b len a ->memory t a=memory s a.
Proof.
intros owns M Inv Addr Aw Indexed Run.
pose proof(proj1 Inv)as(h&os&fs&ws&_&_&_&_&_&_&_&_&Bs&_&Block&_).
assert(Member:List.In YaL(block_rows++[YaL]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybv s bs _ _ YaL Block Member)as(xs&q&ys&Eq& (Slot&_) ).
destruct(Yp7 s t bs(Yo q)ret(proj1 M)Bs Slot Run)as(en&fin&rv&key&Entry&Exit&Input&T&K&V&Body).
unfold Ya in Input,Addr;rewrite Addr in Input;injection Input as<-.
pose proof(YrY s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Inv)as Ie.
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(D:Yl en bs(record_offset YaL)=Word(Yo q))by(change(Yl(Yj en)bs 72=Word(Yo q));rewrite Entry;exact(proj2 Slot)).
assert(S:Yl en tx 32=Word aw)by(change(Yl(Yj en)tx 32=Word aw);now rewrite Entry).
assert(I:YiB en aw addr)by(change(YiB(Yj en)aw addr);rewrite Entry;exact Indexed).
set(spec:=Build_record_table 32 20 24 8).
assert(InSpec:List.In spec tx_rows)by(right;right;right;left;reflexivity).
pose proof(Yeps en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop YaL spec _ aw addr(n2w 1)rv Me Ie Member InSpec eq_refl D S I T K V Body)as Done.
destruct(YZg en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ie)as(Runtime&Cat).
destruct(YenH en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop YaL spec _ aw addr(n2w 1)rv Me Runtime Cat Member InSpec eq_refl D S I T K V Body)as(_&Words).
split;[exact(YrY fin t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Exit Done)|].
intros b len a O Cell;change(memory(Yj t)a=memory(Yj s)a);rewrite Exit,<-Entry;exact(Words b len a O Cell).
Qed.
End QbOU.
Module QbOV.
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
Import QDG Qat Qa9 Qau Qa0 Qdq QaT Qbm QZ QQ QJ Qab QU QT QpZ.
Open Scope N_scope.
Import Qkv QdO QGd.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QBC QaD Qb3 QJq QlO Qe2 QKz Q0I.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QfO Qb4W Q5t QKz Qab QaT QU QbOU Q6S QzC Qb8D Qb8B Qht Qb6r.
Theorem YfyT {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr outer rv(wanted:word 64->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in let post:=fun u v=>(tables v/\YbA v msg) /\Ymf u v tx wanted in mapped s ->tables s ->YbA s msg ->Ya s(strlit "addr")addr ->Yl s tx 32=Word outer ->YiB s outer addr -> (forall a,wanted a ->exists b n,owns b n/\YD b n a) -> (forall u v,reached(Yh guestFn_get_pre_tx_storage)s Ycy u ->Ya u(strlit "addr")addr ->tables u ->YbA u msg ->evaluate(Ycy,u)=(Some(panSem.Return rv),v) ->post u v) ->evaluate(Yh guestFn_get_pre_tx_storage,s)=(Some(panSem.Return rv),t) ->post s t.
Proof.
intros owns tables post M I Sep A Slot Row Wc Suffix Run.
assert(Frame:forall u v,Yj v=Yj u ->tables u ->tables v).
{ intros u v E;apply YrY;exact E. }
destruct(Ydzs _ s s t addr rv(reached_root _ _) (proj1 M)A Run)as[E|(en&fin&before&last&v&Site&Entry&Key&Mark&Back&Local&Reach&Tail&Exit)].
- exact(conj(conj(Frame s t E I)(YmU s t msg E Sep))(YDd s t tx wanted E)).
- assert(Me:mapped en)by(change(mapped(Yj en));now rewrite Entry).
pose proof(Frame s en Entry I)as Ie.
assert(Se:Yl en tx 32=Word outer)by(change(Yl(Yj en)tx 32=Word outer);now rewrite Entry).
assert(Re:YiB en outer addr)by(change(YiB(Yj en)outer addr);now rewrite Entry).
pose proof(proj1(YfyS en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr outer v Me Ie Key Se Re Mark))as Tf.
pose proof(YezA en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr v Me Ie(YmU s en msg Entry Sep)Key Mark)as Sf.
destruct(YezC en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr v Me Ie Key Mark)as(Fields&Words).
assert(Obs:Ymf en fin tx wanted).
{ split;[exact Fields|intros a W;destruct(Wc a W)as(b&len&O&Cell);exact(Words b len a O Cell)]. }
destruct(Suffix before last Reach Local(Frame fin before Back Tf)(YmU fin before msg Back Sf)Tail)as((Tl&Sl) &Ol).
split;[exact(conj(Frame last t Exit Tl)(YmU last t msg Exit Sl))|].
eapply YtY;[exact(YDd s en tx wanted Entry)|].
eapply YtY;[exact Obs|].
eapply YtY;[exact(YDd fin before tx wanted Back)|].
eapply YtY;[exact Ol|exact(YDd last t tx wanted Exit)].
Qed.
End QbOV.
Module QbOW.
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
Import Qkv Qat QfS QaT Qa9 QT QJ QaQ Qb5 QiN QdO Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QT QiN Qab QJ.
Open Scope N_scope.
Import Qa9 Qa6 Qy0 Qag QzS.
Local Abbreviation YhH:=(YhT true).
Example storage_alloc_globals:keeps_key(strlit "bs")YdE YhH=true/\keeps_key(strlit "ts")YBV YhH=true.
Proof. split;reflexivity. Qed.
Import ProtectedGlobal Qb6u.
Import panLang.
Import QarI Q6S.
Local Definition witness_member f:=existsb(fun k=>bool_decide(f=k))Ydzt.
Local Example storage_witness_frame_keys:forallb(fun k=>forallb(Qag.entry_ok k witness_member)(functions guestAst) &&keeps_key k witness_member Ycy) [strlit "bs";strlit "ts";strlit "bal_accounts";Yag false]=true.
Proof. vm_compute;reflexivity. Qed.
End QbOW.
Module QbOX.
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
Import Qan.
Open Scope N_scope.
Import alignment.
Import Qkv Qat QfS Qae QaT Qa9 QY QQ QT QJ QaQ QiN QdO Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QT QiN QQ Qac Qab QJ Qae Qad.
Open Scope N_scope.
Import Qa9 Qa6 Qy0 Qag QzS QG.
Local Abbreviation YhH:=(YhT true).
Example storage_alloc_globals:keeps_key(strlit "bs")YdE YhH=true/\keeps_key(strlit "ts")YBV YhH=true.
Proof. split;reflexivity. Qed.
Import ProtectedGlobal Qac Qb6u.
Import panLang.
Import QasV Q6S QG Qan Qaw Qah Qai QbOW QbNY QayZ QbR Qcr.
Theorem YEZ input ctxt s0 k sys s hp ws item lower X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys Ycy s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yn s hp ->w2n hp<=w2n Yy ->Ya1 start ws ->YbY s hp ws item ->Yau X item ->lower<=clock(snd(evaluate(Ycy,s))) ->YFT s X.
Proof.
intros D start Sys At U Pair H Limit Work Ready Apart Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
refine(YeMm start s X lower M(Yaa _ _ _ D)U Pair Root Cut(path_mapped _ _ _ _ M Root)_).
intros cache Path.
destruct(YfvP input ctxt s0 k sys s cache hp lower ws item D Sys At U Pair Work H Limit Ready Cut Path)as(h&P&C).
exists ws,(Yo item);split;[pose proof(proj1 Work);change(w2n YG)with 2701132496 in*;unfold sourceBase;lia|].
exists h,item;auto.
Qed.
End QbOX.
Module QbOY.
Import Qat Qc1 Qd4.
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
Import Qju QA1 QbOK QbFk QbOT Qb9z Qas QT QU Qan Qvo QaE QnM QQ Qba QtJ Qac Qai Q6S QJ QbR QY QN QG Qaz QbOX Qbz QdZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YfyU input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws item kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun x=>YbN x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in mapped start ->reached QG.entry_call start main sys ->reached main sys Ygf c ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n pl ->Ybe start pl ->Ya1 start ws ->Ya c(strlit "addr")addr ->FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->Yfv c bs addr ->YbV c ws item kb bs pl rows n bo arr tx log builder msg fence first ->Yhz bs pl bo tx log msg fence items item ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcC start))YaF ->Yau(YLF pl)item ->G c ->R c ->evaluate(Ygf,c)=(Some(panSem.Return v),t) ->lower<=clock t ->G t/\R t.
Proof.
intros D start main builder G R Map Sys At U P Sponge Order Work Addr Sk KeyOrd PL Gap After O BA Low Key Cache Sep HeadNib InputGap Gc Rc Run Time.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
refine(YfyR head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws item kb(path_mapped _ _ _ _ Map Root)Addr Sk KeyOrd PL Gap After O BA Low Cache Key _ Gc Rc Run).
intros before last Site _ Cb Gb Rb Read Cut.
pose proof(reached_trans _ _ _ _ _ _ At Site)as Visit.
pose proof(proj1 Cb)as(hp&Ptr&_&Limit&_&Ready).
pose proof Work as Proj.
destruct Proj as(_&_&_&nib&Nib&_).
pose proof(YjX input ctxt s0 k sys Ycy before D Sys Visit)as Eq.
assert(End:lower<=clock last)by lia.
refine(Yf49 input ctxt s0 k sys head before last bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items nib lower v D Sys Visit U P Gb Rb PL _ After O BA Low Sponge(eq_trans Eq Nib) (Order nib Nib) (eq_trans HeadNib Nib)_ _ Read End).
- destruct KeyOrd;lia.
- apply(YEZ input ctxt s0 k sys before hp ws item lower _ D Sys Visit U P Ptr Limit Work Ready InputGap).
rewrite Read;exact End.
- apply(YEZ input ctxt s0 k sys before hp ws item lower _ D Sys Visit U P Ptr Limit Work Ready(YfxO before bs pl rows n bo arr tx log builder msg fence first items ws item kb Cb Sep)).
rewrite Read;exact End.
Qed.
End QbOY.
Module QbOZ.
Import Qc1 Qd4 Qat Qb9z.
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
Import QD4 Qju QA1 Qup QbOI QbOJ QFa QbOK QbOY Qh0 Qas QZ QT Qan Qvo Qap QaE QdJ QQ Qba QtJ QbA4 Qac Qai Qaq QJ QbR QY QN SiteTracker QG Qaz Qbz QdZ Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YfyV input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun s=>YbN s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sload)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n pl ->Ybe start pl ->Ya1 start ws ->Ydk h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yaj bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor -> (forall q u,lreach(Yh guestFn_op_sload)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->w2n cm+40<=scratchStart ->(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32) ->Yl h ev 112=Word cm ->Yl h cm 32=Word target ->Yfv h bs target ->YbV h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhz bs pl bo tx log msg fence items cache ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcC start))YaF ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->Yau(YLF pl)cache ->G h ->R h ->lreach(Yh guestFn_op_sload)h site x ->YJ site(strlit "get_storage")args ->QJ.entry_call x(strlit "get_storage")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->G t/\R t.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All Top Away Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Gh Rh At Here En Run Time.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
destruct(YfxL head h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b site args ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))Order PL Gap After O BA Low All Gh Rh Cache At Here)as(Gx&Rx&Cx&Keys&Shape&Slab).
subst site.
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
pose proof(YfxM h x ev cm target kb M Fr Ev Kb Fit Top Away Ptr Cell At)as T.
destruct(YfxN x target args p ls rt(Ydb _ _ _ _(proj1 M)At)T Here En)as(-> &Addr).
set(c:=set_locals ls(dec_clock x))in*.
pose proof(YeF _ _ _ _ _ _ _ _ _(Y8 _ _ _ _ At)Here En)as Body.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
exact(YfyU input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items target v ws cache kb D Map Sys(reached_trans _ _ _ _ _ _ Hit Body)U P Sponge Nib Work Addr(All _ _ At)Order PL Gap After O BA Low(Yi7 x c bs target eq_refl(Keys target Key)) (YcV x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)Sep HeadNib InputGap(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx) (Yc2 x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)Run Time).
Qed.
End QbOZ.
Module QbOa.
Import QaD Qau.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QlK Qfa Qbf QbO9 Qtq QMm QFa QbIn QbO6 QbIq QbIp QZ QT Qa4 QD2 Qvo Qaa QbQ Qap QFc QaG QgJ QaE QaV QsI QQ Qba Qzo Qf2 Qac QdF Qk2 Qct QJ Qaj Qfz Qb5m QY QN QzW SiteTracker QG QMy Qaz Qbz Qae Qad.
Import QbO7 Qb9Y Qb5 QbO.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YfyW {F}(s t:state 64 F)ev rec:YH ev ->Ya9 s ev rec -> (forall k,List.In k frame_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) -> (forall a,scratchStart<=w2n a ->memory t a=memory s a) ->Ya9 t ev rec.
Proof.
intros(Lo&Roof&_) (V&C&B&Stack)Gk Mem.
change(w2n ev+280<=2965299200)in Roof.
assert(Upper:forall i,i<=232 ->Yl t ev i=Yl s ev i).
{ intros i Small;unfold Yl;apply Mem;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[unfold YF;rewrite Gk by(cbn;tauto);exact V|split;[rewrite Gk by(cbn;tauto);exact C|split;[unfold empty_word in*;rewrite Gk by(cbn;tauto);exact B|]]].
destruct Stack as(base&h&cap&fp&top&Facts);exists base,h,cap,fp,top;rewrite !Upper by lia;rewrite !Gk by(cbn;tauto);exact Facts.
Qed.
Definition YfyX bs pl rows n bo arr tx log builder fence first(kb:word 64)a:Prop:= (w2n a+8<=w2n kb \/w2n kb+32<=w2n a) /\ (w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a) /\ ~(w2n log<=w2n a<w2n log+YP) /\ exists b len,YS bs pl rows n bo arr tx log builder fence first b len/\YD b len a.
Lemma YfyY bs pl rows n bo arr tx log builder fence first kb a:w2n kb+32<=w2n bs ->w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n tx+72<=w2n fence ->YD tx 72 a \/YD fence(w2n first-w2n fence)a ->YfyX bs pl rows n bo arr tx log builder fence first kb a.
Proof.
intros Low B Hi Order Room W.
assert(Bound:w2n tx<=w2n a)by(unfold YD in W;lia).
split;[right;lia|split;[right;lia|split;[lia|]]].
destruct W as[T|F].
- exists tx,72;split;[left;right;split;reflexivity|exact T].
- exists fence,(w2n first-w2n fence);split;[right;split;reflexivity|exact F].
Qed.
Example stack_storage_key:forallb(preserves_key(Yag true)7)Y5d=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YfyZ {F}(start h t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ev rec kb r:let Q:=fun x=>YbN x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in mapped start ->reached QG.entry_call start(Yh guestFn_op_tstore)h ->rfq h bs pl rows n bo arr tx log builder msg fence first(YDg ev kb) ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+32<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals h)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx -> (forall tab,Yl h tx 64=Word tab ->w2n log+YP<=w2n tab) ->Ya9 h ev rec ->Q h ->evaluate(Yh guestFn_op_tstore,h)=(r,t) ->Yah r ->Q t/\beacon_pair_step bs pl rows n bo arr tx log builder msg fence first h t/\(forall a,YfyX bs pl rows n bo arr tx log builder fence first kb a ->memory t a=memory h a) /\Ya9 t ev rec.
Proof.
intros Q M0 Site Rh Ev Fr Gap Kb Low Kgap KeyGap After Sk Order Floor Live Rows Run Good.
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof Rows as(_& (_&_&_& (hp0&_&_&_&_&_& (_&_&_&_&_&_&J&Cap&_) &_) &_& (hp&_&_&_&_&_&Max&_&TxEnd&FM&MF&FH&_&_&_&_&_&_&_&Bnd) &_) &_).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
assert(Fit:w2n kb+32<=scratchStart)by(change scratchStart with 2952790016;change(w2n Yy)with 2952790016 in Max;lia).
assert(Adr:YD tx 72(tx+n2w 64)%w)by(unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia).
assert(Tx:forall a,YfyX bs pl rows n bo arr tx log builder fence first kb a ->w2n a+8<=scratchStart)by(intros a(_&_&_&b&len&Rg&Cell);pose proof(Bnd b len Rg);unfold YD in Cell;change scratchStart with 2952790016;change(w2n Yy)with 2952790016 in Max;lia).
set(P:=fun x=>Q x/\beacon_pair_step bs pl rows n bo arr tx log builder msg fence first h x/\(forall a,YfyX bs pl rows n bo arr tx log builder fence first kb a ->memory x a=memory h a) /\Ya9 x ev rec).
assert(Move:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Mx E D B(Rx&PairX&Slot&Current).
split;[|split].
2:{ refine(Yfww h x y bs pl rows n bo arr tx log builder msg fence first PairX(Yfwv x y bs pl rows n bo arr tx log builder msg fence first Mx Before After D B _ _ _));intros;rewrite ?(f_equal fst E:memory y=memory x), ?(f_equal snd E:globals y=globals x);reflexivity. }
2:{ split;[rewrite(f_equal fst E:memory y=memory x);exact Slot|exact(YiU x y ev rec E Current)]. }
refine(YzW x y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After _ Rx).
refine(conj(f_equal snd E)(conj D(conj B _)));intros;rewrite(f_equal fst E:memory y=memory x);reflexivity. }
refine(Y1j(Yh guestFn_op_tstore)h P Move YLJ _ M tstore_checked r t(conj Rows(conj(Yfwx h h bs pl rows n bo arr tx log builder msg fence first eq_refl)(conj(fun _ _=>eq_refl)Live)))Run _).
2:{ destruct r;exact Good||contradiction. }
intros site f args Ch Here.
unfold YLJ in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:YAS f=true \/f=strlit "charge_gas").
{ unfold Yux in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:YcN f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q&I&E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
apply Ytz;intros x b ls rt o z At(Rx&PairX&Slot&Current)En Body Flow.
destruct(YDF _ h x ev rec M Fr site f args Stack Here x b ls rt o z At(conj Current(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))En Body Flow)as(StackZ&Keys&LowW).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
split;[|split].
2:{ pose proof(path_mapped _ _ _ _ M At)as Mx.
refine(Yfww h x z bs pl rows n bo arr tx log builder msg fence first PairX(Yfwv x z bs pl rows n bo arr tx log builder msg fence first Mx Before After D B _ _ LowW)).
- intros k In;apply Keys;apply in_or_app;now right.
- destruct En as(vs&_&Lookup&_);rewrite(proj1 Mx)in Lookup.
exact(YbM _ 7 f((proj1(forallb_forall _ _))stack_storage_key f(YCc f Stack))vs b ls rt Lookup(set_locals ls(dec_clock x))z o(proj1 Mx)Body). }
2:{ split;[intros i Hi;rewrite LowW by exact(Tx i Hi);exact(Slot i Hi)|exact StackZ]. }
pose proof Rx as(_& (_&_&_&_&_& (top&_&_&_&Ptr&A&Lim&_) &_) &_).
refine(YxN x z top top bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Rx _ _ Before After).
+constructor;[exact Ptr|unfold Yn;rewrite Keys by(cbn;tauto);exact Ptr|exact A|exact(conj(N.le_refl _)Lim)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact D|exact B|].
intros a End;apply LowW;exact(N.le_trans _ _ _ End Lim).
+intros key In;destruct En as(vs&_&Lookup&_).
pose proof(path_mapped _ _ _ _ M At)as Mx;rewrite(proj1 Mx)in Lookup.
pose proof((proj1(forallb_forall _ _))stack_helpers_keep_rollback_counters key In)as Check.
exact(YbM key 7 f((proj1(forallb_forall _ _))Check f(YCc f Stack))vs b ls rt Lookup(set_locals ls(dec_clock x))z o(proj1 Mx)Body).
- intros x b ls rt o z At W(vs&A&Lk&_)Body Flow.
pose proof(Ydb _ _ _ _(proj1 M)At)as C;rewrite C in Lk.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
exact(Move x z(path_mapped _ _ _ _ M(Y8 _ _ _ _ At)) (Yb3 8 f Ch vs b ls rt Lk(set_locals ls(dec_clock x))z o C Body)D B W).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At(Rx&PairX&Slot&Current)En Body Flow.
destruct(Yxe guestFn_op_tstore h x z site args b ls rt o kb ltac:(unfold YFa;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G&Words).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
split;[exact(Y5j x z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L kb Low Kgap Before After G D B Words Rx)|split].
+refine(Yfww h x z bs pl rows n bo arr tx log builder msg fence first PairX _).
intros buf cell dir lower packet last Eq IdxLo FloorLo owns Inv Pair;subst builder.
pose proof Rx as(_& (_&_&_&_&_&RM&_) &_).
refine(Yf2z x z bs pl rows n bo arr tx log buf cell dir msg fence first lower owns kb 32(path_mapped _ _ _ _ M(Y8 _ _ _ _ At))Pair RM ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia) (or_introl Kgap)_ G D B Words).
exists(n2w 88),(w2n bs+80-88);split;[left;left;unfold YbE;right;right;right;right;right;split;reflexivity|change(w2n(n2w 88:word 64))with 88;lia].
+split.
*intros i Hi;rewrite Words by exact(proj1 Hi);exact(Slot i Hi).
*apply(YfyW x z ev rec Fr Current);[intros k _;now rewrite G|].
intros a A;exact(Words a(or_intror(N.le_trans _ _ _ Fit A))).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At(Rx&PairX&Slot&Current)En Body Flow.
assert(Fit64:w2n kb+32<=dimword 64)by(pose proof(w2n_lt bs);lia).
destruct(YeW8 h x bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt M Rh Ev Fr Kb Fit64 At Here En)as(_&_&G).
pose proof(Ydb _ _ _ _(proj1 M)At)as C.
pose proof(YfyW x z ev rec Fr Current(Yfh8 x z args b ls rt o C En Body) (YfhC h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt o M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow))as End.
assert(Quiet:YeU(strlit "set_transient_storage")=true)by(vm_compute;reflexivity).
destruct(YcD _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(ret& ->).
pose proof(QzW.entry_sok _ _ _ _ _ _ C En)as So.
pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _ C En YeW9)as ->.
set(en:=set_locals ls(dec_clock x))in*.
pose proof(reached_trans _ _ _ _ _ _ Site(Y8 _ _ _ _ At))as Hit.
destruct(Yfwu start en z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ret M0(reached_child _ _ _ _ _ _ Hit(Qk2.call_child _ _ _ _ _ _ _ Here En))Order KeyGap After ltac:(rewrite G;exact Sk) (fun tab F0=>Floor tab(eq_trans(eq_sym(Slot(tx+n2w 64)%w(YfyY bs pl rows n bo arr tx log builder fence first kb _ Kgap Before KeyGap After TxEnd(or_introl Adr))))F0))So(Yc2 x en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rx)Body)as(Rz&PairEn&Keep).
split;[exact Rz|split].
+exact(Yfww h x z bs pl rows n bo arr tx log builder msg fence first PairX(Yfww x en z bs pl rows n bo arr tx log builder msg fence first(Yfwx x en bs pl rows n bo arr tx log builder msg fence first eq_refl)PairEn)).
+split;[|exact End].
intros i Hi;pose proof Hi as(_&KeyAway&Away&b0&len&Rg&Cell).
exact(eq_trans(Keep b0 len i Rg Cell Away KeyAway)(Slot i Hi)).
Qed.
End QbOa.
Module QbOb.
Import Qc1 Qd4 Qb9z Qat.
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
Import panLang.
Import QlK Qfa Qbf Qju QbNn Qtq QLt Qzk QMm QbO7 QA1 QbO8 QbOB QbOZ QbIr QbOI QFa QbOK QbIn QbOa Qh0 Qas QZ QT Qa4 QmM Qan Qvo Qap QaE QaV QdJ QQ QbF Qba Qzo Qf2 QtJ Qac Qai QdF QJ QbR Qaj Qb5m QY QN SiteTracker QG QMy Qaz Qbz Qae QdZ Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem Yfya input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target rec r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun s=>YbN s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sload)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n pl ->Ybe start pl ->Ya1 start ws ->Ydk h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yaj bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor -> (forall q u,reached(Yh guestFn_op_sload)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->w2n cm+40<=scratchStart ->(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32) ->Yl h ev 112=Word cm ->Yl h cm 32=Word target ->Yfv h bs target ->YbV h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhz bs pl bo tx log msg fence items cache ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcC start))YaF ->Yau(YLF pl)cache ->G h ->R h ->w2n rec+104<=w2n ev ->Yiq h ev rec ->YQT h rec bs pl rows n bo arr tx log builder msg fence first ev ->evaluate(Yh guestFn_op_sload,h)=(r,t) ->Yah r ->lower<=clock t ->G t/\R t/\YdX h t ev rec/\YiG h t ev rec.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Top Away Ptr Cell Key Cache Sep HeadNib InputGap Gh Rh Room Live Frames Run Good Time.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
destruct(YfhH h t bs pl rows n bo arr tx log builder msg fence first ev rec kb a b r M Links Ev Fr Room Kb K88 ltac:(lia)All Order Frames Live Run Good)as(Bank&Meter&Sites).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(Q:=fun y=>G y/\R y).
assert(Move:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y).
{ intros x y Mx Eq Dom Byte(Gx&Rx).
assert(Op:YlR x y).
{ refine(conj(f_equal snd Eq)(conj Dom(conj Byte _)));intros;now rewrite(f_equal fst Eq:memory y=memory x). }
exact(conj(YQs head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Op Gx) (YzW x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Op Rx)). }
assert(Post:Q t).
2:{ exact(conj(proj1 Post)(conj(proj2 Post)(conj Bank Meter))). }
refine(Y1j(Yh guestFn_op_sload)h Q Move YP8 _ M sload_checked r t(conj Gh Rh)Run _).
2:{ destruct r;exact Good||contradiction. }
intros site f args Ch Here x body ls rt o z Visit(Gx&Rx)En Body Flow.
pose proof(Y8 _ _ _ _ Visit)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(Sites site x Visit)))as Current.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
unfold YP8 in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:YAS f=true \/f=strlit "charge_gas").
{ unfold Yux in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:YcN f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q&I&E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
destruct(YDF _ h x ev rec M Fr site f args Stack Here x body ls rt o z At(conj Current(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))En Body Flow)as(_&Keys&LowW).
split.
{ refine(YwU head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z Mx Dom Byte _ _ LowW Gx).
- intros name In;apply Keys;apply in_or_app;now right.
- destruct En as(vs&_&Lookup&_);rewrite(proj1 Mx)in Lookup.
exact(YbM _ 7 f((proj1(forallb_forall _ _))stack_storage_key f(YCc f Stack))vs body ls rt Lookup(set_locals ls(dec_clock x))z o(proj1 Mx)Body). }
pose proof Rx as(_& (_&_&_&_&_& (top&_&_&_&Hp&A&Lim&_) &_) &_).
refine(YxN x z top top bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Rx _ _ Before After).
+constructor;[exact Hp|unfold Yn;rewrite Keys by(cbn;tauto);exact Hp|exact A|exact(conj(N.le_refl _)Lim)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|].
intros addr End;apply LowW;exact(N.le_trans _ _ _ End Lim).
+intros key In;destruct En as(vs&_&Lookup&_).
rewrite(proj1 Mx)in Lookup.
pose proof((proj1(forallb_forall _ _))stack_helpers_keep_rollback_counters key In)as Check.
exact(YbM key 7 f((proj1(forallb_forall _ _))Check f(YCc f Stack))vs body ls rt Lookup(set_locals ls(dec_clock x))z o(proj1 Mx)Body).
- destruct En as(vs&_&Lk&_);rewrite(proj1 Mx)in Lk.
exact(Move x z Mx(Yb3 8 f Ch vs body ls rt Lk(set_locals ls(dec_clock x))z o(proj1 Mx)Body)Dom Byte(conj Gx Rx)).
- apply bool_decide_spec in Ch;subst f.
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
destruct(Yxe guestFn_op_sload h x z site args body ls rt o kb(or_introl eq_refl)(proj1 M)Kb Fit Visit Here En Body Flow)as(Gl&Words).
destruct(Yfx4 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z prior kbuf address lo items kb Mx Gx Rx KeyHead K88 Kpl Order PL Gap After O BA Low Gl Dom Byte(or_intror(or_introl Words)))as(Gz&Rz&_).
exact(conj Gz Rz).
- apply bool_decide_spec in Ch.
assert(Quiet:YeU f=true)by(destruct Ch as[->|[->| ->]];vm_compute;reflexivity).
destruct(YcD _ _ _ _ _ _ _ _(proj1 Mx)Quiet En Body Flow)as(v& ->).
destruct(classic(f=strlit "get_storage"))as[->|Other].
+pose proof(YeF _ _ _ _ _ _ _ _ _ At Here En)as Enter.
pose proof(Ya7 _ _ _ _ _ _ _ _ Enter Run Body)as Bound.
exact(YfyV input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target site args body ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low(fun q u L=>All q u(Y8 _ _ _ _ L))Top Away Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Gh Rh Visit Here En Body ltac:(lia)).
+assert(Allowed:YIj f=true)by(destruct Ch as[->|[->|Bad]];[reflexivity|reflexivity|contradiction]).
destruct(YfxK head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b site f args body ls rt v M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(reached_root _ _))Order PL Gap After O BA Low Visit Here Allowed En Body(proj1 Current) (All _ _ At)Gx Rx)as(_&Gz&Rz&_).
exact(conj Gz Rz).
Qed.
End QbOb.
Module QbOc.
Import Qat.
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
Import Qzk QA1 Qup Qas QT Qap QJ QN SiteTracker.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
End QbOc.
Module QbOd.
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
Import QZ QT QU QaNS QaVS Qan Qaa Qah Qa6 Qbd Qbs QQ Qhz QJ Qg8 QaS QN QaWJ QaWK QaWH QaW0 QaW1 QaWL Qgn QG Qak QaA Qar QaoM.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Local Opaque guestAst evaluate_decls.
Lemma Yfyb {F}(s u:state 64 F)high:mapped s ->YZ s ->YaJ high(globals s) ->reached YcRM s Yev u ->exists ws,FLOOKUP(globals u)(strlit "ws")=Some(ValWord ws) /\high<=w2n ws.
Proof.
intros M A Floor Path;rewrite state_setup_shape in Path.
destruct(Ycll(panLang.Call(Some(None,None))(strlit "state_init")YFS)YcRr s Yev u eq_refl(proj1 M)eq_refl Path eq_refl)as(z&Init&Rest).
pose proof(Yclw z u(proj1(YI _ _ _ _ Init M))Rest)as<-.
destruct(YbP _ _ _ _ _ Init Logic.I)as(vs&pc&ls&rt&val&mid&Args&Look&Call&_& ->).
assert(Fn:FLOOKUP Yi(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(Yh guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
destruct(Ydsv(set_locals ls(dec_clock s))mid val M A Call)as(hp&ws&bs&item&_&_&_&_&_&In&Cache).
destruct Floor as(ptr&H&Low&_).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord ws))in In.
rewrite In in H;injection H as<-.
exists ws;exact(conj(proj1 Cache)Low).
Qed.
Theorem Yfyc input ctxt s0 k u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yev u ->exists pl ws,Ya u(strlit "pl")pl/\FLOOKUP(globals u)(strlit "ws")=Some(ValWord ws) /\w2n pl+136<=w2n ws.
Proof.
intros D start Path.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
assert(Mk:Yeg Yev=true)by reflexivity.
destruct(Ya3 _ _ _ _ Path)as[(Bad&_)|(q&en&Edge&Tail)];[discriminate Bad|].
assert(Site:reached QG.entry_call start q en)by(eapply reached_child;[apply reached_root|exact Edge]).
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L]end.
destruct(Yciu HostMemory _ start _ u _ M Site Tail Mk)as(d&c&At&Run&Suffix).
destruct(YcwZ input ctxt s0 k d c _ u D At Run Suffix Mk)as(si&pl&fin&key&b&Digit&Reach&Mb&F&Si&Obj&Gap&Key&Front&Room&Slice&Desc&Arena& (St&Pad&As&Ap&SL&PL) & (out&Out&OutRoom) & (n&m&N0&BoundN&M0&BoundM)).
destruct(YclF b u _ si pl Reach Mk Si Obj)as(R&Pv&Sv).
set(v:=set_var(strlit "pl")(ValWord pl)b)in*.
assert(W:Yqp v(w2n fin)YcZ YcY out)by(unfold Yqp;change(Yqp b(w2n fin)YcZ YcY out);unfold Yqp;auto 8).
pose proof(proj1 Desc)as Size.
destruct(YclH v u _ si pl _ _ _ _ Mb W Sv Pv As Ap ltac:(lia)ltac:(lia)ltac:(lia)R Mk)as(h&Rh&Mh&Wh&Sh&Ph&Kh).
destruct(Yclt h u _ si pl _ _ _ _ Mh Wh Sh Ph Rh Mk)as(db&Rdb&Mdb&Wdb&Sdb&Pdb&Memdb).
assert(Slots:forall a,w2n si<=w2n a ->w2n a+8<=w2n fin ->memory db a=memory b a).
{ intros a A B;rewrite Memdb;exact(Kh a A B). }
assert(Fit:w2n fin<dimword 64)by apply w2n_lt.
assert(Ndb:Yl db si 48=Word(n2w n))by(unfold Yl;rewrite Slots;[exact N0| |];rewrite Yq by lia;lia).
assert(Cdb:Yl db si 64=Word(n2w m))by(unfold Yl;rewrite Slots;[exact M0| |];rewrite Yq by lia;lia).
destruct(Yclu db u si n m _ _ _ _ _ Mdb Wdb Sdb Ndb BoundN Cdb BoundM As Ap ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Fit Rdb Mk)as(z&Rz&Mz& (Az&Fz&_) &Kz&Lz).
destruct(Yfyb z u _ Mz Az Fz Rz)as(ws&Wstate&Wfloor).
destruct(Yclv z u _ _ Mz Az Fz Rz Mk)as(last&Rest&Ml&Ll&Al&Fl&Kl).
pose proof(Yclw last u(proj1 Ml)Rest)as ->.
exists pl,ws;split;[unfold Ya;rewrite Ll,Lz by discriminate;exact Pdb|].
split;[exact Wstate|lia].
Qed.
End QbOd.
Module QbOe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QhL Qhr QbOd Qag QU Qan Qah Qafd Qg1 QaXm Qb23 Qb27 Qb26 QaX QbN QQ Qac Qai Qep Qaf QaZI QJ QaZH QN Qb25 QG QgP Qak.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import extra.
Definition Yfyd {F}(s:state 64 F)(pl:word 64):=exists ws,FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) /\ w2n pl+136<=w2n ws.
Lemma header_payload_world input ctxt s0 k h si pl:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yy7 h ->Ya h(strlit "si")si ->memory h si=Word pl ->Yfyd h pl.
Proof.
intros D start Root S Obj;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YeX _ _ _ _ _ _(proj1 header_scan_checked)C Root)as(st&At&Path).
destruct(Yei9 input ctxt s0 k st D At)as(i&payload&bs&Si&O&P&B&Fl&Rows).
pose proof Rows as(_&arr&n&Arr&Count&Bound&_).
destruct(header_binding_scan_data st h payload arr n(YN _ _ C _ _ At)P Arr Count ltac:(lia)Path)as(_&Mem&G&_&_&Loc).
unfold Ya in S,Si;rewrite Loc,Si in S;injection S as<-;rewrite Mem,O in Obj;injection Obj as<-.
destruct(Yfyc input ctxt s0 k st D At)as(p&ws&Hp&W&End).
unfold Ya in P,Hp;rewrite P in Hp;injection Hp as<-.
exists ws;rewrite G;auto.
Qed.
Theorem returned_payload_world input ctxt s0 k h bindings rt fin ret lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->reached QG.entry_call start Yy7 h ->QJ.entry_call h(strlit "payload_header")[Var Local(strlit "si")]YgG bindings rt ->let en:=set_locals bindings(dec_clock h)in evaluate(YgG,en)=(Some(panSem.Return ret),fin) ->exists si pl hdr,FLOOKUP(globals fin)(strlit "bs")=Some(ValWord hdr) /\Ya h(strlit "si")si/\Ya en(strlit "si")si/\w2n YG<=w2n si/\w2n si+96<=w2n pl/\memory fin si=Word pl/\Yfyd fin pl.
Proof.
intros D start Prior Saved Time To Act en Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(At:reached QG.entry_call start YgG en)by(eapply reached_child;[exact To|eapply bound_run;exact Act]).
pose proof(path_mapped _ _ _ _ M At)as Me.
destruct(Yei7 input ctxt s0 k h D To)as(hdr&si&pl&arr&n&Ptr&Cap&Table&Si&Obj&Low&Room&Arr&Count&Bound&Ord&Size&Values&Rows&Gap&Fit&PlOrder&Front&SiOrder&After).
assert(Fn:FLOOKUP Yi(strlit "payload_header")=Some([(strlit "si",One)],(YgG,One)))by(vm_compute;reflexivity).
assert(A:extra.OPT_MMAP(eval h)[Var Local(strlit "si")]=Some[ValWord si])by(cbn[extra.OPT_MMAP eval];rewrite Si;reflexivity).
destruct Act as(vs&Args&Lookup&_);rewrite A in Args;injection Args as<-.
assert(Param:Ya en(strlit "si")si)by(exact(ProofBatch0075.Qb26.YeiB h _ _ _ _ _ _ si(proj1(path_mapped _ _ _ _ M To))Fn Lookup)).
destruct(YeiA input ctxt s0 k h si pl D To Si Obj)as(bs&Block&Bfloor&FitB&row&cnt&Arow&Lcnt&Small&_&Ext&_).
rewrite Arr in Arow;injection Arow as<-;rewrite Count in Lcnt;injection Lcnt as Len.
assert(cnt=n)by(change(dimword 64)with 18446744073709551616 in Len;rewrite !N.mod_small in Len by lia;lia);subst cnt.
exists si,pl,bs;split;[rewrite(Yao _ _(proj1 QgP.block_pointer_after_init)(YgG,en)(proj1 Me)eq_refl _ _ Run);exact Block|].
split;[exact Si|split;[exact Param|split;[exact Front|split;[exact Gap|split]]]].
- destruct(memory h(si+n2w 8)%w)as[other]eqn:Other.
exact(proj1(Ycx4 input ctxt s0 k _ fin hdr si pl arr n ret lower si pl other D At Ptr Cap Table Param Obj Low Room Arr Count ltac:(lia)Ord Size Values(conj Obj Other)Front ltac:(lia)SiOrder Prior Saved Run Time)).
- destruct(header_payload_world input ctxt s0 k h si pl D To Si Obj)as(ws&W&End).
exists ws;rewrite(Yao _ _(proj1 ws_pointer_after_init)(YgG,en)(proj1 Me)eq_refl _ _ Run).
exact(conj W End).
Qed.
Theorem hash_payload_world input ctxt s0 k site lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock site ->reached QG.entry_call start YqJ site ->exists si pl hdr,FLOOKUP(globals site)(strlit "bs")=Some(ValWord hdr) /\Ya site(strlit "si")si/\w2n YG<=w2n si/\w2n si+96<=w2n pl/\memory site si=Word pl/\Yfyd site pl.
Proof.
intros D start Prior Saved Cut Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(YeX _ _ _ _ _ _ header_hash_binding_route(proj1 M)Root)as(h&To&q&b& [= <-] &Bind&q2&u& [= <-] &Sk&_& <-).
assert(E:evaluate(panLang.Skip,b)=(None,u))by(inversion Sk;subst;assumption).
rewrite evaluate_eqn in E;injection E as<-.
destruct(Ymq[seq_second]Ycql _ _ _ _ _ YqJ h b header_hash_binding_route(proj1(path_mapped _ _ _ _ M To))Bind)as(pc&ls&rt&rv&fin&Act&Run& ->).
assert(Fn:FLOOKUP Yi(strlit "payload_header")=Some([(strlit "si",One)],(YgG,One)))by(vm_compute;reflexivity).
destruct Act as(vs&Args&Look&Tick);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1(path_mapped _ _ _ _ M To))Fn Look)as ->.
destruct(returned_payload_world input ctxt s0 k h ls rt fin rv lower D Prior Saved Cut To(ex_intro _ vs(conj Args(conj Look Tick)))Run)as(si&pl&hdr&Block&Si&En&Front&Gap&Obj&World).
exists si,pl,hdr;split;[exact Block|].
split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Si|exact(conj Front(conj Gap(conj Obj World)))].
Qed.
End QbOe.
Module QbOf.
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
Import QaD QcD Qju QbFl QbOK QfK Qas QT QZl QzU Qvo Qyg QaE QeR Qp9 QJ QbR Qbh QaJ QN Qau Qat Qcr.
Open Scope N_scope.
Definition YlC(pl bs msg:word 64)item:=forall c k,YV item c k -> (w2n pl+64<=w2n c/\ w2n c+k<=w2n bs) \/w2n msg+176<=w2n c.
Definition Yfye {F}(s:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo item:=exists prior L r b len c k,YsC s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior/\ YgF prior(Yo r) /\lo<=w2n(Yo r) /\ YbN s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo L/\ List.In r L/\YV r b len/\YV item c k/\ w2n msg+176<=w2n c/\lo<w2n c+k/\~YU b len c k.
Lemma Yfyf {F}(s:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo item:Yks s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+72<=w2n fence ->YlC pl bs msg item -> ~Yfye s bs pl rows n bo arr tx log buf address msg fence first lo item ->exists L,YbN s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo L/\ Yhz bs pl bo tx log msg fence L item.
Proof.
intros Live PL BL LT LB BF Loc No.
destruct(YfZV s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo Live)as(L&Rows&Registered).
pose proof Rows as(_& (_&_&_&_&_& (hp&old&fresh&warm&Lay) &_&Ext&_) &_).
pose proof Lay as(_&_&_&BT&TF&FM&MF&FH&_).
exists L;split;[exact Rows|].
intros b len c k Own Seg. pose proof(Loc c k Seg)as Where.
destruct Own as[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|(r&I&S)]]]]]]];try solve[unfold YU;lia].
destruct(proj1(proj1(Ext hp old fresh warm Lay))r(in_or_app _ _ _(or_introl I)))as((Base&Width&Wide&Rep) &Away).
pose proof(YcE s hp _ _ _ _ Rep Base Wide b len S)as(Min&Positive&End).
assert(Early:YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first(n2w 88)(w2n bs+80-88))by(left;left;right;right;right;right;right;split;reflexivity).
specialize(Away _ _ _ _ Early S). unfold YU in Away;change(w2n(n2w 88:word 64))with 88 in Away.
destruct Where as[EarlyCache|Late];[unfold YU;lia|].
destruct(Registered r I)as(Low&prior&Prev&Reg).
assert(H:w2n(Yo r)<=w2n b).
{ destruct Rep as(_&_&_&_&_&pos&next&live&slots& ((Rn&Ro&_) &Rk&_) &_).
destruct S as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia. }
destruct(classic(YU b len c k))as[Yes|Bad];[exact Yes|].
exfalso;apply No;exists prior,L,r,b,len,c,k.
refine(conj Prev(conj Reg(conj Low(conj Rows(conj I(conj S(conj Seg(conj Late(conj _ Bad))))))))).
unfold YU in Bad;lia.
Qed.
Lemma Yfyg {F}(start s:state 64 F)bs pl rows n bo arr tx log builder msg fence first ws item:YbY s bs ws item ->sourceBase<=w2n ws ->Ya1 start ws -> (forall kb,FLOOKUP(globals s)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=w2n ws) ->Yak s bs pl rows n bo arr tx log builder msg fence first ->forall kb,FLOOKUP(globals s)YeE=Some(ValWord kb) ->YbV s ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Cache Low Work Keys(hp&old&fresh&warm&Layout)kb At.
specialize(Keys kb At).
pose proof Layout as(H&A&Cap&BT&TF&FM&MF&FH&_&_&_&_&_&Gr&_).
assert(Span:forall b len,YoH ws item b len ->w2n ws<=w2n b/\w2n b+len<=w2n bs).
{ intros b len Seg;split.
- destruct Seg as[(-> &_)|S];[lia|].
pose proof Cache as(_&_&_&Gap&Ready).
pose proof(YuG s bs item Ready b len S);lia.
- exact(proj2(proj2(Yl7 s bs ws item Low Cache b len Seg))). }
split.
- exists hp;split;[exact H|split;[exact A|split;[exact Cap|split;[exact Low|]]]].
exact(Yjd s s bs hp ws item Cache ltac:(lia)eq_refl eq_refl eq_refl(fun _ _ _ _ _=>eq_refl)).
- split.
+intros b len S;destruct(Span b len S);pose proof(Yk3 bs ltac:(lia));left;lia.
+split.
*intros b len S;destruct(Span b len S);right;lia.
*exists hp,old,fresh,warm;split.
{ exact(Ysg s s bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm Layout H A(conj(N.le_refl _)Cap)eq_refl eq_refl eq_refl eq_refl(fun _ _=>eq_refl)). }
intros r I b len c k S T.
destruct(Span b len S).
destruct(proj1 Gr r I)as((Base&Width&Stride&Rep) &Away).
destruct(YcE s hp _ _ _ _ Rep Base Stride c k T)as(B&Min&End).
assert(Early:YS bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))by(left;left;right;right;right;right;right;split;reflexivity).
specialize(Away _ _ _ _ Early T).
unfold YU in Away;change(w2n(n2w 88:word 64))with 88 in Away.
left;lia.
Qed.
Lemma Yfyh {F}(s:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo ws item:YbY s bs ws item ->sourceBase<=w2n ws ->w2n pl+64<=w2n ws ->w2n bs<=w2n msg ->YlC pl bs msg item/\~Yfye s bs pl rows n bo arr tx log buf address msg fence first lo item.
Proof.
intros Cache Low PW BM.
assert(R:forall b len,YV item b len ->w2n pl+64<=w2n b/\w2n b+len<=w2n bs).
{ intros b len Seg.
pose proof(Yl7 s bs ws item Low Cache b len(or_intror Seg))as(_&_&End).
pose proof Cache as(_&_&_&Gap&Ready).
pose proof(YuG s bs item Ready b len Seg);lia. }
split;[intros b len S;left;exact(R b len S)|].
intros(_&_&_&_&_&c&k&_&_&_&_&_&_&Seg&Late&_).
specialize(R c k Seg);lia.
Qed.
Local Opaque evaluate Yi guestAst.
End QbOf.
Module QbOg.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QaWd Qr9 QaWc QaS Qaa.
Import QaXC QaQ QAr QaVZ.
Open Scope N_scope.
  Definition Yfyi {F}(s:state 64 F)ws bs lo hi bound kinds live child:=memory s(ws+n2w 24)%w=panSem.Word child/\ N.max(w2n ws+40)(w2n bound)<=w2n(bs:word 64) /\ Ykp s bound lo hi kinds live/\ YEj 0(w2n ws+40)kinds live/\ YfX live child/\hi<=w2n ws.
Definition Yfyj(ws:word 64)lo hi kinds live:footprint:=fun a=>a=(ws+n2w 24)%w \/cells(Ylx kinds live)a \/cells(YMN lo hi kinds live)a.
Lemma Yfyk {F}(s t:state 64 F)ws bs lo hi bound kinds live child:Yfyi s ws bs lo hi bound kinds live child ->FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) ->YaJ(w2n bs)(globals t) ->FLOOKUP(globals t)(strlit "ws")=Some(ValWord ws) -> (forall a,Yfyj ws lo hi kinds live a ->memory t a=memory s a) ->YsU t ws bs lo hi.
Proof.
intros(Root&Fit& (Blocks&Graph&Values) &Sep&In&End)B Alloc W Keep.
refine(YcoQ t ws bs bound kinds live child lo hi B Alloc W _ Fit _ Sep In End).
- rewrite Keep;[exact Root|now left].
- split;[exact Blocks|split].
+apply(holds_local _(memory s) (memory t));[intros a C;apply Keep;right;left;exact C|exact Graph].
+apply(holds_local _(memory s) (memory t));[intros a C;apply Keep;right;right;exact C|exact Values].
Qed.
Import QgL QyY.
Lemma Yfyl {F}(s:state 64 F)ws bs lo hi bound kinds live child a:Yfyi s ws bs lo hi bound kinds live child ->Yfyj ws lo hi kinds live a ->w2n a=w2n ws+24 \/ (w2n ws+40<=w2n a/\w2n a+8<=w2n bound).
Proof.
intros(_&Fit& ((Layout&_) &_) &Sep&_)Cell.
pose proof(w2n_lt bs)as Max.
assert(Lower:forall node,live node ->w2n ws+40<=w2n node).
{ intros node In;destruct(Sep node In)as[Bad|A];[|exact A].
destruct(kinds node);cbn[Yc6]in Bad;lia. }
destruct Cell as[->|Fields];[left;apply Yq;lia|right].
destruct Fields as[(node&In& [->|Edge])|(node&off&In&At&Either)].
- specialize(Layout node In);specialize(Lower node In);destruct(kinds node);cbn[Yc6]in Layout;lia.
- specialize(Layout node In);specialize(Lower node In).
destruct(kinds node);cbn[Yc6]in Layout;try contradiction.
+subst a;rewrite Yq by lia;lia.
+destruct Edge as(i&Small& ->);unfold slot_address;rewrite Yq by lia;lia.
- specialize(Layout node In);specialize(Lower node In).
assert(B:off+16<=Yc6(kinds node)).
{ destruct(kinds node);cbn[YU3]in At;try discriminate At;injection At as<-;cbn[Yc6];lia. }
destruct Either as[->| ->];rewrite Yq by lia;lia.
Qed.
End QbOg.
Module QbOh.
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
Import QN QT Qax QQ QaQ Qad Qaa QiF Qef Qbg Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qnj.
Import Qha QgV Qae Qkl Qkb Qab.
Import alignment.
Import QiP.
Import QmI Qok.
Import Qpi Qpj.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QoC Qek Qp4 Qkk Qde QrA Qth QAp QzI Qnl Qfn QZ QaT QaNU Qcq Qag QcB QaB.
Definition Yfym:record_table:={|record_offset:=32;record_key_size:=32;record_stride:=32;record_half:=32|}.
Definition Yfyn:=Seq(Ymm(strlit "bs")80)YB7.
Definition Yfyo:=DecCall(strlit "t")One(strlit "htab_new")(YI6 32 32) (Seq(YboG(strlit "ws")Yfym)Yfyn).
Example world_cache_initializer:YcRR=Seq(Store(YRF(strlit "ws")(n2w 24))(Var Local(strlit "root")))Yfyo.
Proof. reflexivity. Qed.
Theorem Yfyp {F}(s t:state 64 F)ws tab ret:mapped s ->Yn s tab ->aligned 3 tab ->sourceBase<=w2n tab ->w2n tab<=w2n Yy ->FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->w2n ws+40<=w2n tab ->evaluate(Yfyo,s)=(Some(panSem.Return ret),t) ->exists block final base,mapped block/\YCS block ws tab base Yfym/\ Yn block base/\aligned 3 base/\w2n base<=w2n Yy/\ evaluate(Yfyn,block)=(Some(panSem.Return ret),final) /\Yj t=Yj final.
Proof.
intros M H Al Low Hi Ws Old Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&p&ls&rt&v&mid&last&Args&Look&New&Body& ->).
cbn[YI6 extra.OPT_MMAP eval]in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of New with evaluate(_,?en)=_=>set(entry:=en)in*end.
destruct(Y6v entry mid tab 32 32 32 v M H Low Hi Al ltac:(vm_compute;reflexivity)eq_refl eq_refl New)as(-> &base&Created).
lazymatch type of Body with evaluate(_,?en)=_=>set(st:=en)in*end.
destruct(YaG(YboG(strlit "ws")Yfym)Yfyn st last ret eq_refl Body)as(block&Store&Rest).
assert(Name:FLOOKUP(globals st)(strlit "ws")=Some(ValWord ws)).
{ change(FLOOKUP(globals mid)(strlit "ws")=Some(ValWord ws));rewrite(Yao _ _ world_state_unchanged_by_tables(Yh guestFn_htab_new,entry)(proj1 M)eq_refl _ _ New);exact Ws. }
destruct(YboH st block ws(strlit "ws")tab base 40 Yfym Name(YaS _ _ _)ltac:(reflexivity)Old Created Store)as(Layout&Gl&_).
exists block,last,base;split;[exact(YI _ st _ _ Store(YI _ entry _ _ New M))|];split;[exact Layout|split;[unfold Yn;rewrite Gl;exact(proj1 Created)|]].
split;[exact(proj1(proj2 Created))|split;[exact(proj2(proj1(proj2(proj2 Created))))|auto]].
Qed.
Import Qdn.
Theorem Yfyq {F}(s t:state 64 F)ws tab ret:mapped s ->Yn s tab ->aligned 3 tab ->sourceBase<=w2n tab ->w2n tab<=w2n Yy ->FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->w2n ws+40<=w2n tab ->evaluate(Yfyo,s)=(Some(panSem.Return ret),t) ->exists bs,FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\ FLOOKUP(globals t)(strlit "ws")=Some(ValWord ws) /\YCS t ws tab bs Yfym.
Proof.
intros M H Al Low Hi W Old Run.
destruct(Yfyp s t ws tab ret M H Al Low Hi W Old Run)as(block&final&bs&Mb& ((D&Slot) &Gap&Empty) &Ptr&A&Cap&Rest&Exit).
destruct(YaG(Ymm(strlit "bs")80)YB7 block final ret eq_refl Rest)as(b&Alloc&Fields).
destruct(Ytu block b _ 80 bs(proj1 Mb)Ptr Cap eq_refl Alloc)as(_&_&_&G).
assert(OldWords:forall a,w2n a+8<=w2n bs ->memory t a=memory block a).
{ intros a Range;change(memory(Yj t)a=memory block a);rewrite Exit.
apply(YcRO(strlit "bs")80 YB7 ltac:(discriminate)eq_refl YboC block final a ret Mb);[exists bs;auto|exact Rest]. }
exists bs;split.
- change(FLOOKUP(globals(Yj t))(strlit "bs")=Some(ValWord bs));rewrite Exit;change(FLOOKUP(globals final)(strlit "bs")=Some(ValWord bs)).
rewrite(Yao _ _ block_state_unchanged_by_tables(YB7,b)(proj1(YI _ _ _ _ Alloc Mb))initialized_block_key_frame _ _ Fields);change(FLOOKUP(globals b)(strlit "bs")=Some(ValWord bs));rewrite G,FLOOKUP_UPDATE;reflexivity.
- split;[rewrite(Yao _ _ world_state_unchanged_by_tables(Yfyo,s)(proj1 M)eq_refl _ _ Run);exact W|].
assert(Dom:memaddrs t=memaddrs block).
{ change(memaddrs(Yj t)=memaddrs block);rewrite Exit;exact(proj1(evaluate_invariants _ _ _ _ Rest)). }
split;[split;[now rewrite Dom|unfold Yl in*;rewrite OldWords;[exact Slot|change(w2n(ws+n2w 32)%w+8<=w2n bs);rewrite Yq by(pose proof(w2n_lt bs);lia);lia]]|].
split;[exact Gap|apply(YQC block t bs bs tab _ _ _ Empty(N.le_refl _)Dom)].
intros off Fit;unfold Yl;apply OldWords;rewrite Yq by(pose proof(w2n_lt bs);lia);lia.
Qed.
End QbOh.
Module QUp.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import panLang.
Import Qbq QaB QbOg QT Qag QU QaO Qfn QQ QaVs QaNY QaS QaWd QHC Qo3 QaWg Qae Qar Qad QaX9 QbOh QaXD QaWf.
Open Scope N_scope.
Local Opaque evaluate.
Definition Yfyr {F}(s:state 64 F)ws bs lo hi:=exists tab bound kinds live child,memory s(ws+n2w 32)%w=panSem.Word tab/\w2n tab+88<=w2n bs/\ w2n bound<=w2n tab/\Yfyi s ws bs lo hi bound kinds live child.
Theorem state_init_places_forest_before_cache {F}(s t:state 64 F) (ws fp sp db hash descriptors:word 64)n lo hi ret:mapped s ->YaH s ws fp sp ->YbD ws fp sp ->YoM s db descriptors n lo hi ->w2n descriptors+16*n<=w2n ws ->hi<=w2n ws ->Ya s(strlit "nodedb")db ->Ya s(strlit "state_root")hash ->evaluate(Yh guestFn_state_init,s)=(Some(panSem.Return ret),t) ->exists bs,FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\Yfyr t ws bs lo hi.
Proof.
intros M Arena Order Db Extent Cap DbWord Hash Run.
destruct(YcnB s t ws db hash descriptors n lo hi ret M(proj1 Arena)(proj1(proj2 Order))Extent DbWord Hash Db Run)as(en&decoded&value&post&closed&_&DB&H&Owned&Decode&Map&Frame&Room&Ws&DbCell&LocalRoot&MapPost&Mem&G&Finish&FinalMem&FinalG).
set(base:=Yac ws(n2w 40))in*.
destruct(Frame fp sp Arena Order)as(Old&Ord).
destruct(YcoN en decoded base fp sp db hash descriptors n lo hi value Map Old Ord Owned ltac:(lia)ltac:(lia)DB H Decode)as(bound&kinds&live&root& -> &Alloc&Forest&Sep&In).
assert(W:YaJ(w2n ws+40)(globals post)).
{ rewrite G.
destruct(YcRa en decoded base fp sp _ Map Old Ord Decode)as(top&Ptr&Grow&Limit).
exists top;split;[exact Ptr|lia]. }
assert(A:YaJ(w2n bound)(globals post))by(rewrite G;exact Alloc).
assert(Post:Ya post(strlit "root")root)by exact LocalRoot.
assert(Where:FLOOKUP(globals post)(strlit "ws")=Some(ValWord ws)).
{ rewrite G;destruct decoder_keeps_ws as(Closed&Check).
rewrite(Yao _ _ Closed(Yh guestFn_decode_witness_to_mpt,en) (proj1 Map)Check _ _ Decode);exact Ws. }
assert(Graph:Ykp post bound lo hi kinds live)by(unfold Ykp;rewrite Mem;exact Forest).
destruct(YcnA post closed bound ws root(w2n base)lo hi kinds live ret MapPost A W Where Post Room Graph Sep Finish)as(Stored&FinalForest&Keeps).
assert(Floor:YaJ(N.max(w2n ws+40)(w2n bound))(globals post)).
{ destruct W as(h&Heap&WH&Limit);destruct A as(h' &OldHeap&Bound&_).
rewrite Heap in OldHeap;injection OldHeap as<-.
exists h;split;[exact Heap|lia]. }
destruct(YcoS post closed _ ret MapPost Floor Finish)as(bs&Bs&Older&Backed).
destruct(YwS _ YcRp(Yh guestFn_decode_witness_to_mpt)eq_refl en decoded _ Map(ex_intro _ _(ex_intro _ fp(ex_intro _ sp(conj Old Ord))))Decode Logic.I)as(tab&f&p&AP&O).
destruct O as(TabLow&TabMax&_&_&_&Al&_).
destruct Floor as(front&HTab&Fit&_);rewrite G,(proj1 AP)in HTab;injection HTab as<-.
rewrite world_cache_initializer in Finish.
destruct(YaG(Store(YRF(strlit "ws")(n2w 24))(Var Local(strlit "root")))Yfyo post closed ret eq_refl Finish)as(store&First&Rest).
destruct(Ybr _ _ _ _ First)as(_&Gl).
destruct(Yfyq store closed ws tab ret(YI _ _ _ _ First MapPost)ltac:(unfold Yn;rewrite Gl,G;exact(proj1 AP))Al TabLow TabMax ltac:(rewrite Gl;exact Where)ltac:(lia)Rest)as(block&B&_& (_&Slot) &Gap&_).
rewrite Bs in B;injection B as<-.
exists bs;split;[rewrite FinalG;exact Bs|].
exists tab,bound,kinds,live,root.
split;[rewrite FinalMem;exact Slot|split;[exact Gap|split;[lia|]]].
split;[rewrite FinalMem;exact Stored|split;[exact Older|split]].
- unfold Ykp;rewrite FinalMem;exact FinalForest.
- split;[|exact(conj In Cap)].
intros node Live;destruct(Sep node Live)as[Prev|Next];[now left|right;lia].
Qed.
End QUp.
Module QbOi.
Import Base.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QUp Qdd QTP QT QU QaY QQ QaVs Qg8 QN Qae QaA Qar Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Definition witness_root_body:=Yh guestFn_decode_witness_to_mpt.
Theorem setup_cache_bound {F}(s t:state 64 F) (hp db descriptors:word 64)n lo hi:mapped s ->YZ s ->Yn s hp ->w2n hp<=w2n Yy ->hi<=w2n hp ->w2n descriptors+16*n<=w2n hp ->Ya s(strlit "nodedb")db ->YoM s db descriptors n lo hi ->evaluate(discard "state_init"YFS,s)=(None,t) ->exists bs,FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\Yfyr t hp bs lo hi.
Proof.
intros M(base&fp&sp&Arena&Ord)Hp Top Hi Descs Db Owner Run.
assert(base=hp)by(pose proof(proj1 Arena)as H;rewrite Hp in H;now injection H).
subst base.
destruct(YbP _ _ _ _ _ Run Logic.I)as(args&pc&ls&rt&val&u&Args&Look&Call&_& ->).
pose proof Args as ActualArgs.
cbn[YFS extra.OPT_MMAP]in Args.
change(eval s(Var Local(strlit "nodedb")))with(FLOOKUP(locals s)(strlit "nodedb"))in Args.
change(eval s(Var Local(strlit "codedb")))with(FLOOKUP(locals s)(strlit "codedb"))in Args.
rewrite Db in Args;cbn[option.OPTION_BIND]in Args.
destruct(eval s(YjY(strlit "parent")32))as[h|]eqn:H in Args;[|discriminate Args].
destruct(YgT _ _ _ H)as(hash& ->).
destruct(FLOOKUP(locals s)(strlit "codedb"))as[c|]eqn:C in Args;[|discriminate Args].
injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)], (Yh guestFn_state_init,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look.
destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
exact(state_init_places_forest_before_cache entry u hp fp sp db hash descriptors n lo hi val M Arena Ord Owner Descs Hi eq_refl eq_refl Call).
Qed.
End QbOi.
Module QbOj.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QUp QbOi QaXC QZ QU QaNT QaNS Qbg Qaa Qbd QaY QQ QaWO Qhz QJ Qg8 QaWN QN QaWK QaWH QaXF QaNL Qae QaVb Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Lemma witness_workspace_frontier {F}(s:state 64 F)low st pad out:Yqp s low st pad out ->exists hp,Yn s hp/\sourceBase<=w2n hp<=w2n Yy/\low<=w2n hp/\w2n hp mod 8=0.
Proof.
intros((hp&fp&sp& (Hp&_) &Base&_&_&_&_&Al&_) & (q&Q&Floor&Top) &_).
rewrite Hp in Q;injection Q as<-.
apply aligned_iff in Al.
exists hp;exact(conj Hp(conj(conj Base Top)(conj Floor Al))).
Qed.
Theorem setup_places_cache_after_forest {F}(s u:state 64 F) (si descriptors st pad out:word 64)n m lo hi high p:mapped s ->Yqp s high st pad out ->Ya s(strlit "si")si ->Yl s si 40=panSem.Word descriptors ->Yl s si 48=panSem.Word(n2w n) ->Yl s si 64=panSem.Word(n2w m) ->n<1073741824 ->m<1073741824 ->YG2 s descriptors n lo hi ->sourceBase<=w2n si ->hi<=high ->w2n descriptors+16*n<=high -> (0<n ->w2n si+96<=w2n descriptors) ->aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n si ->w2n pad+136<=w2n si ->w2n out+32<=w2n si ->w2n si+96<=high ->reached(YcR8(strlit "nodedb"))s p u ->Yeg p=true ->exists finish ws bs,reached YcRr finish p u/\code finish=Yi/\ FLOOKUP(globals finish)(strlit "bs")=Some(ValWord bs) /\ FLOOKUP(globals finish)(strlit "ws")=Some(ValWord ws) /\Yfyr finish ws bs lo hi.
Proof.
intros M W Si Ptr N Code SmallN SmallM Rows InputBase Hi Extent Older As Ap St Pad Out Size At Marker.
destruct(witness_workspace_frontier _ _ _ _ _ W)as(tab&Tab&TabRange&High&Al).
pose proof(proj2(proj2 W))as Scratch;destruct Scratch as(StG&PadG&OutG).
rewrite database_bindings_shape in At.
destruct(setup_database_binding s u(strlit "nodedb")40 _ p(proj1 M)Marker At)as(pc&ls&rt&val&t&Entry&Run&R1).
destruct(Ycm0 s t si descriptors tab st pad out 40 n lo hi pc ls rt val M Si Ptr N SmallN ltac:(lia)Rows Tab TabRange Al StG PadG OutG As Ap ltac:(intro Positive;specialize(Older Positive);repeat split;lia)ltac:(lia)Entry Run)as(-> &Owner).
lazymatch type of R1 with reached _ ?v _ _=>set(b:=v)in*end.
destruct(YcRL s t si 40 n(w2n si)high st pad out(strlit "nodedb")pc ls rt(ValWord tab)M W Si N SmallN As Ap St Pad Out Entry Run)as(Mb&Wb&Frame&Locals).
assert(Sib:Ya b(strlit "si")si)by(unfold Ya;rewrite Locals by discriminate;exact Si).
assert(Count:Yl b si 64=panSem.Word(n2w m)).
{ unfold Yl;rewrite Frame;[exact Code| |];rewrite Yq by(pose proof(w2n_lt tab);lia);lia. }
destruct(witness_workspace_frontier _ _ _ _ _ Wb)as(codebase&Base&CodeRange&CodeHigh&CodeAlign).
pose proof(proj2(proj2 Wb))as ScratchB;destruct ScratchB as(StB&PadB&OutB).
destruct(setup_database_binding b u(strlit "codedb")56 _ p(proj1 Mb)Marker R1)as(pc2&ls2&rt2&codevalue&t2&Entry2&Run2&R2).
pose proof(Ycm1 b t2 si tab descriptors codebase st pad out n m lo hi pc2 ls2 rt2 codevalue Mb Sib Base CodeRange CodeAlign Count SmallM StB PadB OutB As Ap ltac:(lia)ltac:(lia)ltac:(lia)ltac:(intro Positive;specialize(Older Positive);repeat split;lia)ltac:(lia)Owner Entry2 Run2)as Owner2.
lazymatch type of R2 with reached _ ?v _ _=>set(z:=v)in*end.
assert(Mz:mapped z)by exact(YI _ _ _ _ Run2 Mb).
pose proof(YcRK b t2 high st pad out _ pc2 ls2 rt2 codevalue(strlit "codedb")Mb Wb Entry2 Run2)as Wz.
destruct(witness_workspace_frontier _ _ _ _ _ Wz)as(hp&Hp&HpRange&HpHigh&_).
assert(DbZ:Ya z(strlit "nodedb")tab).
{ apply Yat;[discriminate|].
unfold Ya;change(FLOOKUP(locals b)(strlit "nodedb")=Some(ValWord tab)).
apply YaS. }
rewrite state_setup_shape in R2.
destruct(Ycll(discard "state_init"YFS)YcRr z p u eq_refl(proj1 Mz)eq_refl R2 Marker)as(finish&Init&Rest).
destruct(setup_cache_bound z finish hp tab descriptors n lo hi Mz(proj1 Wz)Hp(proj2 HpRange)ltac:(lia)ltac:(lia)DbZ Owner2 Init)as(bs&Bs&Bound).
destruct(YcoU z finish hp tab descriptors n lo hi Mz(proj1 Wz)Hp(proj2 HpRange)ltac:(lia)ltac:(lia)DbZ Owner2 Init)as(en&last&hash&root&_&_&_&_&_&_&block&Forest&_).
destruct(YcoR finish hp block lo hi Forest)as(_&_&_&_&Ws&_).
exists finish,hp,bs;exact(conj Rest(conj(proj1(YI _ _ _ _ Init Mz))(conj Bs(conj Ws Bound)))).
Qed.
End QbOj.
Module QbOk.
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
Import QUp QbOj QZ QaNS QaVS Qan Qaa Qah Qa6 Qbd Qbs QaVu QQ QJ QN QaWJ QaW0 QaW1 QaWL QaoO QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Local Opaque guestAst evaluate_decls.
Theorem initialized_cache_placement input ctxt s0 k u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yev u ->exists ws bs lo hi,88<=lo/\ FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) /\ FLOOKUP(globals u)(strlit "ws")=Some(ValWord ws) /\Yfyr u ws bs lo hi.
Proof.
intros D start Path.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
assert(Mk:Yeg Yev=true)by reflexivity.
destruct(Ya3 _ _ _ _ Path)as[(Bad&_)|(q&en&Edge&Tail)];[discriminate Bad|].
assert(Site:reached QG.entry_call start q en)by(eapply reached_child;[apply reached_root|exact Edge]).
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L]end.
destruct(Yciu HostMemory _ start _ u _ M Site Tail Mk)as(d&c&At&Run&Suffix).
destruct(Ydt3 input ctxt s0 k d c _ u D At Run Suffix Mk)as(si&pl&fin&key&b&Reach&Mb&F&Si&Obj&Gap&Key&Front&Room&Desc&Arena& (St&Pad&As&Ap&SL&PL) & (out&Out&OutStart&OutRoom) & (n&m&N0&BoundN&M0&BoundM) &SiSpan&DigitFit& (lo&arr&count&Lo&Rows&Extent)).
destruct(YclF b u _ si pl Reach Mk Si Obj)as(R&Pv&Sv).
set(v:=set_var(strlit "pl")(ValWord pl)b)in*.
assert(W:Yqp v(w2n fin)YcZ YcY out)by(unfold Yqp;change(Yqp b(w2n fin)YcZ YcY out);unfold Yqp;auto 8).
pose proof(proj1 Desc)as Size.
destruct(YclH v u _ si pl _ _ _ _ Mb W Sv Pv As Ap ltac:(lia)ltac:(lia)ltac:(lia)R Mk)as(h&Rh&Mh&Wh&Sh&Ph&Kh).
destruct(Yclt h u _ si pl _ _ _ _ Mh Wh Sh Ph Rh Mk)as(db&Rdb&Mdb&Wdb&Sdb&Pdb&Memdb).
assert(Slots:forall a,w2n si<=w2n a ->w2n a+8<=w2n fin ->memory db a=memory b a).
{ intros a A B;rewrite Memdb;exact(Kh a A B). }
assert(Fit:w2n fin<dimword 64)by apply w2n_lt.
assert(Ndb:Yl db si 48=Word(n2w n))by(unfold Yl;rewrite Slots;[exact N0| |];rewrite Yq by lia;lia).
assert(Cdb:Yl db si 64=Word(n2w m))by(unfold Yl;rewrite Slots;[exact M0| |];rewrite Yq by lia;lia).
assert(Base:sourceBase<=w2n si)by(assert(B0:sourceBase<=w2n YG)by(vm_compute;discriminate||reflexivity);lia).
pose proof(Ycl4 b db si arr fin count lo ltac:(lia)Extent Slots Rows)as(Small&RowPtr&RowCount&RowData&RowOrder).
destruct(setup_places_cache_after_forest db u si arr YcZ YcY out count m lo(w2n si) (w2n fin)Yev Mdb Wdb Sdb RowPtr RowCount Cdb Small BoundM RowData Base ltac:(lia)Extent RowOrder As Ap ltac:(lia)ltac:(lia)ltac:(lia)SiSpan Rdb Mk)as(finish&ws&bs&Route&Code&Bs&Ws&Bound).
pose proof(Yclw finish u Code Route)as Equal;subst finish.
exists ws,bs,lo,(w2n si);split;[|exact(conj Bs(conj Ws Bound))].
eapply N.le_trans;[|exact Lo];vm_compute;discriminate.
Qed.
End QbOk.
Module Qhe.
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
Import QUp QbOg QbOk QcA Qah Qg1 QeT QaX QQ Qac QaZI QJ Qaj QaWd Qdb QN QG.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.
Definition Ycm {F}(s:state 64 F)ws bs:=exists lo hi,88<=lo/\Yfyr s ws bs lo hi.
Theorem header_cache_placement input ctxt s0 k h:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yy7 h ->forall ws bs,FLOOKUP(globals h)(strlit "ws")=Some(ValWord ws) ->FLOOKUP(globals h)(strlit "bs")=Some(ValWord bs) ->Ycm h ws bs.
Proof.
intros D start Site.
assert(M:mapped start).
{ split.
- change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D).
- change(memaddrs s0=ordinaryDomain);exact(YQ guestAst _ s0 D). }
destruct header_scan_checked as(U&Check&Read).
destruct(YeX _ _ _ _ _ _ U(proj1 M)Site)as(st&Origin&Route).
pose proof(path_mapped _ _ _ _ M Origin)as Ms.
destruct(YfS _ _ _ _ _(YtS _ _ _ _ _ _ _ U Check(proj1 Ms)Route))as(t&Run&Mg).
pose proof(YgH _(@Yh3 _)_ Read _ _ _(proj1 Ms)Run)as Same.
assert(Gl:globals h=globals st)by(rewrite<-(f_equal snd Mg:globals t=globals h);exact(f_equal snd Same)).
assert(Mem:memory h=memory st)by(rewrite<-(f_equal fst Mg:memory t=memory h);exact(f_equal fst Same)).
intros ws bs W B;rewrite Gl in W,B.
destruct(initialized_cache_placement input ctxt s0 k st D Origin)as(w&b&lo&hi&Low&Name&Ptr&Bound).
rewrite W in Ptr;injection Ptr as<-;rewrite B in Name;injection Name as<-.
exists lo,hi;split;[exact Low|].
unfold Yfyr,Yfyi,QaWd.Ykp in*;rewrite Mem;exact Bound.
Qed.
End Qhe.
Module QE5.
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
Import Qju QbOK Qas QZ QT QZl QzU Qvo QaG QaE Qf8 QoL QJ QbR QaJ Qat Qcr QbOf Qhe.
Open Scope N_scope.
  Definition storage_layout {F}(start s:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo kb:=exists ws item L,Ya1 start ws/\w2n pl+64<=w2n ws/\ Ycm s ws bs/\YlC pl bs msg item/\ YbV s ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ Yhz bs pl bo tx log msg fence L item/\ YbN s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo L.
Definition Yfys {F}(s:state 64 F)bs tx(pl:word 64) :=forall ev,YF s ev ->exists cm target,w2n pl<=w2n cm/\w2n cm+40<=scratchStart/\ Yl s ev 112=Word cm/\Yl s cm 32=Word target/\ (w2n target+20<=w2n bs \/Yet s bs tx target).
Lemma Yfyt {F}(start s:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo kb ws item:YbY s bs ws item ->Ya1 start ws ->Ycm s ws bs ->w2n pl+64<=w2n ws ->FLOOKUP(globals s)YeE=Some(ValWord kb) ->w2n kb+32<=w2n pl ->Yak s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->Yks s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+72<=w2n fence ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros C W Placed PW K Early Tables Live PL BL LT LB BF.
pose proof Tables as(hp&old&fresh&warm&_&_&_&BT&TF&FM&_).
assert(S:sourceBase<=w2n ws)by(eapply N.le_trans;[|exact(proj1 W)];vm_compute;discriminate).
destruct(Yfyh s bs pl rows n bo arr tx log buf address msg fence first lo ws item C S PW ltac:(lia))as(Loc&No).
destruct(Yfyf s bs pl rows n bo arr tx log buf address msg fence first lo item Live PL BL LT LB BF Loc No)as(L&Rows&Gap).
exists ws,item,L;refine(conj W(conj PW(conj Placed(conj Loc(conj _(conj Gap Rows)))))).
refine(Yfyg start s bs pl rows n bo arr tx log _ msg fence first ws item C S W _ Tables kb K).
intros q E;change(FLOOKUP(globals s)YeE=Some(ValWord q))in E;rewrite K in E;injection E as<-;lia.
Qed.
End QE5.
Module QqS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qvo QdB Qb8m QE5 Qas Qf8 Qc5 QaT Qkg.
Open Scope N_scope.
Definition YgC {F}(s:state 64 F)tx:Prop:=Ygp s tx(Build_record_table 24 52 56 32) /\ Ygp s tx(Build_record_table 56 20 24 8).
Lemma Y8J {F}(s:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo L:YbN s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo L ->Yd5 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->Yb7 s tx ->YgC s tx ->Ybu s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ FLOOKUP(globals s)(strlit "journal")=Some(ValWord log).
Proof.
intros(prior& (rn&Count&_& (hp&outer&registry&_&_&_&Dir&_) &_&_&Hist&_) &_) (Tables&Cache&Ix)Order(Storage&Created).
destruct Dir as(_& (_&Field) &_&_&Heap&_&Log&_& (Outer&_) &_).
split;[refine(conj Tables(conj Ix(conj Order _)))|exact Log].
destruct Cache as(hc&codeRow&Hc& (_&Code) &LinkedCode&_).
destruct(proj1 Ix)as(ha&readRow&Ha& (_&Read) &LinkedRead&_).
intros spec In;destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]].
1:exists ha,readRow;exact(conj Ha(conj Read LinkedRead)).
2:exact Storage.
2:exists hp,outer;exact(conj Heap(conj Field Outer)).
2:exists hc,codeRow;exact(conj Hc(conj Code LinkedCode)).
3:exact Created.
all:match goal with|-Ygp _ _(Build_record_table ?off _ _ _)=>destruct(Hist hp rn Heap Count off ltac:(cbn;auto))as(row&Cell&Live&_);exists hp,row;exact(conj Heap(conj Cell Live))end.
Qed.
Lemma Yfyu {F}(start s:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo kb:storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yd5 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->Ysm msg tx s ->YgC s tx ->Ybu s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ FLOOKUP(globals s)(strlit "journal")=Some(ValWord log).
Proof.
intros(ws&item&L&_&_&_&_&_&_&Rows)Ix(_&Order)Links.
exact(Y8J s bs pl rows n bo arr tx log buf address msg fence first lo L Rows Ix Order Links).
Qed.
End QqS.
Module QbOl.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qg0 QzG QZ QT QU Qap QaG QaM QQ QQR Qbr Qon QN Qfh Qc9 Qjf QCO Qak Qpo.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition Yfyv(ev a:word 64):Prop:=a<>(ev+n2w 16)%w/\ (w2n a+8<=w2n ev+240 \/w2n ev+260<=w2n a).
Lemma Yfyw {F}(s t:state 64 F)key f args ev cost:Ytk f=Some cost ->mapped s ->YH ev ->YF s ev ->Yzo s t key f args ->YF t ev/\forall a,Yfyv ev a ->memory t a=memory s a.
Proof.
intros Check M Fm Ev(vs&b&ls&sh&rv&z&Args&Look&Run& ->).
assert(Room:w2n ev+280<=dimword 64)by(destruct Fm as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
unfold Ytk in Check;destruct(bool_decide(f=strlit "stack_pop"))eqn:Pop.
- apply bool_decide_spec in Pop;subst f;injection Check as<-.
assert(Fn:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in*.
destruct(Yl en ev 16)as[sp]eqn:S.
assert(R:eval en(Yhb 16)=Some(ValWord sp))by(apply(Yfl en ev 16 sp Ev);[apply(Ycr en ev 16 M Fm);lia|exact S]).
destruct(YGT en z ev sp rv Ev R Run)as(G&_&Other).
split;[change(FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev));rewrite G;exact Ev|].
intros a(Diff&_);exact(Other a Diff).
- destruct(bool_decide(f=strlit "to_address_masked"))eqn:Mask;[apply bool_decide_spec in Mask;subst f;injection Check as<-|discriminate Check].
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
destruct(Yxy(set_locals ls(dec_clock s))z ev rv(proj1 M)Ev ltac:(lia)Run)as(G&Mem).
split;[change(FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev));rewrite G;exact Ev|].
intros a(_&Out);apply Mem;lia.
Qed.
Fixpoint paid_chain(n:nat)(p:prog 64):option(prog 64):=match n,p with|O,_=>Some p|S k,DecCall _ _ name _ q=>match Ytk name with|Some _=>paid_chain k q|None=>None end|_,_=>None end.
Lemma Yfyx {F} ev name tgt(u:state 64 F)n:forall p tail s bound,paid_chain n p=Some tail ->caller_path Yb8 tgt u p s ->mapped s ->YH ev ->YF s ev -> (bound=true ->Ya s name(ev+n2w 240)%w) ->exists z,caller_path Yb8 tgt u tail z/\mapped z/\YF z ev/\ (forall a,Yfyv ev a ->memory z a=memory s a) /\ (scanned_to name n p bound=true ->Ya z name(ev+n2w 240)%w).
Proof.
induction n as[|n IH];intros p tail s bound Cut Path M Fr Ev Prev.
- injection Cut as<-;exists s;exact(conj Path(conj M(conj Ev(conj(fun _ _=>eq_refl)Prev)))).
- destruct p;try discriminate Cut;cbn[paid_chain]in Cut.
lazymatch type of Path with caller_path _ _ _(DecCall ?key ?sh ?f ?args ?q)_=>destruct(Ytk f)as[cost|]eqn:Price;[|discriminate Cut];destruct(Yb5a _ _ _ _ _ _ _ _ _ eq_refl Path)as(pc&ls&rt&val&mid& (vs&Args&Look&_) &Run&Next);set(y:=set_var key val(set_locals(locals s)mid))in*;assert(Bind:Yzo s y key f args)by(exists vs,pc,ls,rt,val,mid;auto);destruct(Yfyw s y key f args ev cost Price M Fr Ev Bind)as(Ey&Keep);pose proof(YdEU name s y ev bound key f args M Ev Bind Prev)as Track;destruct(IH q tail y(YdET name bound key f)Cut Next(YI _ _ _ _ Run M)Fr Ey Track)as(z&PathZ&Mz&Ez&KeepZ&KeyZ);exists z;refine(conj PathZ(conj Mz(conj Ez(conj _ _)))); [intros a Safe;rewrite KeepZ by exact Safe;exact(Keep a Safe)|cbn[scanned_to];rewrite Price;exact KeyZ]end.
Qed.
End QbOl.
Module Q3c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbf QeS QAQ QZ QT QU Q0m QEt QFJ QCM QaC Qe0 QJ Qab Qaj QN QoD.
Open Scope N_scope.
Definition YVL:exp 64:=panLang.Load One(increment(strlit "msg")(n2w 32)).
Definition to_target:exp 64:=Var Local(strlit "to").
Lemma Yfyy {F}(s:state 64 F)args vs p ls rt: (List.nth_error args 3=Some YVL \/List.nth_error args 3=Some to_target) ->List.nth_error args 4=Some to_target ->extra.OPT_MMAP(eval s)args=Some vs ->lookup_code Yi(strlit "generic_call")vs=Some(p,(ls,rt)) ->exists sender recipient,FLOOKUP ls(strlit "caller")=Some(ValWord sender) /\ FLOOKUP ls(strlit "to")=Some(ValWord recipient) /\ Ya s(strlit "to")recipient/\ (sender=recipient \/forall msg,Ya s(strlit "msg")msg ->Yl s msg 32=panSem.Word sender).
Proof.
intros Third Fourth Eval L.
unfold lookup_code in L;rewrite generic_formals_lookup in L;destruct(_&&_)%bool eqn:Check;[|discriminate].
apply Bool.andb_true_iff in Check as(_&Types);apply bool_decide_spec in Types;unfold YdEG in Types.
inversion Types as[|? v0 ? ? ty0 tail0];subst;clear Types.
inversion tail0 as[|? v1 ? ? ty1 tail1];subst;clear tail0.
inversion tail1 as[|? v2 ? ? ty2 tail2];subst;clear tail1.
inversion tail2 as[|? v3 ? ? ty3 tail3];subst;clear tail2.
inversion tail3 as[|? v4 ? ? ty4 tail4];subst;clear tail3.
inversion tail4 as[|? v5 ? ? ty5 tail5];subst;clear tail4.
inversion tail5 as[|? v6 ? ? ty6 tail6];subst;clear tail5.
inversion tail6 as[|? v7 ? ? ty7 tail7];subst;clear tail6.
inversion tail7 as[|? v8 ? ? ty8 tail8];subst;clear tail7.
inversion tail8 as[|? v9 ? ? ty9 tail9];subst;clear tail8.
inversion tail9 as[|? v10 ? ? ty10 tail10];subst;clear tail9.
inversion tail10 as[|? v11 ? ? ty11 tail11];subst;clear tail10.
inversion tail11 as[|? v12 ? ? ty12 tail12];subst;clear tail11.
inversion tail12 as[|? v13 ? ? ty13 tail13];subst;clear tail12.
inversion tail13 as[|? v14 ? ? ty14 tail14];subst;clear tail13.
inversion tail14 as[|? v15 ? ? ty15 tail15];subst;clear tail14.
inversion tail15;subst. injection L as<- <- <-.
destruct v3 as[[sender]| |];try discriminate ty3.
destruct v4 as[[recipient]| |];try discriminate ty4.
exists sender,recipient;split;[reflexivity|split;[reflexivity|]].
destruct(QeS.mmap_nth _ _ _ _ _ Eval Fourth)as(rv& [= <-] &To).
split;[exact To|].
destruct Third as[At|At];destruct(QeS.mmap_nth _ _ _ _ _ Eval At)as(sv& [= <-] &From).
- right;intros msg M.
unfold YVL in From;cbn[eval]in From;rewrite(Ybj _ _ _ _ M)in From.
cbn[ValWord mem_load mem_load_f]in From.
destruct(classical_dec _)in From;destruct(is_wf_shape _ _)in From;try discriminate From.
injection From as H;exact H.
- left;rewrite To in From;now injection From.
Qed.
Lemma Yfyz {F} k sh f args q(s t:state 64 F):evaluate(DecCall k sh f args q,s)=(None,t) ->exists en last,child_run(DecCall k sh f args q)s q en/\evaluate(q,en)=(None,last) /\t=YcX s last k/\ (forall key,key<>k ->FLOOKUP(locals en)key=FLOOKUP(locals s)key).
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate].
destruct(clock s=?0)eqn:C;[discriminate|apply N.eqb_neq in C];rewrite fix_clock_evaluate.
destruct(evaluate(b,_))as[[r|]z]eqn:Run;[destruct r|];try discriminate.
destruct(_&&_)%bool eqn:Sh;[|discriminate];apply Bool.andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(q,_))as[r last]eqn:Body;intros[= -> <-].
do 2 eexists;split;[eapply continuation_run;[exists vs;exact(conj A(conj L C))|exact Run|exact S|exact T]|split;[exact Body|split;[reflexivity|]]].
intros key N;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Lemma Yfz0 {F} root(start s t:state 64 F)k sh a q:code s=Yi ->reached root start(DecCall k sh(strlit "sat_word")a q)s ->evaluate(DecCall k sh(strlit "sat_word")a q,s)=(None,t) ->exists en last,reached root start q en/\Yx en=Yx s/\code en=Yi/\evaluate(q,en)=(None,last) /\t=YcX s last k/\ (forall key,key<>k ->FLOOKUP(locals en)key=FLOOKUP(locals s)key).
Proof.
intros C R Run.
destruct(Yfyz _ _ _ _ _ _ _ Run)as(en&last&Child&Rq& -> &Slots).
assert(Rd:arithmetic_reader 5(strlit "sat_word")=true)by(vm_compute;reflexivity).
assert(MC:Yx en=Yx s/\code en=Yi).
{ inversion Child;subst;[split;[reflexivity|exact C]|].
destruct(YAW s u(strlit "sat_word")a body ls _ _ Rd C H7 H8)as(Mz&Gz).
split;[transitivity(Yx u);[reflexivity|unfold Yx;rewrite Mz,Gz;reflexivity] |transitivity(code u);[reflexivity|rewrite(evaluate_code_invariant _ _ _ _ H8);exact C]]. }
exists en,last;split;[exact(reached_child _ _ _ _ _ _ R Child)|split;[exact(proj1 MC)|split;[exact(proj2 MC)|split;[exact Rq|exact(conj eq_refl Slots)]]]].
Qed.
Definition YFe {F}(u en:state 64 F):Prop:=exists sender recipient,Ya en(strlit "caller")sender/\Ya en(strlit "to")recipient/\ Ya u(strlit "to")recipient/\ (sender=recipient \/forall msg,Ya u(strlit "msg")msg ->Yl u msg 32=panSem.Word sender).
Definition Yfz1(pay:prog 64):Prop:=pay=DecCall(strlit "is")(dc_sh pay)(strlit "sat_word")(dc_a pay)(dc_q pay) /\ dc_q pay=DecCall(strlit "isz")(dc_sh(dc_q pay))(strlit "sat_word")(dc_a(dc_q pay))(dc_q(dc_q pay)) /\ dc_q(dc_q pay)=DecCall(strlit "os")(dc_sh(dc_q(dc_q pay)))(strlit "sat_word")(dc_a(dc_q(dc_q pay)))(dc_q(dc_q(dc_q pay))) /\ dc_q(dc_q(dc_q pay))=DecCall(strlit "osz")(dc_sh(dc_q(dc_q(dc_q pay))))(strlit "sat_word")(dc_a(dc_q(dc_q(dc_q pay))))(dc_q(dc_q(dc_q(dc_q pay)))) /\ dc_q(dc_q(dc_q(dc_q pay)))=panLang.Call(Some(Some(Local,strlit "started"),None))(strlit "generic_call")(call_args(dc_q(dc_q(dc_q(dc_q pay))))).
Lemma paid_run {F} pay root(start u m:state 64 F): (pay=cc_pay \/pay=Yvi) ->code u=Yi ->reached root start pay u ->evaluate(pay,u)=(None,m) ->exists en flag mid,reached root start(Yh guestFn_generic_call)en/\Yx en=Yx u/\ evaluate(Yh guestFn_generic_call,en)=(Some(panSem.Return flag),mid) /\Yj m=Yj mid/\ FLOOKUP(locals m)(strlit "started")=Some flag/\YFe u en.
Proof.
intros Pay C R Run.
assert(Sh:Yfz1 pay)by(destruct Pay as[->| ->];[exact cc_pay_shape|exact call_pay_shape]).
destruct Sh as(E1&E2&E3&E4&E5).
rewrite E1 in R,Run;destruct(Yfz0 _ _ _ _ _ _ _ _ C R Run)as(e1&l1&R1&M1&C1&Run1& -> &Slots1).
rewrite E2 in R1,Run1;destruct(Yfz0 _ _ _ _ _ _ _ _ C1 R1 Run1)as(e2&l2&R2&M2&C2&Run2& -> &Slots2).
rewrite E3 in R2,Run2;destruct(Yfz0 _ _ _ _ _ _ _ _ C2 R2 Run2)as(e3&l3&R3&M3&C3&Run3& -> &Slots3).
rewrite E4 in R3,Run3;destruct(Yfz0 _ _ _ _ _ _ _ _ C3 R3 Run3)as(e4&l4&R4&M4&C4&Run4& -> &Slots4).
rewrite E5 in R4,Run4.
destruct(YdhJ _ _ _ e4 l4 Run4)as(b&ls&rt&flag&mid&Entry&Body& ->).
pose proof Entry as(vs&_&Look&_);rewrite C4 in Look;apply Yap8 in Look;subst b.
exists(set_locals ls(dec_clock e4)),flag,mid;split;[exact(reached_child _ _ _ _ _ _ R4(called_run _ _ _ _ _ _ _ Entry))|].
split;[change(Yx e4=Yx u);rewrite M4,M3,M2,M1;reflexivity|split;[exact Body|split;[reflexivity|]]].
split.
2:{ pose proof Entry as(vs' &Eval&L&_);rewrite C4 in L.
set(args:=call_args(dc_q(dc_q(dc_q(dc_q pay)))))in*.
assert(A3:List.nth_error args 3=Some YVL \/List.nth_error args 3=Some to_target)by(unfold args;destruct Pay as[->| ->];[right|left];reflexivity).
assert(A4:List.nth_error args 4=Some to_target)by(unfold args;destruct Pay as[->| ->];reflexivity).
destruct(Yfyy _ _ _ _ _ _ A3 A4 Eval L)as(sender&recipient&From&To&LocalTo&Case).
exists sender,recipient;split;[exact From|split;[exact To|]].
unfold Ya in LocalTo;rewrite Slots4,Slots3,Slots2,Slots1 in LocalTo by discriminate.
split;[exact LocalTo|destruct Case as[Eq|Msg];[now left|right]].
intros msg Mm;rewrite M3,M2,M1 in M4.
unfold Yl;rewrite<-(f_equal fst M4:memory e4=memory u).
apply Msg;unfold Ya;rewrite Slots4,Slots3,Slots2,Slots1 by discriminate;exact Mm. }
rewrite !YfY3 by discriminate.
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|contradiction Ne;reflexivity].
Qed.
End Q3c.
Module QbOm.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbOl Q3c QzG QZ Q6Z QT QU Qmv Qaa Qap QaG Qft QaM QQ QjM Qbr QN Qc9 Qjf QCO.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition after_message op:=match YpE op with Dec _ _ _ q=>q|p=>p end.
Definition after_target op:=match after_message op with Dec _ _ _ q=>q|p=>p end.
Lemma paid_scan op:(op=241 \/op=242) ->paid_chain 8(Yh(Yax op))=Some(YpE op) /\ scanned_to(YhS op)8(Yh(Yax op))false=true/\ YpE op=Dec(strlit "msg")One(Yhb 112)(after_message op) /\ spine_keeps(strlit "msg")Yb8(after_message op)=true.
Proof. intros[->| ->];vm_compute;repeat split;reflexivity. Qed.
Lemma Yfz2:spine_keeps(strlit "to")Yb8(after_message 241)=true/\ after_message 242=Dec(strlit "to")One YVL(after_target 242) /\ spine_keeps(strlit "to")Yb8(after_target 242)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Yfz3 ev:YH ev ->Yfyv ev(ev+n2w 112)%w.
Proof.
intros(_&Fit&_);change(w2n ev+280<=2965299200)in Fit.
assert(L:w2n ev+112<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
split.
- intro E;apply(f_equal(@w2n 64))in E;rewrite !Yq in E by lia;lia.
- left;rewrite Yq by lia;lia.
Qed.
Definition Yfz4 {F}(h u:state 64 F)ev:Prop:=exists pm to,Yl h ev 112=panSem.Word pm/\Ya u(strlit "msg")pm/\ Ya u(strlit "to")to/\ (to=(ev+n2w 240)%w \/(Yfyv ev(pm+n2w 32)%w ->Yl h pm 32=panSem.Word to)).
Theorem Yfz5 {F}(h u:state 64 F)ev op tgt: (op=241 \/op=242) ->mapped h ->YH ev ->YF h ev ->caller_path Yb8 tgt u(Yh(Yax op))h ->Yfz4 h u ev.
Proof.
intros Op M Fr Ev Path.
destruct(paid_scan op Op)as(Cut&Scan&Sh&KeepMsg).
destruct(Yfyx ev(YhS op)tgt u 8 _ _ h false Cut Path M Fr Ev ltac:(discriminate))as(z&Here&Mz&Ez&Keep&Mask).
specialize(Mask Scan);rewrite Sh in Here.
destruct(YYu _ _ _ _ _ _ _ _ Here eq_refl)as(v&Read&Rest).
destruct(Yl h ev 112)as[pm]eqn:Ptr.
assert(Cell:Yl z ev 112=panSem.Word pm)by(unfold Yl;rewrite Keep by exact(Yfz3 ev Fr);exact Ptr).
rewrite(Yfl z ev 112 pm Ez(Ycr z ev 112 Mz Fr ltac:(lia)eq_refl)Cell)in Read.
injection Read as<-.
assert(Msg:Ya u(strlit "msg")pm)by(unfold Ya;rewrite(Yek7 _ _ _ _ _ _ Rest KeepMsg);apply YfQc).
destruct Yfz2 as(KeepCall&Code&KeepCode).
destruct Op as[->| ->].
- exists pm,(ev+n2w 240)%w;refine(conj Ptr(conj Msg(conj _(or_introl eq_refl)))).
unfold Ya;rewrite(Yek7 _ _ _ _ _ _ Rest KeepCall).
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Mask.
- rewrite Code in Rest.
destruct(YYu _ _ _ _ _ _ _ _ Rest eq_refl)as(rv&ReadTo&Tail).
set(x:=set_var(strlit "msg")(ValWord pm)z)in*.
assert(Key:Ya x(strlit "msg")pm)by apply YfQc.
unfold YVL in ReadTo;cbn[eval]in ReadTo;rewrite(Ybj _ _ _ _ Key)in ReadTo.
cbn[ValWord mem_load mem_load_f]in ReadTo.
destruct(classical_dec _)in ReadTo;destruct(is_wf_shape _ _)in ReadTo;try discriminate ReadTo.
injection ReadTo as<-.
destruct(Yl z pm 32)as[to]eqn:At.
exists pm,to;refine(conj Ptr(conj Msg(conj _(or_intror _)))).
+unfold Ya;rewrite(Yek7 _ _ _ _ _ _ Tail KeepCode),YfQc.
change(Some(Val(Yl z pm 32))=Some(ValWord to));now rewrite At.
+intro Safe;unfold Yl in At;rewrite Keep in At by exact Safe;exact At.
Qed.
End QbOm.
Module Qdp.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qsi Qbd QJ QT QdI.
Open Scope N_scope.
Local Opaque evaluate.
Example prologue_requires_initialization:YfA Yeg ProofBatch0087.Qsi.Y1B ProofBatch0087.Qsi.YfiR prologue=false.
Proof. vm_compute;reflexivity. Qed.
End Qdp.
Module QGJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QBo Qdp QfK QeA QZ QT Qag QcS QU Qaw QcK Qap Qbk QaW QaG Qah QbN5 Qa6 QmG QaE QvZ Qcd Qbd QQ QbF Qba Qnz Qac Qai Qbr Qdf QdF QjF QdI Q44 QyB Qy5 Qaf Qaq Qsi QJ QY QN Qc5 QG Qaz Qbz QT1.
Open Scope N_scope.
Local Abbreviation move:= (Yh guestFn_move_ether).
Import Parameters.
Local Opaque evaluate Yi guestAst.
Import extra.
Local Lemma loaded_transfer_domains {F}(en caller:state 64 F)site args body ls rt ev msg:mapped en ->YF en ev ->YH ev ->Yl en ev 112=panSem.Word msg ->reached prologue en site caller ->YJ site(strlit "move_ether")args ->QJ.entry_call caller(strlit "move_ether")args body ls rt ->memaddrs en(msg+n2w 16)%w/\memaddrs en(msg+n2w 32)%w.
Proof.
intros M E Fr Cell At Here(vs&Args&_).
pose proof(YdbC en caller site args msg(proj1 M)At Here(Y0w en ev msg E(Ycr en ev 112 M Fr ltac:(lia)eq_refl)Cell))as Msg.
rewrite(Ydb7 en caller site args(proj1 M)At Here)in Args.
change(extra.OPT_MMAP(eval caller)[panLang.Load One(increment(strlit "msg")(n2w 16));panLang.Load One(increment(strlit "msg")(n2w 32));Var Local(strlit "v")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args.
destruct(eval caller(panLang.Load One(increment(strlit "msg")(n2w 16))))as[from|]eqn:A;[|discriminate].
destruct(eval caller(panLang.Load One(increment(strlit "msg")(n2w 32))))as[to|]eqn:B;[|discriminate].
rewrite(proj2 M),<-(proj2(path_mapped _ _ _ _ M At));split; [exact(Ydp6 caller _ _ from(Ybj _ _ _ _ Msg)A) |exact(Ydp6 caller _ _ to(Ybj _ _ _ _ Msg)B)].
Qed.
  Definition Yfz6 {F}(en:state 64 F)msg:=exists bs pl rows n bo arr tx log builder anchor fence first sender recipient,Ybu en bs pl rows n bo arr tx log builder anchor fence first/\ FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) /\ Yl en msg 16=panSem.Word sender/\Yl en msg 32=panSem.Word recipient/\ Ycv bs sender/\Ycv bs recipient.
Theorem Yfz7 input ctxt s0 k lower en r fin ev msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start prologue en ->evaluate(prologue,en)=(r,fin) ->lower<=clock fin ->YF en ev ->YH ev ->Yl en ev 112=panSem.Word msg ->Yfz6 en msg ->forall a,scratchStart<=w2n a ->YeK(w2n a)(globals en) ->YxS en a.
Proof.
intros D start U P Pro Whole Cut Ev Fr Msg(bs&pl&rows&n&bo&arr&tx&log&builder&anchor&fence&first&sender&recipient&Live&Journal&From&To&SR&RR)a High Cursor.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct ProofBatch0087.Qsi.journal_entry_checks as(_&_&_&Closed&Good).
destruct(Yfu _ _ _ Closed _ _ _ _(proj1 M)Good Qdp.prologue_requires_initialization Pro)as(q&st&Q&Init&Path).
pose proof(Yc7 Yeg _ _ _ _(proj1 M)Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(YN _ _(proj1 M)_ _ Init)as C.
pose proof(proj1 Live)as(h&old&fresh&warm&Ptr&_&Limit&Positive&Tx&Fence&Fits&Bound&B&T&_).
destruct(YyF input ctxt s0 k st prologue en bs tx D Init Path B T Positive)as(j&AfterKey&BeforeTx&J).
destruct journal_globals_fixed as((JStable&JK) & (CapStable&CK)).
rewrite(proj2(Yaf _ _ JK _ _ _ _ C JStable Path)),J in Journal;injection Journal as<-.
destruct(initialized_block_key_address input ctxt s0 k st D Init)as(block&BG&Key).
rewrite(proj2(Yaf _ _(proj1 block_pointer_after_init)_ _ _ _ C(proj2 block_pointer_after_init)Path)),BG in B;injection B as<-.
destruct initialized_tail_checked as(_&_&_&_&Stable&Keeps&_).
destruct(YDq input ctxt s0 k st D Init)as(buf&_&block' &table&B' &_&Sponge&_).
rewrite BG in B';injection B' as<-.
destruct(Yyj start st M(Yaa _ _ _ D)Init)as(buf' &log' &stop& (_&JJ&Cap&_) &_).
assert(Above:w2n block+80<=w2n(YE block))by(apply Yk3;lia).
assert(Order:Yaj block tx)by(split;lia).
assert(Buf:FLOOKUP(globals en)sk_key=Some(ValWord(YE block)))by(rewrite(proj2(Yaf _ _ Keeps _ _ _ _ C Stable Path));exact Key).
assert(Before:w2n block+80<=w2n j)by lia.
assert(Log:FLOOKUP(globals en)(strlit "journal")=Some(ValWord j))by(rewrite(proj2(Yaf _ _ JK _ _ _ _ C JStable Path));exact J).
assert(Cap0:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbQ)))by(rewrite(proj2(Yaf _ _ CK _ _ _ _ C CapStable Path));exact Cap).
intros site s args body ls rt Visit Here Enter outcome t Run Flow.
pose proof(path_mapped _ _ _ _ M Pro)as Me;pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
destruct(loaded_transfer_domains en s site args body ls rt ev msg Me Ev Fr Msg Visit Here Enter)as[Ds Dr].
destruct(YXB en s site args body ls rt ev msg sender recipient Me Visit Here Ev(Ycr en ev 112 Me Fr ltac:(lia)eq_refl)Msg Ds From Dr To Enter)as(-> &Same&Sender&Recipient).
destruct(YcD s t(strlit "move_ether")args move ls rt outcome(proj1 Ms)ltac:(vm_compute;reflexivity)Enter Run Flow)as[v ->].
set(m:=set_locals ls(dec_clock s))in*.
pose proof(Ybz _ _ _ _ _ _ _ _ _ Visit Here Enter)as Move.
pose proof(reached_trans _ _ _ _ _ _ Pro Move)as At.
assert(Dom:memaddrs m=memaddrs en)by(change(memaddrs s=memaddrs en);now rewrite(proj2 Ms),(proj2 Me)).
pose proof(Yd0 en m block pl rows n bo arr tx j builder anchor fence first Same Dom(reached_byte_order _ _ _ _ Visit)Live)as Initial.
assert(G:globals m=globals en)by exact(f_equal snd Same).
assert(Time:lower<=clock t)by exact(N.le_trans _ _ _ Cut(Ya7 _ _ _ _ _ _ _ _ Move Whole Run)).
assert(Witness:YWj move m a).
{ intros u y rv Seen Exit;pose proof(reached_trans _ _ _ _ _ _ Move Seen)as Read.
exact(YfuO input ctxt s0 k en u y rv a lower D U P(N.le_trans _ _ _ Cut(Ya7 _ _ _ _ _ _ _ _ Read Whole Exit))Pro Read High Cursor Exit). }
exact(proj2(YfuM input ctxt s0 k m t v lower a block pl rows n bo arr tx j builder anchor fence first sender recipient D At Initial U P Run Time Sponge Sender Recipient SR RR Order ltac:(rewrite G;exact Buf)Before BeforeTx ltac:(rewrite G;exact Log)ltac:(rewrite G;exact Cap0)High Witness)).
Qed.
End QGJ.
Module QbOn.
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
Import QN.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qat QzU Qyg Qx2 Qbg QaL QnT QZ.
  Definition Yfz8 {F}(s:state 64 F)log address p:Prop:= (exists nodes next i width,Yan s address 40 nodes/\Yan s address 64 next/\ Yan s address 0 width/\0<w2n i<w2n next/\YfZ s nodes i 24(width*n2w 8)%w/\YfZ s nodes i 8 p) \/ (exists count i,FLOOKUP(globals s)journal_key=Some(ValWord count) /\w2n i<w2n count/\ (Yl s(YhU log i)0=Word p \/ (Yl s(YhU log i)0=Word address/\Yl s(YhU log i)16<>Word(n2w 0) /\ Yl s(YhU log i)24=Word p))).
Lemma Yfz9(all:list table_instance)(P:word 64->Prop):exists selected,forall r,List.In r selected<->List.In r all/\P(Yo r).
Proof.
induction all as[|a rest(xs&Spec)].
- exists[];cbn;tauto.
- destruct(classic(P(Yo a)))as[A|A].
+exists(a::xs);intro r;cbn;rewrite Spec;split;[intros[<-|H];tauto|tauto].
+exists xs;intro r;rewrite Spec;cbn;split;[tauto|intros([<-|H] &J);tauto].
Qed.
Lemma YfzA(rows:list table_instance)(P:word 64->Prop):exists small,(forall r,List.In r small ->List.In r rows) /\ forall p,YgF small p<->YgF rows p/\P p.
Proof.
destruct(Yfz9 rows P)as(xs&Spec).
exists xs;split;[intros r I;exact(proj1(proj1(Spec r)I))|].
intro p;split.
- intros(q&I&E&W);apply Spec in I as(J&K);split;[exists q;auto|now rewrite<-E].
- intros((q&I&E&W) &K);exists q;split;[apply Spec;split;[exact I|now rewrite E]|auto].
Qed.
Theorem YfzB {F}(s:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior:YsC s bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior ->exists small,YsC s bs pl rows n bo arr tx floor log kbuf address builder msg fence first small/\ forall p,YgF small p<->YgF prior p/\Yfz8 s log address p.
Proof.
intros(rn&L&N&Cap& (hp&outer&registry&Eq&Low&A&Tx&Ret&Keys&Inner) &Hist&Rt&O&Ext&Cv).
destruct(YfzA registry(Yfz8 s log address))as(small&Sub&Spec).
assert(S:forall p,YgF small p<->YgF prior p/\Yfz8 s log address p).
{ intro p;rewrite Spec,Eq;tauto. }
exists small;split;[|exact S].
exists rn,L;refine(conj N(conj Cap(conj _(conj _(conj Rt(conj O(conj Ext _))))))).
- exists hp,outer,small;refine(conj(fun _=>iff_refl _) (conj Low(conj A(conj _(conj _(conj Keys _)))))).
+destruct Tx as(Ts&Slot&Base&Al&H&Max&J&C& (Tr&Bound&Good&Apart) &nodes&next&Ns&Nx&Term).
refine(conj Ts(conj Slot(conj Base(conj Al(conj H(conj Max(conj J(conj C(conj _ _))))))))).
*split;[exact Tr|split;[exact Bound|split]].
-- intros r I;exact(Good r(Sub r I)).
-- intros r q I K;exact(Apart r q(Sub r I)(Sub q K)).
*exists nodes,next;split;[exact Ns|split;[exact Nx|]].
intros i p I Tag Val;apply Spec;split;[exact(Term i p I Tag Val)|left].
destruct Tr as((_&_&_&_&_&_&_&_&pos&nxt&live&slots& (_&_&_&_&_&Width&_) &_) &_).
rewrite<-A;exists nodes,next,i,(n2w(Yaw outer));auto 9.
+intros i I Target Nonzero.
destruct(Ret i I Target Nonzero)as(p&P&Reg);exists p;split;[exact P|apply Spec;split;[exact Reg|right]].
exists rn,i;split;[exact N|split;[exact I|right;rewrite<-A;auto]].
+intros r I;exact(Inner r(Sub r I)).
- intros i I;destruct(Hist i I)as(t&k&v&T&K&V&Known).
exists t,k,v;refine(conj T(conj K(conj V _))).
destruct Known as[H|[H|H]];[now left|right;now left|right;right].
apply S;split;[exact H|right;exists rn,i;auto].
- intros p Reg;exact(Cv p(proj1(proj1(S p)Reg))).
Qed.
End QbOn.
Module QbOo.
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
Import QN.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qat QzU Qyg QbOn QcF.
  Theorem YfzC {F}(s:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior other:YsC s bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior ->YsC s bs pl rows n bo arr tx floor log kbuf address builder msg fence first other ->exists small,YsC s bs pl rows n bo arr tx floor log kbuf address builder msg fence first small/\ forall p,YgF small p<->YgF prior p/\YgF other p.
Proof.
intros(rn&L&N&Cap& (hp&outer&registry&Eq&Low&A&Tx&Ret&Keys&Inner) &Hist&Rt&O&Ext&Cv).
intros(rn2&L2&N2&_& (hp2&outer2&registry2&Eq2&_&A2&Tx2&Ret2&_) &Hist2&_).
rewrite N in N2;injection N2 as<-.
destruct Tx2 as(_&_&_&_&_&_&_&_& (Tr2&_) &nodes2&next2&Ns2&Nx2&Term2).
pose proof Tx as(_&_&_&_&_&_&_&_& (Tr1&_) &_).
destruct(Yba s hp hp2 outer outer2(proj1 Tr1) (proj1 Tr2)ltac:(congruence)).
destruct(YfzA registry(YgF other))as(small&Sub&Spec).
assert(S:forall p,YgF small p<->YgF prior p/\YgF other p).
{ intro p;rewrite Spec,Eq;tauto. }
exists small;split;[|exact S].
exists rn,L;refine(conj N(conj Cap(conj _(conj _(conj Rt(conj O(conj Ext _))))))).
- exists hp,outer,small;refine(conj(fun _=>iff_refl _) (conj Low(conj A(conj _(conj _(conj Keys _)))))).
+destruct Tx as(Ts&Slot&Base&Al&H&Max&J&C& (Tr&Bound&Good&Apart) &nodes&next&Ns&Nx&Term).
refine(conj Ts(conj Slot(conj Base(conj Al(conj H(conj Max(conj J(conj C(conj _ _))))))))).
*split;[exact Tr|split;[exact Bound|split]].
-- intros r I;exact(Good r(Sub r I)).
-- intros r q I K;exact(Apart r q(Sub r I)(Sub q K)).
*exists nodes,next;split;[exact Ns|split;[exact Nx|]].
intros i p I Tag Val;apply Spec;split;[exact(Term i p I Tag Val)|].
destruct Ns as[_ Ns],Ns2 as[_ Ns2],Nx as[_ Nx],Nx2 as[_ Nx2].
rewrite Ns in Ns2;injection Ns2 as<-.
rewrite Nx in Nx2;injection Nx2 as<-.
apply(proj1(Eq2 p));exact(Term2 i p I Tag Val).
+intros i I Target Nonzero.
destruct(Ret i I Target Nonzero)as(p&P&Reg);exists p;split;[exact P|apply Spec;split;[exact Reg|]].
destruct(Ret2 i I Target Nonzero)as(q&Q&Reg2).
rewrite P in Q;injection Q as<-;apply Eq2;exact Reg2.
+intros r I;exact(Inner r(Sub r I)).
- intros i I;destruct(Hist i I)as(t&k&v&T&K&V&Known).
exists t,k,v;refine(conj T(conj K(conj V _))).
destruct Known as[H|[H|H]];[now left|right;now left|].
destruct(Hist2 i I)as(q&k2&v2&T2&_&_&Known2).
rewrite T in T2;injection T2 as<-.
destruct Known2 as[J|[J|J]];[now left|right;now left|right;right;apply S;auto].
- intros p Reg;exact(Cv p(proj1(proj1(S p)Reg))).
Qed.
End QbOo.
Module QbOp.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT QN QZ Qap QQ Qao Qay Qbe Qa4.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QbM Qaa Q8u QgM Qae QCd Qby.
Import alignment.
Import QrX.
Import QSY Q7x Qpy QJ QUR QSt QU4 Qakt Q8u QUO QaQ Qat Qka QbEW QbEX Qb94 Qb5 Q1J QA1 Qas Qb3 QnJ QdB Qwm.
Definition YfzD {F}(s:state 64 F)ev(fence:word 64):=Yl s ev 216=Word(n2w 0) \/w2n fence<=w2n(theWord(Yl s ev 144)).
Lemma YfzE {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->YeN s ev rec bs pl rows n bo arr tx log builder msg fence first ->YAa s ev bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yqd,s)=(None,t) ->YfzD s ev fence -> (forall a,w2n a+8<=w2n fence ->memory t a=memory s a) /\ FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") /\ (forall flag,FLOOKUP(globals t)(Yag flag)=FLOOKUP(globals s)(Yag flag)) /\ YfzD t ev fence.
Proof.
intros M Fr(Stack&Ix)Valid Run Floor;pose proof Stack as(Ev&Cur& (empty&Empty) &Pl).
pose proof Fr as(Low&Roof&_);change(w2n ev+280<=2965299200)in Roof.
destruct(YdfP s t M Run)as(len&Len&Limit).
assert(Fit:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Limit;change(dimword 64)with 18446744073709551616;lia).
destruct(YCH s _ _ _ _ _ _ _ _ _ _ _ _ Ix)as(hp&old&fresh&warm&L).
pose proof(proj1 L)as(Ptr&Al&Hi&_&_&FM&MF&FH&_).
assert(Sep:forall a,w2n a+8<=w2n fence ->forall j,List.In j[144;152;216] ->a<>(ev+n2w j)%w).
{ intros a A j J;apply Yrv;[exact Fr|destruct J as[<-|[<-|[<-|[]]]];lia|change(w2n hp<=scratchStart)in Hi;lia]. }
destruct(decide(len=n2w 0))as[->|NZ].
- destruct(YcNn s t ev empty(proj1 M)Len Ev Empty Run)as(Gl&Keep).
split;[intros a Bound;apply Keep,Sep;lia|rewrite Gl;split;[reflexivity|split;[auto|left;exact(YdfZ s t ev(proj1 M)Ev Len Run)]]].
- destruct(Yl s ev 216)as[cap]eqn:Capacity.
pose proof(YWg s ev 216 cap M Fr Ev ltac:(cbn;auto)Capacity)as Cap.
destruct(N.lt_ge_cases(w2n cap)(w2n len))as[Grow|Within].
+destruct(Ydeg s t ev hp len cap(proj1 M)Ev Ptr Hi Low ltac:(change(dimword 64)with 18446744073709551616;lia)Len Cap Grow Fit Run)as(Keys&Span&Dst&_&_&Keep).
split;[intros a Bound;apply Keep;[left;lia|apply Sep;lia]|].
split;[now rewrite Keys,FLOOKUP_UPDATE|split;[intros[];now rewrite Keys,FLOOKUP_UPDATE|]].
right;rewrite Dst;change(w2n fence<=w2n hp);lia.
+destruct(YdfX _ _ _ _ _ _ _ _ _ _ _ _ _ _ Valid len cap Len Capacity NZ Within)as(hp2&old2&fresh2&warm2&dst&cap' &Layout&Dst&Cap' &Bound&Disj).
rewrite Capacity in Cap';injection Cap' as<-;pose proof(proj1 Layout)as(Ptr2&_&Hi2&_).
unfold Yn in Ptr,Ptr2;rewrite Ptr in Ptr2;injection Ptr2 as<-.
destruct(Yaz YA Yqd s)as(k&W).
destruct(YdeY s t ev dst cap len k(proj1 M)Ev Len Cap(YWg s ev 144 dst M Fr Ev ltac:(cbn;auto)Dst)NZ Within Fit ltac:(pose proof(w2n_lt hp);change(w2n hp<=scratchStart)in Hi;lia)Run W)as(_&Keys&_&Keep).
assert(Lower:w2n fence<=w2n dst).
{ destruct Floor as[Zero|Ord];[rewrite Capacity in Zero;injection Zero as ->;change(w2n len<=0)in Within;exfalso;apply NZ;rewrite<-(n2w_w2n len);f_equal;lia|rewrite Dst in Ord;exact Ord]. }
split;[intros a B;apply Keep;[left;lia|apply(Sep a B);cbn;auto]|].
split;[apply Keys|split;[intro;apply Keys|]].
right;unfold Yl;rewrite Keep.
*unfold Yl in Dst;rewrite Dst;exact Lower.
*right;change(w2n hp<=scratchStart)in Hi;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
*intro E;apply WORD_EQ_ADD_LCANCEL in E;discriminate.
Qed.
Import QaD.
Theorem YfzF {F}(head s t:state 64 F)ev rec bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:let builder:=BuilderKeyBuffer buf in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in mapped s ->YH ev ->YeN s ev rec bs pl rows n bo arr tx log builder msg fence first ->YAa s ev bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yqd,s)=(None,t) ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->YfzD s ev fence ->G s ->G t/\YfzD t ev fence.
Proof.
intros builder G M Fr Ix Valid Run Pl Bo Floor(Inv& (Warm&Fields) &Old).
destruct(YfzE s t ev rec bs pl rows n bo arr tx log builder msg fence first M Fr Ix Valid Run Floor)as(Early&Accounts&Names&FT).
destruct(YfS6 s t ev rec bs pl rows n bo arr tx log builder msg fence first M Fr Ix Valid Run)as(_& (hp&old&fresh&warm&Lay&LK)).
destruct(YfS8 s t ev rec bs pl rows n bo arr tx log builder msg fence first M Fr Ix Valid Run)as(hs&top&Hs&Hst&Al&Span&BG&TG).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
pose proof(proj1 Lay)as(H&_&_&_&Tx&_&MF&_).
assert(hs=hp)by(unfold Yn in H,Hs;rewrite H in Hs;now injection Hs);subst hs.
split;[|exact FT].
split.
- exact(Yf1X s t bs pl rows n bo arr tx log buf cell dir msg fence first floor(Yai(YS bs pl rows n bo arr tx log builder fence first)packet stop)hp top old fresh warm M Inv(proj1 Lay)Hst Al Span BG TG Accounts Names D B Early LK).
- pose proof(w2n_lt fence);pose proof(w2n_lt first).
split.
+split.
*apply(Ysb s t msg ltac:(lia));[intros a C;apply LK;right;right;left;exact C|exact Warm].
*apply(Yic s t tx Fields);intros spec I;pose proof(YDh spec I).
unfold Yl;apply Early;rewrite Yq by lia;lia.
+intros a E;rewrite<- (Old a E);apply Early.
destruct E as[[<-|[<-|[<-|[<-|[]]]]]|[L _]];try rewrite Yq by lia;lia.
Qed.
Import QMy QvD QAJ Qbo QDD QzB.
Theorem YfzG {F}(head s t:state 64 F)p ev rec r bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:let builder:=BuilderKeyBuffer buf in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in(p=YAM \/p=YuE) ->mapped s ->YH ev ->YeN s ev rec bs pl rows n bo arr tx log builder msg fence first ->YAa s ev bs pl rows n bo arr tx log builder msg fence first ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->YfzD s ev fence ->G s ->evaluate(p,s)=(r,t) -> (r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->G t.
Proof.
intros builder G Q M Fr Ix Valid Pl Bo Floor Inv Run Flow.
assert(Shape:p=Seq Yqd(YBg p))by(destruct Q as[->| ->];reflexivity).
rewrite Shape in Run at 1.
destruct(Yqn Yqd(YBg p)s t r ltac:(apply YnA;unfold Ynh;cbn[List.In];tauto) (proj1 M)Run Flow)as(u&SetData&Push).
destruct(YfzF head s u ev rec bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop M Fr Ix Valid SetData Pl Bo Floor Inv)as(GU&_).
pose proof(YI _ _ _ _ SetData M)as Mu.
destruct(Ydfa s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ix Valid SetData)as(Iu&Vu).
assert(Flow':YaX r)by(destruct Flow as[->|(exn& ->)];[exact Logic.I|reflexivity]).
destruct(Yt0(YBg p)u t ev rec 1 r(YdfJ p Q)Mu Fr(proj1 Iu)Push Flow')as(_&Keys&Low).
destruct(evaluate_invariants _ _ _ _ Push)as(D&_&B&_).
apply(YwU head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u t Mu D B);[| |exact Low|exact GU].
- intros k In;apply Keys;apply in_or_app;now right.
- exact(YbU(Yag true)_(YbM _ 8)(YBg p)ltac:(destruct Q as[->| ->];vm_compute;reflexivity)u t _(proj1 Mu)Push).
Qed.
End QbOp.
Module QbOq.
Import QaD.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT QN QU QZ Qap QaG QQ Qao Qay Qbe.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QbM Qaa QgM QCd Qby.
Import alignment.
Import QrX.
Import Qpy QJ QSt QbD QaQ Qat Q1J QA1 Qas Qb3.
Import QoL QVK QbOp Qb8z QvD QAJ QjU Qb2 QV7 QDD QcU.
Theorem YfzH {F}(head s u t:state 64 F)child parent previous r bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:let builder:=BuilderKeyBuffer buf in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in YfD bs pl rows n bo arr tx log builder msg fence first s ->YF s child ->YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->Ybi s parent msg ->mapped u ->Ya u(strlit "child")child ->YeN u parent previous bs pl rows n bo arr tx log builder msg fence first ->Yad u parent ->YAa u parent bs pl rows n bo arr tx log builder msg fence first -> (memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->YfzD u parent fence ->G u ->evaluate(YjW,u)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->G t.
Proof.
intros builder G Joint Ch Fr Low Gap Parent M Name Active Buf Valid View Pl Bo Floor(Inv&Ord)Run Flow.
pose proof View as View';injection View' as Mem Dom Be.
rewrite failed_message_code in Run.
destruct(Yqn YiJ _ _ _ _ ltac:(apply YnA;unfold Ynh;cbn[List.In];tauto) (proj1 M)Run Flow)as(a&Roll&After).
destruct(Yaz YA YiJ u)as(k&W).
destruct(Yf6u s u a child parent previous k bs pl rows n bo arr tx log builder msg fence first Joint Ch Fr Low Gap Parent M Name Active Buf Valid View Roll W)as(_&Ja&Ia&Va&High&_).
pose proof(YI _ _ _ _ Roll M)as Ma.
destruct(Yqn YVq _ _ _ _ ltac:(apply YnA;unfold Ynh;cbn[List.In];tauto) (proj1 Ma)After Flow)as(b&Merge&Next).
destruct(Yqn YqQ _ _ _ _ ltac:(apply YnA;unfold Ynh;cbn[List.In];tauto) (eq_trans(evaluate_code_invariant _ _ _ _ Merge)(proj1 Ma))Next Flow)as(c&Refund&End).
assert(Account:evaluate(Yo9,a)=(None,c)).
{ unfold Yo9;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Merge;exact Refund. }
pose proof(YdfL a c parent previous None _ _ _ _ _ _ _ _ _ _ _ _ Ma Fr Ia Account)as Ic.
pose proof(Yf6c a c None parent _ _ _ _ _ _ _ _ _ _ _ _ Ma Fr(proj1(proj1 Ia))Va Account)as Vc.
pose proof(YI _ _ _ _ Account Ma)as Mc.
pose proof(proj1(proj1 Ia))as Act.
assert(FC:YfzD c parent fence).
{ pose proof Fr as(Pf&Roof&_).
change(w2n parent+280<=2965299200)in Roof.
assert(Keep:forall i,i=144 \/i=216 ->Yl c parent i=Yl u parent i).
{ intros i I;unfold Yl;rewrite(YNQ a c parent None(proj1 Ma)Act Account).
- rewrite High;[now rewrite Mem|rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia].
- intros j J Eq;apply WORD_EQ_ADD_LCANCEL in Eq.
destruct I as[->| ->];destruct J as[<-|[<-|[<-|[<-|[]]]]];discriminate. }
unfold YfzD;rewrite(Keep 144 ltac:(tauto)),(Keep 216 ltac:(tauto));exact Floor. }
destruct Joint as(_& (ev&rec&x&y&Fc&_&_& (Ev&_) &_& (bound&Rows) &Links) &_).
unfold YF in Ev,Ch;rewrite Ch in Ev;injection Ev as<-.
assert(Ru:YfF u bound child x y).
{ destruct Rows as(A&B&Wa&Wb&Ra&Rb&Sep).
unfold YfF;rewrite Mem;exact(conj A(conj B(conj Wa(conj Wb(conj(Yh6 s u bound x Mem Dom Be Ra)(conj(Yh6 s u bound y Mem Dom Be Rb)Sep)))))). }
destruct(Yf1B head u a child bs pl rows n bo arr tx log buf cell dir msg fence first floor(Yai(YS bs pl rows n bo arr tx log builder fence first)packet stop)bound x y M Name(fun _ _ W=>or_introl W)Inv Ord Ru(YoC s u child msg Mem Links)Fc Roll)as(Ta&Oa&_).
pose proof(Yf1C head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop a c parent None Ma Act Fr Account(conj Ta Oa))as GC.
exact(YfzG head c t YAM parent previous r bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop(or_introl eq_refl)Mc Fr Ic Vc Pl Bo FC GC End Flow).
Qed.
End QbOq.
Module QbOr.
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
Import QN QU Qap QQ QJ Qaa QaG QaQ QcI QvD Qb2 QoL QrX QbD Qa4 QzB QSh Qcf QbI QbOq QA1 QBa QtD Qb5 Qas.
Open Scope N_scope.
Local Opaque Yi evaluate.
Theorem YfzI {F}(head s u t:state 64 F)child parent previous rec r bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:let builder:=BuilderKeyBuffer buf in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in YfD bs pl rows n bo arr tx log builder msg fence first s ->YF s child ->YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->Ybi s parent msg ->mapped u ->Ya u(strlit "child")child ->YeN u parent previous bs pl rows n bo arr tx log builder msg fence first ->Yad u parent ->holds(suspended_output parent rec)(memory s) -> (memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->G u ->evaluate(YjW,u)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->G t.
Proof.
intros builder G Joint Ch Fr Low Gap Parent M Name Active Buf SO View Pl Bo Gu Run Flow.
pose proof View as V;injection V as Mem Dom Be.
assert(Su:holds(suspended_output parent rec)(memory u))by(now rewrite Mem).
exact(YfzH head s u t child parent previous r bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop Joint Ch Fr Low Gap Parent M Name Active Buf(Ydfb u parent rec _ _ _ _ _ _ _ _ _ _ _ _ Su)View Pl Bo(or_introl(proj1 Su))Gu Run Flow).
Qed.
Section Suffix.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop:word 64).
Let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Local Example copy_registered:forallb(fun k=>call_global_check k(preserves_key k 8)YtP)(Yag true::Yjt)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example release_registered:forallb(fun k=>call_global_check k(preserves_key k 8)Yj3)(Yag true::Yjt)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YfzJ(s t:state 64 F)hi:mapped s ->hi+32<dimword 64 ->Yyr s scratchStart hi ->evaluate(YtP,s)=(None,t) ->G s ->G t.
Proof.
intros M End Range Run Gi.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
pose proof(YdeT s t scratchStart hi(proj1 M)End Range Run)as K.
assert(Keys:forall k,List.In k(Yag true::Yjt) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Kk;exact(YbU _ _(YbM _ 8)_((proj1(forallb_forall _ _))copy_registered _ Kk)s t _(proj1 M)Run). }
eapply YwU;[exact M|exact Dom|exact Be|intros;apply Keys;now right|apply Keys;now left|intros;apply K;now left|exact Gi].
Qed.
Local Example release_writes_checked:YqZ Yj3=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YfzK(s t:state 64 F) (ev:word 64)r:mapped s ->YH ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->evaluate(Yj3,s)=(r,t) ->G s ->G t.
Proof.
intros M Fe Ev Run Gi.
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(HK:forall a,w2n a<>w2n ev ->memory t a=memory s a).
{ intros a A.
assert(Safe:YfJ Yj3 s a).
{ destruct Yaxb as(Calls&Glob&Body).
apply(YDT _ _ _ _ _ _(proj1 M)Ev(YA1 _ _ Glob)(Yx9 _ _ Calls)Body).
intros i[<-|[]]E;apply A;rewrite E,Off by lia;lia. }
exact(Yh0 Yj3 s a(proj1 M)Safe(Yj3,s)(reached_root _ _)release_writes_checked r t Run). }
assert(Keys:forall k,List.In k(Yag true::Yjt) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Kk;exact(YbU _ _(YbM _ 8)_((proj1(forallb_forall _ _))release_registered _ Kk)s t _(proj1 M)Run). }
eapply YwU;[exact M|exact Dom|exact Be|intros;apply Keys;now right|apply Keys;now left|intros;apply HK;lia|exact Gi].
Qed.
End Suffix.
Import QtL QL2 Qmt QcL QCd QAJ QCo Qag Qcu QaG QbOp QDD Qtl Q74 QZ.
Section Dispatch.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop:word 64).
Let Good:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Lemma YfzL root(start s t:state 64 F)kind r hi:mapped s ->Ya s(strlit "kind")kind ->kind<>n2w 2 ->reached root start YeJ s ->hi+32<dimword 64 -> (forall p u o,(p=YjW \/p=YlG) ->reached root start p s ->evaluate(p,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Good u/\(o=None ->Yyr u scratchStart hi)) ->evaluate(Yj4,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->Good t.
Proof.
intros M K NC At End Arms Run Flow.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as A0.
assert(G:eval s(Cmp Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord(n2w 0))).
{ cbn[eval];rewrite K;cbn[ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence||reflexivity. }
unfold Yj4 in Run;apply(YaxS _ _ _ _ _ _ G)in Run.
pose proof(YbOA _ _ _ _ _ _ A0 G)as A1.
pose proof(reached_child _ _ _ _ _ _ A1(seq_left_run _ _ _))as A2.
lazymatch type of Run with evaluate(Seq ?p _,_)=_=>set(choice:=p)in*end.
assert(Transfer:forall u o,evaluate(choice,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Good u/\ (o=None ->Yyr u scratchStart hi)).
{ intros u o Pick OK;unfold choice in Pick;rewrite evaluate_eqn in Pick;cbn[evaluate_body]in Pick.
lazymatch type of Pick with context[eval s ?g]=>destruct(eval s g)as[[[w]| |]|]eqn:Test;try solve[destruct OK as[->|(exn& ->)];discriminate Pick];pose proof(reached_child _ _ _ _ _ _ A2(branch_run _ _ _ _ _ Test))as Arm end.
destruct(negb _)in Pick,Arm;[apply(Arms YjW u o(or_introl eq_refl)Arm Pick OK)|apply(Arms YlG u o(or_intror eq_refl)Arm Pick OK)]. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(choice,s))as[[q|]u]eqn:Pick in Run.
- injection Run as<- <-;exact(proj1(Transfer u(Some q)Pick Flow)).
- destruct(Transfer u None Pick(or_introl eq_refl))as(Gu&Imp).
destruct Flow as[->|(exn& ->)].
+exact(YfzJ head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u t hi(YI _ _ _ _ Pick M)End(Imp eq_refl)Run Gu).
+exfalso;exact(YnA YtP ltac:(unfold Ynh;cbn[List.In];tauto)u t exn(eq_trans(evaluate_code_invariant _ _ _ _ Pick)(proj1 M))Run).
Qed.
Theorem YfzM root(start s t:state 64 F)kind ev r hi:mapped s ->Ya s(strlit "kind")kind ->kind<>n2w 2 ->reached root start YeJ s ->YH ev ->YF s ev ->hi+32<dimword 64 -> (forall p u o,(p=YjW \/p=YlG) ->reached root start p s ->evaluate(p,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Good u/\(o=None ->Yyr u scratchStart hi)) -> ((exists rv,r=panSem.Return rv) \/ (exists exn,r=Exception(strlit "EvmErr")exn)) ->evaluate(YeJ,s)=(Some r,t) ->Good t.
Proof.
intros M K NC At Fr Act End Arms Flow Run.
pose proof(fun u o=>YfzL root start s u kind o hi M K NC At End Arms)as Keep.
change(evaluate(Seq Yj4 Yj3,s)=(Some r,t))in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(Yj4,s))as[[q|]u]eqn:Prefix in Run.
- injection Run as -> ->;destruct Flow as[(rv& ->)|(exn& ->)].
+exfalso;exact(YiM Yj4 eq_refl _ _ _ Prefix).
+exact(Keep t _ Prefix(or_intror(ex_intro _ exn eq_refl))).
- pose proof(YI _ _ _ _ Prefix M)as Mu.
assert(Ev:YF u ev).
{ unfold YF;rewrite(Yao _ _(proj1 active_writer_table)(Yj4,s)(proj1 M)dispatch_before_release_check None u Prefix);exact Act. }
exact(YfzK head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u t ev _ Mu Fr Ev Run(Keep u None Prefix(or_introl eq_refl))).
Qed.
  Theorem YfzN root(start s u t:state 64 F)kind child parent previous rec r hi:let builder:=BuilderKeyBuffer buf in YfD bs pl rows n bo arr tx log builder msg fence first s ->YF s child ->YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->Ybi s parent msg ->mapped u ->Ya u(strlit "child")child ->YF u parent ->YeN u parent previous bs pl rows n bo arr tx log builder msg fence first ->Yad u parent ->holds(suspended_output parent rec)(memory s) -> (memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Good u ->Ya u(strlit "kind")kind ->kind<>n2w 2 ->reached root start YeJ u ->hi+32<dimword 64 -> (forall p v,(p=YjW \/p=YlG) ->reached root start p u ->evaluate(p,u)=(None,v) ->Yyr v scratchStart hi) -> (forall c,reached root start Ydt u ->evaluate(Ydt,u)=(None,c) ->Good c/\YeN c parent previous bs pl rows n bo arr tx log builder msg fence first/\ parent_fields u c parent) -> ((exists rv,r=panSem.Return rv) \/ (exists exn,r=Exception(strlit "EvmErr")exn)) ->evaluate(YeJ,u)=(Some r,t) ->Good t.
Proof.
intros builder Joint Ch Fr Low Gap Parent M Name Ev Active Buf SO View Pl Bo Gu K NC At High Range Merge Flow Run.
apply(YfzM root start u t kind parent r hi M K NC At Fr Ev High);[|exact Flow|exact Run].
intros p v o Which Site Arm OK;split;[|intros ->;exact(Range p v Which Site Arm)].
destruct Which as[->| ->].
- exact(YfzI head s u v child parent previous rec o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop Joint Ch Fr Low Gap Parent M Name Active Buf SO View Pl Bo Gu Arm OK).
- unfold YlG in Arm,Site.
destruct(Yqn Ydt YuE _ _ _ ltac:(apply YnA;unfold Ynh;cbn[List.In];tauto) (proj1 M)Arm OK)as(c&Succ&End).
destruct(Merge c(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))Succ)as(Gc&Ic&Fields).
injection View as Mem Dom Be.
assert(Zero:Yl c parent 216=Word(n2w 0)).
{ rewrite Fields by(unfold YB3;cbn;tauto).
unfold Yl;rewrite Mem;exact(proj1 SO). }
exact(YfzG head c v YuE parent previous o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop(or_intror eq_refl) (YI _ _ _ _ Succ M)Fr Ic(or_introl Zero)Pl Bo(or_introl Zero)Gc End OK).
Qed.
End Dispatch.
End QbOr.
Module QbOs.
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
Import QN QT QQ QaT QU Qaa QZ QrX QaG QeR QaQ Qap QUO QbAW QbAX QPS Qmt Q74 QbAg Q8g QCn QRk Qa4 Qb94 Qb5 QA1 Qas QnJ QdB Qwm Qtl.
Open Scope N_scope.
Local Opaque Yi evaluate.
  Definition YfzO bs tx msg items parent(fence:word 64):footprint:=fun a=>Yf7D bs tx msg items parent a \/w2n a+8<=w2n fence.
Local Example success_builder_keys:forallb(fun k=>call_global_check k(preserves_key k 12)Ydt) [strlit "bal_accounts";Yag false;Yag true]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YfzP {F}(head s t:state 64 F)child parent previous bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:let builder:=BuilderKeyBuffer buf in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in mapped s ->YH parent ->w2n child+280<=w2n parent ->Ya s(strlit "child")child ->YeN s parent previous bs pl rows n bo arr tx log builder msg fence first ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->G s -> (forall hp old fresh warm,YZ9 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->let P:=YfzO bs tx msg((old++fresh)++warm)parent fence in YjJ s parent P/\Yws s P) ->evaluate(Ydt,s)=(None,t) ->G t/\YeN t parent previous bs pl rows n bo arr tx log builder msg fence first/\parent_fields s t parent.
Proof.
intros builder G M Fr Gap Ch(Stack&Handles)Pl Bo(Inv& (Warm&Fields0) &Old)Sites E.
destruct(YCH s _ _ _ _ _ _ _ _ _ _ _ _ Handles)as(hp&old&fresh&warm&L).
destruct(Sites hp old fresh warm L)as(Own&Union).
pose proof(proj1 L)as Layout;pose proof Layout as(Ptr&Al&Limit&_&Tx&FM&MF&FH&_).
destruct(Yf74 s t hp M Ptr Al Limit E)as(top&P&A&Span).
pose proof(Yf76 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm parent Layout Fr)as Apart.
set(R:=YfzO bs tx msg((old++fresh)++warm)parent fence).
assert(Band:forall a,R a ->w2n a+8<=w2n hp \/w2n parent<=w2n a).
{ intros a[B|B];[exact(Yf7E s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm parent Layout Fr a B)|left;lia]. }
assert(Away:forall a,R a ->YC9 parent a/\a<>(parent+n2w 96)%w).
{ intros a[[Read| ->]|Low].
- exact(Apart a Read).
- split;[intros i I Eq|intro Eq];apply WORD_EQ_ADD_LCANCEL in Eq;try destruct I as[<-|[<-|[<-|[<-|[]]]]];discriminate.
- pose proof Fr as(Pf&Roof&_).
change(w2n parent+280<=2965299200)in Roof;change(scratchStart<=w2n parent)in Pf.
change(w2n hp<=scratchStart)in Limit.
assert(Off:forall i,i<=192 ->a<>(parent+n2w i)%w).
{ intros i Bound Eq;rewrite Eq,Yq in Low by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[intros i I;apply Off;cbn in I;intuition lia|apply Off;lia]. }
pose proof(Yf7a s t parent child hp R M Fr Gap(proj1 Stack)Ch Ptr Limit Band(or_introl(or_intror eq_refl))Away Own Union E)as All.
assert(Early:forall a,w2n a+8<=w2n fence ->memory t a=memory s a)by(intros;apply All;now right).
assert(Keep:forall a,Yf75 bs tx msg((old++fresh)++warm)parent a ->memory t a=memory s a)by(intros a Read;apply All;left;now left).
assert(Fields:forall i,List.In i YB3 ->Yl t parent i=Yl s parent i)by(intros i I;apply Keep;right;exists i;auto).
pose proof(fun key I=>Yf70 s t None key I(proj1 M)E)as Keys.
destruct(evaluate_invariants _ _ _ _ E)as(Dom&_&Byte&_).
assert(LK:forall a,Yi1 bs tx msg((old++fresh)++warm)a ->memory t a=memory s a)by(intros;apply Keep;now left).
assert(KB:forall k,List.In k[strlit "bal_accounts";Yag false;Yag true] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;exact(YbU _ _(YbM _ 12)_((proj1(forallb_forall _ _))success_builder_keys _ I)s t _(proj1 M)E). }
assert(New:YZ9 t bs pl rows n bo arr tx log builder msg fence first top old fresh warm).
{ apply(Ydet s t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm L P A Span);try assumption;apply Keys;cbn;auto. }
split.
- split.
+eapply(Yf1X s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp top old fresh warm M Inv Layout P A Span);try assumption;[apply Keys;cbn;auto|apply Keys;cbn;auto|apply KB;now left|intro b;apply KB;destruct b;cbn;auto].
+pose proof(w2n_lt fence);pose proof(w2n_lt first).
split.
*split.
-- apply(Ysb s t msg ltac:(lia));[intros a C;apply LK;right;right;left;exact C|exact Warm].
-- apply(Yic s t tx Fields0);intros spec I;pose proof(YDh spec I).
unfold Yl;apply Early;rewrite Yq by lia;lia.
*intros a D;rewrite<- (Old a D);apply Early.
destruct D as[[<-|[<-|[<-|[<-|[]]]]]|[Lword _]];try rewrite Yq by lia;lia.
- split;[split;[|exact(proj2 New)]|exact Fields].
destruct Stack as(Ev&Cur& (e&Empty) &base&h&cap&fp&stackTop&Facts).
split;[unfold YF;rewrite(Keys(strlit "ev")ltac:(cbn;auto));exact Ev|split;[rewrite(Keys(strlit "cur_cont")ltac:(cbn;auto));exact Cur|split;[exists e;rewrite(Keys(strlit "evm_empty")ltac:(cbn;auto 8));exact Empty|]]].
exists base,h,cap,fp,stackTop;rewrite(Fields 8 ltac:(cbn;auto)),(Fields 16 ltac:(cbn;auto)),(Fields 232 ltac:(cbn;auto 10)),(Keys(strlit "scratch_ptr")ltac:(cbn;auto 10)),(Keys(strlit "frame_mem_ptr")ltac:(cbn;auto 10));exact Facts.
Qed.
Import QbOr QvD QJ QoL Qb2 QbD QBa QaQ QtL QSh QAJ.
Section Dispatch.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop:word 64).
Let Good:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Theorem YfzQ root(start s u t:state 64 F)kind child parent previous rec r hi:let builder:=BuilderKeyBuffer buf in YfD bs pl rows n bo arr tx log builder msg fence first s ->YF s child ->YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->Ybi s parent msg ->mapped u ->Ya u(strlit "child")child ->YF u parent ->YeN u parent previous bs pl rows n bo arr tx log builder msg fence first ->Yad u parent ->holds(suspended_output parent rec)(memory s) -> (memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Good u ->Ya u(strlit "kind")kind ->kind<>n2w 2 ->reached root start YeJ u ->hi+32<dimword 64 -> (forall p v,(p=YjW \/p=YlG) ->reached root start p u ->evaluate(p,u)=(None,v) ->Yyr v scratchStart hi) ->w2n child+280<=w2n parent -> (forall hp old fresh warm,YZ9 u bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->let P:=YfzO bs tx msg((old++fresh)++warm)parent fence in YjJ u parent P/\Yws u P) -> ((exists rv,r=panSem.Return rv) \/ (exists exn,r=Exception(strlit "EvmErr")exn)) ->evaluate(YeJ,u)=(Some r,t) ->Good t.
Proof.
intros builder Joint Ch Fr Low Gap Parent M Name Ev Active Buf SO View Pl Bo Gu K NC At High Range Above Sites Flow Run.
exact(YfzN head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop root start s u t kind child parent previous rec r hi Joint Ch Fr Low Gap Parent M Name Ev Active Buf SO View Pl Bo Gu K NC At High Range(fun c _ Succ=>YfzP head u c child parent previous bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop M Fr Above Name Active Pl Bo Gu Sites Succ)Flow Run).
Qed.
End Dispatch.
End QbOs.
Module QbOt.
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
Import QN QQ QU Qaa QZ QrX QeR Qap QUO Q74 QCn QRk.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QbB1 Q3S QwM Q3y Qgb QbAr QbAo QbAj QY5 Q8e QKh QbAn QbAm QeR Qbb QbOs Qbv Qac Qey Qmi QE1 Q6u QfB.
Definition Ywe {F}(u:state 64 F)parent(fence:word 64):=forall l data,Yl u parent 88=panSem.Word l ->Yl u l 0=panSem.Word data ->w2n fence<=w2n data.
Theorem YfzR {F}(u:state 64 F)child parent previous bs pl rows n bo arr tx log builder msg fence first frames:Ycx u bs tx msg fence first frames ->List.In(parent,previous)frames ->YcG u parent previous ->mapped u ->YH parent ->w2n child+280<=w2n parent ->Ya u(strlit "child")child ->YeN u parent previous bs pl rows n bo arr tx log builder msg fence first ->YLj u parent bs pl rows n bo arr tx log builder msg fence first ->Ywe u parent fence ->forall hp old fresh warm,YZ9 u bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->forall Extra P:word 64 ->Prop, (forall a,P a ->YfzO bs tx msg((old++fresh)++warm)parent fence a \/Extra a) -> (forall a,Extra a ->w2n a+8<=w2n hp) -> (forall l data cap,Yl u parent 88=panSem.Word l ->Yl u l 0=panSem.Word data ->Yl u l 16=panSem.Word(n2w cap) ->cap<dimword 64 ->w2n data<scratchStart ->forall a,Extra a ->w2n a+8<=w2n data \/w2n data+8*cap<=w2n a) -> (forall b len,YeY u parent b len ->forall a,Extra a ->w2n a+8<=w2n b \/w2n b+len<=w2n a) ->YjJ u parent P/\Yws u P.
Proof.
intros C In Pk Mu Fr Above Ch I Logs Floor hp old fresh warm L Extra P Sub BoundX LogX RelX.
pose proof(proj1 L)as(Ptr&_&Limit&_&_&FM&MF&FH&_).
assert(High:w2n hp<=scratchStart)by exact Limit.
pose proof Fr as(Pf&Roof&_);change(w2n parent+280<=2965299200)in Roof.
split.
- destruct(Logs u eq_refl hp old fresh warm L)as(l&data&count&cap&Slot&Vec&Low&Top&Pos&Fit&Gap&Apart).
pose proof(Floor l data Slot(proj1 Vec))as Bound.
exists l,data,count,cap;repeat first[split;[assumption|]].
intros a Pa B;destruct(Sub a Pa)as[[A|A]|X];[exact(Apart a A B)| |].
2:{ specialize(BoundX a X);destruct B as[(i&J& ->)|Span].
- rewrite Yq in BoundX by(cbn in J;change(dimword 64)with 18446744073709551616;intuition lia);lia.
- destruct(LogX l data cap Slot(proj1 Vec)(proj2(proj2 Vec))ltac:(pose proof(w2n_lt l);lia)ltac:(lia)a X);lia. }
destruct B as[(i&J& ->)|Span];[rewrite Yq in A by(cbn in J;change(dimword 64)with 18446744073709551616;intuition lia)|];lia.
- pose proof(Yf8m u parent previous(YfC u parent previous Pk))as Own0.
destruct Pk as(tab&kk&nn&oo&cc&sz&st&Htab&_).
assert(Etab:load_table(memory u)parent 136=tab)by(unfold load_table;unfold Yl in Htab;now rewrite Htab).
set(Q:=fun a=>Yi1 bs tx msg((old++fresh)++warm)a \/(w2n a+8<=w2n fence \/Extra a)).
assert(Below:forall a,Q a ->w2n a+8<=w2n hp).
{ intros a[A|[A|A]];[exact(YuH u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 L)a A)|lia|exact(BoundX a A)]. }
assert(Incl:forall a,P a ->Q a \/w2n parent<=w2n a).
{ intros a Pa;destruct(Sub a Pa)as[[[[Read|(i&J& ->)]| ->]|Early]|X];[left;now left| | |left;right;now left|left;right;now right];right.
- assert(i<=232)by(unfold YB3 in J;repeat destruct J as[<-|J];try contradiction;lia).
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Arr:forall keys nodes ord cap size stride,YnX u tab keys nodes ord cap size stride ->forall ns,Yl u tab 40=panSem.Word ns ->w2n ns<scratchStart ->forall a,Q a ->YOJ u tab stride a).
{ intros keys nodes ord cap size stride Ready ns N40 Heap a[A|A].
- exact(YfHI u bs pl rows n bo arr tx log builder msg fence first frames parent previous hp old fresh warm C In L tab Htab keys nodes ord cap size stride Ready ns N40 Heap a A).
- refine(Yf9Y u tab keys nodes ord cap size stride a Ready _ ns N40 Heap).
intros k o c K O Cap Small KO.
assert(Seg:YeY u parent k(w2n o+(c+1)*8-w2n k)).
{ exists tab,k,ns,o,c;split;[exact Htab|split;[exact K|split;[exact N40|split;[exact O|split;[exact Cap|split;[exact Small|split;[exact Heap|split;[reflexivity|lia]]]]]]]]. }
destruct A as[A|X];[|destruct(RelX _ _ Seg a X);[left|right];lia].
destruct C as(owns&Rt&Res);destruct(Res parent previous In _ _ Seg);left;lia. }
assert(D0:QbAr.parent_deletion_sites u bs tx msg((old++fresh)++warm)parent).
{ apply(Yf8e u parent hp bs tx msg((old++fresh)++warm)Mu Fr(proj1(proj1 I))Ptr Limit).
destruct(Yf8f u u parent Own0 eq_refl eq_refl(fun _ A=>A))as(Own&keys&nodes&ord&cap&size&stride&R&Order).
split;[exact Own|split;[exact(YfR4 u parent child Mu(proj1(proj1 I))Ch Above Fr)|]].
exists keys,nodes,ord,cap,size,stride;split;[exact R|split;[exact Order|]].
rewrite Etab in R|- *;intros ns Ns Lo a A;exact(Arr keys nodes ord cap size stride R ns Ns Lo a(or_introl A)). }
intros en dst src At D S;right;left.
destruct(Yf8V u en parent dst(proj1 Mu)(proj1(proj1 I))At D)as(caller&Call&Mem2&Dom2& ->).
destruct(D0 caller Call Dom2)as(Field&keys&nodes&ord&cap&size&stride&R&Order&Keep&_).
assert(E:load_table(memory caller)parent 136=tab)by(rewrite<-Etab;unfold load_table;now rewrite Field).
rewrite E in D|- *;rewrite Etab in R,Order,Keep.
destruct(Yf8R u en bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Mu L At)as(stop&Ptr' &Lo&Hi).
assert(Re:YnX en tab keys nodes ord cap size stride).
{ refine(YWM u en tab keys nodes ord cap size stride R(YbH _ _ _ _ At)_ _).
- intros low(h&H&B&_);change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp))in Ptr;rewrite Ptr in H;injection H as<-.
exists stop;split;[exact Ptr'|lia].
- intros a A;rewrite Mem2;exact(Keep a A). }
assert(Fields:forall i,i<88 ->Yl en tab i=Yl u tab i).
{ destruct Order as(_&_&_&_&Top).
intros i Off;unfold Yl;rewrite Mem2;apply Keep;left;rewrite Yq by(pose proof(w2n_lt parent);lia);lia. }
apply(Yf7m en tab _ _ Incl).
refine(Yf7q en tab keys nodes ord cap size stride parent Q(path_mapped _ _ _ _ Mu At)D Re Order _ _).
+intros a A;specialize(Below a A);lia.
+refine(Yf85 en tab keys nodes ord cap size stride Q(path_mapped _ _ _ _ Mu At)D Re _ _).
*intros a A;specialize(Below a A);exists stop;split;[exact Ptr'|lia].
*intros x Hit a A;specialize(Below a A).
refine(Yf88 en x tab keys nodes ord cap size stride a(path_mapped _ _ _ _ Mu At)D Re _ _ Hit).
-- exists stop;split;[exact Ptr'|lia].
-- apply(Yf89 en tab keys nodes ord cap size stride parent a Re Order);[lia|].
intros ns N LowNode ks nd os c K32 N40 O48 C80 SmallCap.
rewrite Fields in N,K32,N40,O48,C80 by lia.
exact(Arr keys nodes ord cap size stride R ns N LowNode a A ks nd os c K32 N40 O48 C80 SmallCap).
Qed.
Theorem YfzS {F}(u:state 64 F)child parent previous bs pl rows n bo arr tx log builder msg fence first frames:Ycx u bs tx msg fence first frames ->List.In(parent,previous)frames ->YcG u parent previous ->mapped u ->YH parent ->w2n child+280<=w2n parent ->Ya u(strlit "child")child ->YeN u parent previous bs pl rows n bo arr tx log builder msg fence first ->YLj u parent bs pl rows n bo arr tx log builder msg fence first ->Ywe u parent fence ->forall hp old fresh warm,YZ9 u bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->let P:=YfzO bs tx msg((old++fresh)++warm)parent fence in YjJ u parent P/\Yws u P.
Proof.
intros C In Pk Mu Fr Above Ch I Logs Floor hp old fresh warm L P.
refine(YfzR u child parent previous bs pl rows n bo arr tx log builder msg fence first frames C In Pk Mu Fr Above Ch I Logs Floor hp old fresh warm L(fun _=>False)P _ _ _ _).
- intros a A;now left.
- intros a[].
- intros l d c S D K Sm H a[].
- intros b len Seg a[].
Qed.
End QbOt.
Module QI8.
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
Import QN Qaa QZ Qap Q74.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QY5 Qey QfB QbOt QaR Qat QcF Qbi Qgw Q8g QaJ.
Lemma Y5i {F}(s t:state 64 F)hp top base specs xs ys:memory t=memory s ->List.Forall2(YaU s base)specs xs ->List.Forall2(YaU t base)specs ys -> (forall r,List.In r xs ->Ybl s hp r) ->(forall r,List.In r ys ->Ybl t top r) ->xs=ys.
Proof.
intros Mem X;revert ys;induction X as[|spec r rest xs Bound X IH];intros ys Y Rx Ry;inversion Y;subst;[reflexivity|].
lazymatch goal with Other:YaU t base spec ?peer|-_=>assert(E:r=peer)by(assert(A:Yo r=Yo peer)by(destruct Bound as((_&A) &_);destruct Other as((_&B) &_);unfold Yl in A,B;rewrite Mem in B;congruence);rewrite<-(YrX s hp r(Rx r(or_introl eq_refl))), <-(YrX t top peer(Ry peer(or_introl eq_refl))),A;unfold YEc,YQU,Yl;now rewrite Mem);subst peer end.
f_equal;apply IH;[assumption|intros q I;apply Rx;now right|intros q I;apply Ry;now right].
Qed.
Definition Ykl {F}(s:state 64 F)bs tx msg fence first parent:=forall l data cap,Yl s parent 88=panSem.Word l ->Yl s l 0=panSem.Word data ->Yl s l 16=panSem.Word(n2w cap) ->cap<dimword 64 ->w2n data<scratchStart ->w2n msg+176<=w2n data/\exists owns,Y7 s bs tx msg fence first owns/\owns data(8*cap).
Lemma YfzT {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first parent previous:YH parent ->YcG s parent previous ->w2n fence<=w2n msg ->w2n fence<=scratchStart ->Ykl s bs tx msg fence first parent ->YLj s parent bs pl rows n bo arr tx log builder msg fence first/\Ywe s parent fence.
Proof.
intros Fr(tab&keys&nodes&ord&max&size&stride&_&_&_& (l&data&count&cap&Slot&Vec&Low&Top&Pos&Fit&Gap&_) &_)FM FS Res.
assert(Small:cap<dimword 64)by(pose proof(w2n_lt l);lia).
specialize(Res l data cap Slot(proj1 Vec) (proj2(proj2 Vec))Small).
split.
2:{ intros l' data' S D;rewrite Slot in S;injection S as<-;rewrite(proj1 Vec)in D;injection D as<-.
destruct(N.lt_ge_cases(w2n data)scratchStart);[destruct(Res ltac:(lia))|];lia. }
intros u Mem hp old fresh warm Lay.
exists l,data,count,cap;split;[unfold Yl;rewrite Mem;exact Slot|split;[unfold YeR,Yl;rewrite Mem;exact Vec|]].
refine(conj Low(conj Top(conj Pos(conj Fit(conj Gap _))))).
pose proof(proj1 Lay)as(Hp&Al&Hi&F1&F2&F3&F4&F5&Bs&Ts&L1&L2&L3&Gr&Nd&Bd).
assert(Lim:w2n hp<=scratchStart)by exact Hi.
intros a A D.
pose proof(Yf7E u bs pl rows n bo arr tx log builder msg fence first hp old fresh warm parent(proj1 Lay)Fr a A)as Band.
destruct D as[(i&J& ->)|Span].
- rewrite Yq in Band by(cbn in J;pose proof(w2n_lt parent);intuition lia).
cbn in J;intuition lia.
- assert(Ha:w2n a+8<=w2n hp)by lia.
destruct(Res ltac:(lia))as(Above&owns&Rt&O).
destruct(YfHH s bs tx msg fence first owns data _ Rt O Above)as(h&old' &fresh' &warm' &H&B1&B2&B3&Ready&Apart).
assert(Rl:forall r,List.In r((old++fresh)++warm) ->Ybl u hp r)by(intros r I;exact(proj1(proj1 Gr r I))).
assert(E1:old=old').
{ apply(Y5i u s hp h bs _ _ _(eq_sym Mem)L1 B1);intros r I;[apply Rl|apply Ready];apply in_or_app;left;apply in_or_app;left;exact I. }
assert(E2:fresh=fresh').
{ apply(Y5i u s hp h tx _ _ _(eq_sym Mem)L2 B2);intros r I;[apply Rl|apply Ready];apply in_or_app;left;apply in_or_app;right;exact I. }
assert(E3:warm=warm').
{ apply(Y5i u s hp h msg _ _ _(eq_sym Mem)L3 B3);intros r I;[apply Rl|apply Ready];apply in_or_app;right;exact I. }
subst old' fresh' warm'.
pose proof Fr as(Pf&Roof&_).
destruct A as[[Read|(i&J& ->)]| ->].
+specialize(Apart a Read);lia.
+assert(i<=232)by(unfold YB3 in J;repeat destruct J as[<-|J];try contradiction;lia).
rewrite Yq in Ha by(pose proof(w2n_lt parent);change(scratchEnd)with 2965299200 in Roof;change(dimword 64)with 18446744073709551616;lia);lia.
+rewrite Yq in Ha by(change(scratchEnd)with 2965299200 in Roof;change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QI8.
Module QbOu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QT.
Open Scope N_scope.
Import Qae.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QnT QaE QzU QeR QaD QaJ Qvo Qbh QQy Qwr Qad.
Theorem YfzU {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp stop old fresh warm L:YbN s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->Yhe s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->Yn t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->w2n log+YP<=w2n tx ->memaddrs t=memaddrs s ->be t=be s -> (forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap";strlit "ts";strlit "bs"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) -> (forall a,Yi1 bs tx msg(L++(old++fresh)++warm)a \/w2n a+8<=w2n fence ->memory t a=memory s a) ->Yks t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Proof.
intros Live Lay Pt Al Span After Dom Byt Keys Keep.
pose proof Lay as(_&_&_&_&TxF&_).
assert(Layt:Yhe t bs pl rows n bo arr tx log builder msg fence first stop old fresh warm).
{ apply(Ysg s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm Lay Pt Al Span(Keys _ ltac:(do 4 right;now left))(Keys _ ltac:(do 3 right;now left))Dom Byt).
intros a A;apply Keep;left;destruct A as[A|[A|[A|(r&b&len&I&Sg&C)]]];[now left|right;now left|right;right;now left|].
right;right;right;exists r,b,len;split;[apply in_or_app;now right|auto]. }
refine(Yf2v s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp stop old fresh warm L Live Lay Layt(proj1 Span)After Dom Byt Keys _ _ _).
- intros a[A B];apply Keep;right;lia.
- intros a[A B];apply Keep;right;lia.
- intro Ext;destruct(Ext hp old fresh warm Lay)as(Gr&Ne);split.
2:{ intros r I b len a Sg C;apply Keep;left;right;right;right;exists r,b,len;split;[|auto].
apply in_app_or in I;apply in_or_app;destruct I;[now left|right;apply in_or_app;left;apply in_or_app;now right]. }
assert(Gt:Ydn t stop(YS bs pl rows n bo arr tx log builder fence first)(L++(old++fresh)++warm)).
{ apply(YlZ s t hp stop _ _ Gr(proj1 Span)Dom Byt).
intros r b len x I Seg Cell;apply Keep;left;right;right;right;exists r,b,len;auto. }
intros hq o2 f2 w2 Lay2.
pose proof Layt as(_&_&_&_&_&_&_&_&_&_&Bl&Tl&Wl&_).
pose proof Lay2 as(Hq2&_&_&_&_&_&_&_&_&_&Bo&To&Wo&Gr2&_).
pose proof(Ydo t stop hq Pt Hq2)as Eq;subst hq.
assert(RdA:forall x,List.In x((old++fresh)++warm) ->Ybl t stop x)by(intros x I;exact(proj1(proj1 Gt x(in_or_app _ _ _(or_intror I))))).
assert(RdB:forall x,List.In x((o2++f2)++w2) ->Ybl t stop x)by(intros x I;exact(proj1(proj1 Gr2 x I))).
assert(Eo:o2=old)by(apply(Yz4 t bs _ stop stop o2 old Bo Bl);intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;left;exact I).
assert(Ef:f2=fresh)by(apply(Yz4 t tx _ stop stop f2 fresh To Tl);intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;right;exact I).
assert(Ew:w2=warm)by(apply(Yz4 t msg _ stop stop w2 warm Wo Wl);intros x I;[apply RdB|apply RdA];apply in_or_app;right;exact I).
subst o2 f2 w2;exact(conj Gt Ne).
Qed.
End QbOu.
Module QbOv.
Import Qac.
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
Import QN QT QQ QU Qaa QaG QeR QaQ Qap QbAX QPS Qmt QbAg QCn QRk Qa4.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qvo QbOu Qnc Qab Qae QzU QaE QJ.
Definition merge_protected bs tx msg items(parent fence:word 64):footprint:=fun a=>(Yi1 bs tx msg items a \/w2n a+8<=w2n fence) \/a=(parent+n2w 88)%w.
Theorem YfzV {F}(caller s t:state 64 F)child parent rv bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp old fresh warm L:let R:=merge_protected bs tx msg(L++(old++fresh)++warm)parent fence in mapped caller ->Yj s=Yj caller ->reached Ydt caller(Yh guestFn_incorporate_child_on_success)s ->YH parent ->w2n child+280<=w2n parent ->YF s parent ->Ya s(strlit "child")child ->w2n log+YP<=w2n tx ->YbN s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->Yhe s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->YjJ s parent R ->Yws caller R ->evaluate(Yh guestFn_incorporate_child_on_success,s)=(Some(panSem.Return rv),t) ->Yks t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Proof.
intros R M Same Visit Fr Gap Ev Ch After Live Lay Own Union E.
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
pose proof Lay as(Ptr&Al&Limit&Bs&Tx&FM&MF&FH&_).
pose proof Live as(prior& (rn&_&_&_&_&_&_&Ext&_) &_).
pose proof(proj1(Ext hp old fresh warm Lay))as Gr.
assert(Low:forall a,Yi1 bs tx msg(L++(old++fresh)++warm)a \/w2n a+8<=w2n fence ->w2n a+8<=w2n hp).
{ intros a[[[A B]|[[A B]|[[A B]|(r&b&len&I&Sg&A&B)]]]|C];try lia.
pose proof(YSc s hp r b len(proj1(proj1 Gr r I))Sg);lia. }
pose proof Fr as(Pf&Roof&_).
change(w2n parent+280<=2965299200)in Roof;change(scratchStart<=w2n parent)in Pf.
change(w2n hp<=scratchStart)in Limit.
assert(Band:forall a,R a ->w2n a+8<=w2n hp \/w2n parent<=w2n a).
{ intros a[B| ->];[left;now apply Low|right;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia]. }
assert(Away:forall a,R a ->YC9 parent a/\a<>(parent+n2w 96)%w).
{ intros a[B| ->].
2:{ split;[intros i I Eq|intro Eq];apply WORD_EQ_ADD_LCANCEL in Eq;try destruct I as[<-|[<-|[<-|[<-|[]]]]];discriminate. }
specialize(Low a B).
assert(Off:forall i,i<=192 ->a<>(parent+n2w i)%w).
{ intros i Bound Eq;rewrite Eq,Yq in Low by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[intros i I;apply Off;cbn in I;intuition lia|apply Off;lia]. }
assert(Gl:globals s=globals caller)by exact(f_equal(@globals 64 F)Same).
assert(Evc:YF caller parent)by(unfold YF;now rewrite<-Gl).
assert(Pc:Yn caller hp)by(unfold Yn;now rewrite<-Gl).
pose proof(Yf7Z caller s t parent child hp rv R M Visit Fr Gap Evc Ev Ch Pc Limit Band(or_intror eq_refl)Away Own Union E)as All.
destruct(Yf73(Yh guestFn_incorporate_child_on_success)s t hp _ ltac:(vm_compute;reflexivity)Ms Ptr Al Limit E Logic.I)as(top&Pt&At&Span).
destruct(evaluate_invariants _ _ _ _ E)as(Dom&_&Byt&_).
refine(YfzU s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp top old fresh warm L Live Lay Pt At Span After Dom Byt _(fun a B=>All a(or_introl B))).
intros k I;exact(YbU k _(YbM k 12)(Yh guestFn_incorporate_child_on_success)ltac:(destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity)s t _(proj1 Ms)E).
Qed.
End QbOv.
Module Qmj.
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
Import QN QQ QU QZ QrX QeR Qap QUO QCn QRk.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QeR Qey Qmi QfB QbOt QI8 Qvo QbOv Qat Qau Qnc Qgw Qab Qae.
  Definition YcF {F}(x:state 64 F)parent b len:=YeY x parent b len \/exists l cap,Yl x parent 88=panSem.Word l/\Yl x l 0=panSem.Word b/\ Yl x l 16=panSem.Word(n2w cap) /\cap<dimword 64/\w2n b<scratchStart/\len=8*cap.
Theorem YfzW {F}(x s:state 64 F)child parent previous bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L:mapped x ->Yj s=Yj x ->YH parent ->w2n child+280<=w2n parent ->Ya x(strlit "child")child ->YeN x parent previous bs pl rows n bo arr tx log builder msg fence first ->Ycx x bs tx msg fence first[(parent,previous)] ->YcG x parent previous ->Ykl x bs tx msg fence first parent ->YbN s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L -> (forall r,List.In r L ->Yau(YcF x parent)r) ->exists hp old fresh warm,Yhe s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm/\ let R:=merge_protected bs tx msg(L++(old++fresh)++warm)parent fence in YjJ s parent R/\Yws x R.
Proof.
intros M Same Fr Gap Ch I C Full Logs(prior& (rn&_&_&_&_&_&_&Ext&_) &_)Apart.
destruct(YCH x _ _ _ _ _ _ _ _ _ _ _ _(proj2 I))as(hp&old&fresh&warm&Lay).
pose proof(proj1 Lay)as(Ptr&Al&Limit&_&_&FM&MF&FH&_).
assert(High:w2n hp<=scratchStart)by exact Limit.
destruct(YfzT x bs pl rows n bo arr tx log builder msg fence first parent previous Fr Full FM ltac:(lia)Logs)as(Own&Floor).
assert(Mem:memory s=memory x)by exact(f_equal(@memory 64 F)Same).
assert(Gl:globals s=globals x)by exact(f_equal(@globals 64 F)Same).
assert(New:Yhe s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm).
{ refine(Ysg x s bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm(proj1 Lay)_ Al(conj(N.le_refl _)Limit)_ _(f_equal(@memaddrs 64 F)Same)(f_equal(@be 64 F)Same)_).
- unfold Yn;now rewrite Gl.
- now rewrite Gl.
- now rewrite Gl.
- intros;now rewrite Mem. }
exists hp,old,fresh,warm;split;[exact New|].
set(Extra:=fun a=>exists r b len,List.In r L/\YV r b len/\YD b len a).
assert(Clear:forall b len,YcF x parent b len ->forall a,Extra a ->w2n a+8<=w2n b \/w2n b+len<=w2n a).
{ intros b len Seg a(r&c&k&J&Sg&A&B);destruct(Apart r J b len c k Seg Sg);lia. }
set(R:=merge_protected bs tx msg(L++(old++fresh)++warm)parent fence).
enough(Both:YjJ x parent R/\Yws x R).
{ split;[unfold YjJ,YeR,Yl;rewrite Mem;exact(proj1 Both)|exact(proj2 Both)]. }
refine(YfzR x child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]C(or_introl eq_refl)Full M Fr Gap Ch I Own Floor hp old fresh warm Lay Extra R _ _ _ _).
- intros a[[B|B]|B];[|left;now right|left;left;now right].
destruct B as[B|[B|[B|(r&b&len&J&Sg&A)]]].
+left;left;left;left;now left.
+left;left;left;left;right;now left.
+left;left;left;left;right;right;now left.
+apply in_app_or in J as[J|J];[right;exists r,b,len;auto|].
left;left;left;left;right;right;right;exists r,b,len;auto.
- intros a(r&b&len&J&Sg&A&B).
pose proof(proj1(Ext hp old fresh warm New))as Gr.
pose proof(YSc s hp r b len(proj1(proj1 Gr r(in_or_app _ _ _(or_introl J))))Sg);lia.
- intros l d cap Slot D K Sm H;apply Clear;right;exists l,cap;auto 8.
- intros b len Seg;apply Clear;now left.
Qed.
End Qmj.
Module QbOw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import asm.
Import lemmas.
Import SourceSemantics.
Import QZ Qaa Qap QfB Qbc QwM QN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst dispatcher.
Import ListNotations.
Import QaG.
Definition YfzX {F}(s:state 64 F):Prop:=forall ev,YF s ev ->forall l data,Yl s ev 88=panSem.Word l ->Yl s l 0=panSem.Word data ->Yl s l 16<>panSem.Word(n2w 1).
Lemma YfzY {F}(a out:state 64 F)ev rec:YF a ev ->(forall e,YF out e ->e=ev) ->YfzX a ->YH ev ->YcG a ev rec -> (forall x,YeP a ev x ->scratchStart<=w2n x ->memory out x=memory a x) ->YfzX out.
Proof.
intros Active Unique Big(Pf&Roof&_)Act K.
change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
destruct Act as(tab&keys&nodes&ord&max&size&stride&Name&_& (O&NN&KK&T&Room) & (v&d&n&m&Slot&_&Hv&Lv&_) &_).
assert(Off:forall u i,w2n u+i<dimword 64 ->w2n(u+n2w i)%w=w2n u+i)by(intros;apply Yq;lia).
intros e E q b P D Z;rewrite(Unique e E)in P.
unfold Yl in P,D,Z.
rewrite K in P by(first[left;exists tab;split;[exact Name|now left]|rewrite Off by(change(dimword 64)with 18446744073709551616;lia);lia]).
unfold Yl in Slot;rewrite Slot in P;injection P as<-.
assert(Header:forall i,List.In i[0;16] ->memory out(v+n2w i)%w=memory a(v+n2w i)%w).
{ intros i I;apply K;[right;exists v;split;[exact Slot|exists i;cbn in I|-*;tauto]|].
assert(i<=16)by(cbn in I;intuition lia);rewrite Off by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite Header in D,Z by(cbn;auto).
exact(Big ev Active v b Slot D Z).
Qed.
End QbOw.
Module QSa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaA Qak QQ Qdi QgW QaX QG.
Import SourceSemantics.
Import QaT Qbs QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qbs Qak.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaX Qb8 QeV Qd5 Qe8 Qab QdK QaA.
  Definition Yvc {F}args(b en:state 64 F):=exists vs body ls rt,extra.OPT_MMAP(eval b)args=Some vs/\lookup_code(code b)(strlit "process_unchecked_system_transaction")vs=Some(body,(ls,rt)) /\en=set_locals ls(dec_clock b).
Lemma YfzZ {F}args(b e1 e2:state 64 F):Yvc args b e1 ->Yvc args b e2 ->e1=e2.
Proof. intros(v1&b1&l1&r1&A1&L1& ->)(v2&b2&l2&r2&A2&L2& ->);rewrite A1 in A2;injection A2 as<-;rewrite L1 in L2;injection L2 as<- <- <-;reflexivity. Qed.
Theorem Yfza {F}args tail(b sys:state 64 F):let site:=Seq(panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args)tail in mapped b ->reached site b sysbody sys ->exists en,reached site b sysbody en/\Yj en=Yj b/\Yvc args b en/\(en=sys \/Y09 args b tail en sys).
Proof.
cbn zeta;intros M R;set(call:=panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args:prog 64);change(reached(Seq call tail)b sysbody sys)in R.
assert(Fn:FLOOKUP Yi(strlit "process_unchecked_system_transaction")=Some([(strlit "target",One);(strlit "data",One);(strlit "data_n",One)],(sysbody,One)))by(vm_compute;reflexivity).
destruct(Ya3 _ _ _ _ R)as[(Bad&_)|(q&t&E&Rest)];[discriminate Bad|];inversion E;subst.
- destruct(Ya3 _ _ _ _ Rest)as[(Bad&_)|(p&en&CE&Body)];[discriminate Bad|];unfold call in CE;inversion CE;subst.
match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&Args&Look&Clock)end.
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as Eq;subst p.
eexists;split;[eapply reached_child;[eapply reached_child;[constructor|exact E]|exact CE]|].
split;[reflexivity|split;[exists vs,sysbody,ls,rt;exact(conj Args(conj Look eq_refl))|left;exact(Ycu4(set_locals ls(dec_clock t))sys(proj1 M)Body)]].
- match goal with H:evaluate(call,_)=(None,_) |- _=>pose proof H as Run;unfold call in Run;destruct(YbP _ _ _ _ _ Run Logic.I)as(vs&pc&ls&rt&rv&mid&Args&Look&Body&_& ->)end.
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as Eq;subst pc.
exists(set_locals ls(dec_clock b));split.
+assert(CallAt:reached(Seq call q)b call b)by(eapply reached_child;[apply reached_root|apply seq_left_run]). eapply reached_child;[exact CallAt|];unfold call;apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|exact(YkD _ _ _ _ Run)]].
+split;[reflexivity|split;[exists vs,sysbody,ls,rt;exact(conj Args(conj Look eq_refl))|]].
right;exists rv,mid,(set_locals(locals b)mid);split;[exact Body|split;[reflexivity|split;[reflexivity|split;[eapply reached_child;[apply reached_root|exact E]|exact Rest]]]].
Qed.
Import Qd5 Qb8.
  End QSa.
Module QcE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QaQ Qap Qaa QeG QaH FrameIterationWork QJ Qab.
Import Parameters.
Import Qby ProtectedGlobal.
Import Qaa Qa7 QEx Qhh Qvj Qb1 QwK Qkz Qa2 Qbu QPT Qgp Qj5 Qbp QaP Qa3.
Import SourceSemantics.
Import QDP.
Import panSem.
Import QRh Qbv Qbu Qap Qaa Qa2 Qab.
Import lemmas.
Import SourceSemantics Parameters.
Import QT QdH.
Import asm.
Import QoT Qa7 QmZ.
Import Qaa QkO Qf0.
Import alignment.
Import QtL QF7 Quj Qcs.
Import QPW.
Import FrameIterationWork.
Import QAJ.
Import QT Qap Qa2 Qpy Qa7 Qbv Qaa QJ.
Import ProtectedGlobal Qat Qa9.
Import Qab QMs QaM QKr QCO.
Import QkN QDP QbD.
Open Scope N_scope.
  Fixpoint parked_buffers(m:QRh.YFK)(upper:word 64)(fs:list(word 64*word 64)):bool:=match fs with|(c,rc)::rest=>match rest with|(p,rp)::_=>let mark:=load_table m rc 56 in(scratchStart<=?w2n(load_table m p 24)) && (w2n(load_table m p 32)<=?w2n(load_table m p 40)) && (w2n(load_table m p 24)+w2n(load_table m p 40)<=?w2n mark) && (w2n mark<=?w2n upper) &&parked_buffers m mark rest|[]=>true end|[]=>true end.
Lemma Yfzb m u u' fs:parked_buffers m u fs=true ->w2n u<=w2n u' ->parked_buffers m u' fs=true.
Proof.
destruct fs as[|(c,rc)rest];[auto|];cbn[parked_buffers].
destruct rest as[|(p,rp)rest'];[auto|].
rewrite !Bool.andb_true_iff,!N.leb_le;intros((((A&B) &C) &D) &E)Le;repeat split;try assumption;lia.
Qed.
  Fixpoint parked_buffer_cells(fs:list(word 64*word 64))(a:word 64):Prop:=match fs with|(c,rc)::rest=>match rest with|(p,rp)::_=>a=(rc+n2w 56)%w \/a=(p+n2w 24)%w \/a=(p+n2w 32)%w \/a=(p+n2w 40)%w \/parked_buffer_cells rest a|[]=>False end|[]=>False end.
Lemma Yfzc(m m':QRh.YFK)u fs: (forall a,parked_buffer_cells fs a ->m' a=m a) ->parked_buffers m u fs=true ->parked_buffers m' u fs=true.
Proof.
revert u;induction fs as[|(c,rc)rest IH];intros u Keep;[auto|].
destruct rest as[|(p,rp)rest'];[auto|].
cbn[parked_buffers].
unfold load_table in*;rewrite !Keep by(cbn;tauto).
rewrite !Bool.andb_true_iff;intros(H&Rest);split;[exact H|].
apply IH;[intros a A;apply Keep;cbn;tauto|exact Rest].
Qed.
  Lemma Yfzd m u c rc p rp rest:parked_buffers m u((c,rc)::(p,rp)::rest)=true ->let mark:=load_table m rc 56 in scratchStart<=w2n(load_table m p 24) /\w2n(load_table m p 32)<=w2n(load_table m p 40) /\ w2n(load_table m p 24)+w2n(load_table m p 40)<=w2n mark/\w2n mark<=w2n u/\parked_buffers m mark((p,rp)::rest)=true.
Proof.
cbn[parked_buffers];rewrite !Bool.andb_true_iff,!N.leb_le;intros((((A&B) &C) &D) &E);auto.
Qed.
  Definition Yb4 {F}(start s:state 64 F):=exists ev rec tail root stack,YaE s ev rec/\nested_frames root stack((ev,rec)::tail) /\ spill_chain s ev rec((ev,rec)::tail) /\launch_chain start s root rec stack/\parked_banks(memory s)tail=true/\ Yad s ev/\ exists fp,FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) /\parked_buffers(memory s)fp((ev,rec)::tail)=true.
Lemma Yfze {F}(start s:state 64 F):Yb4 start s ->YWL start s.
Proof. intros(ev&rec&tail&root&stack&S&N&C&L&B&_);exists ev,rec,tail,root,stack;auto. Qed.
  Lemma Yfzf {F}(s:state 64 F)fp c rc p rp rest:FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->parked_buffers(memory s)fp((c,rc)::(p,rp)::rest)=true ->Yad s p.
Proof.
intros Fp Chk;destruct(Yfzd _ _ _ _ _ _ _ Chk)as(A&B&C&D&_).
exists fp;split;[exact Fp|split;[exact A|split;[exact B|lia]]].
Qed.
  Lemma Yfzg {F}(s t:state 64 F)fp c rc p rp rest:parked_buffers(memory s)fp((c,rc)::(p,rp)::rest)=true ->FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord(load_table(memory s)rc 56)) -> (forall a,a=(p+n2w 24)%w \/a=(p+n2w 32)%w \/a=(p+n2w 40)%w \/parked_buffer_cells((p,rp)::rest)a ->memory t a=memory s a) ->Yad t p/\ exists fp',FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord fp') /\parked_buffers(memory t)fp'((p,rp)::rest)=true.
Proof.
intros Chk Fp Keep;destruct(Yfzd _ _ _ _ _ _ _ Chk)as(A&B&C&D&E).
assert(L:forall i,i=24 \/i=32 \/i=40 ->load_table(memory t)p i=load_table(memory s)p i).
{ intros i I;unfold load_table;rewrite Keep;[reflexivity|destruct I as[->|[->| ->]];tauto]. }
split.
- exists(load_table(memory s)rc 56);split;[exact Fp|];rewrite !L by tauto;split;[exact A|split;[exact B|exact C]].
- exists(load_table(memory s)rc 56);split;[exact Fp|].
apply(Yfzc(memory s)(memory t));[intros a Ca;apply Keep;tauto|exact E].
Qed.
    Import QIY.
Import Q4G QT Qa7 Qap Qaa.
Import ProtectedGlobal Qab.
Import QP5 QE1.
Import ffi.
Import QAw QT.
Import FrameIterationWork QeG.
Import Qww QJ.
Import ProtectedGlobal.
Import Qaa Qab QaH QP5 QnC QE1 Qbv QaQ Qa7 QEx QwK Qbu Qa2 Qkz Qa3 Qs7 Qhh Qgp Qvj.
Lemma Yfzh fs a:parked_buffer_cells fs a -> (exists c rc,List.In(c,rc)fs/\a=(rc+n2w 56)%w) \/(exists p r i,List.In(p,r)(List.tl fs) /\(i=24 \/i=32 \/i=40) /\a=(p+n2w i)%w).
Proof.
induction fs as[|(c,rc)rest IH];[intros[]|].
destruct rest as[|(p,r)rest'];[intros[]|].
intros[A|[A|[A|[A|More]]]].
- left;exists c,rc;split;[left;reflexivity|exact A].
- right;exists p,r,24;split;[left;reflexivity|split;[left;reflexivity|exact A]].
- right;exists p,r,32;split;[left;reflexivity|split;[right;left;reflexivity|exact A]].
- right;exists p,r,40;split;[left;reflexivity|split;[right;right;reflexivity|exact A]].
- destruct(IH More)as[(c' &rc' &I&E)|(p' &r' &i&I&Ii&E)];[left;exists c',rc';split;[right;exact I|exact E]|].
right;exists p',r',i;split;[|exact(conj Ii E)].
cbn[List.tl]in I|-*;destruct rest' as[|q rest''];[destruct I|right;exact I].
Qed.
  Lemma Yfzi root stack ev rec tail a:nested_frames root stack((ev,rec)::tail) ->parked_buffer_cells((ev,rec)::tail)a ->YPS ev rec a.
Proof.
intros N C;destruct(YaK _ _ _ N)as((Fe&Gap&_) &_).
pose proof Fe as(Lo&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Tail:forall p r,List.In(p,r)tail ->w2n ev+280<=w2n r/\w2n r+104<=w2n p/\w2n p+280<=2965299200).
{ intros p r I;destruct(Ymh _ _ _ _ _ N p r I)as(Hr&Fp).
pose proof Fp as(_&Rp&_);change scratchEnd with 2965299200 in Rp.
assert(G:w2n r+104<=w2n p).
{ clear -N I;remember((ev,rec)::tail)as fs eqn:E;revert ev rec tail E I.
induction N as[ev0 root0 Frame0 Gap0|root0 stack0 parent prev tail0 child rec0 Old IH Frame0 Below Gap0];intros ev rec tail E I;injection E as E1 E2 E3;subst;[destruct I|].
destruct I as[Eq|In];[injection Eq as<- <-;destruct(YaK _ _ _ Old)as((_&Pg&_) &_);exact Pg|exact(IH parent prev tail0 eq_refl In)]. }
lia. }
assert(Off:forall b i,w2n b+i<dimword 64 ->w2n(b+n2w i)%w=w2n b+i)by(intros b i B;apply Yq;exact B).
destruct(Yfzh _ _ C)as[(c&rc& [E|I] & ->)|(p&r&i&I&Ii& ->)].
- injection E as<- <-;split;[left;exists 56;split;[lia|reflexivity]|].
intro Bad;apply(f_equal(@w2n 64))in Bad;rewrite !Off in Bad by(change(dimword 64)with 18446744073709551616;lia);lia.
- destruct(Tail c rc I)as(H1&H2&H3);split;[right;rewrite Off by(change(dimword 64)with 18446744073709551616;lia);lia|].
intro Bad;apply(f_equal(@w2n 64))in Bad;rewrite !Off in Bad by(change(dimword 64)with 18446744073709551616;lia);lia.
- destruct(Tail p r I)as(H1&H2&H3);split;[right;rewrite Off by(change(dimword 64)with 18446744073709551616;destruct Ii as[->|[->| ->]];lia);destruct Ii as[->|[->| ->]];lia|].
intro Bad;apply(f_equal(@w2n 64))in Bad;rewrite !Off in Bad by(change(dimword 64)with 18446744073709551616;destruct Ii as[->|[->| ->]];lia);destruct Ii as[->|[->| ->]];lia.
Qed.
  Lemma Yfzj {F}(s t:state 64 F)root stack ev rec tail u u':nested_frames root stack((ev,rec)::tail) ->Yeu s t ev rec ->w2n u<=w2n u' ->parked_buffers(memory s)u((ev,rec)::tail)=true ->parked_buffers(memory t)u'((ev,rec)::tail)=true.
Proof.
intros N Obs Le Chk;apply(Yfzb _ u);[|exact Le].
apply(Yfzc(memory s));[|exact Chk].
intros a A;exact(Obs a(Yfzi root stack ev rec tail a N A)).
Qed.
End QcE.
Module Qmw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QaQ Qap Qaa QaG QeG QaH FrameIterationWork QJ Qab.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import Qaa Qay Qao Qa7 QEx Qhh Qvj QwK Qkz Qa2 Qbu QPT Qgp Qj5 Qbp QG QaP Qb7 Qar Qa3.
Import SourceSemantics.
Import QKN QDP Qb0.
Import panSem.
Import Qbu Qar Qap Qaa Qa2 Qab.
Import lemmas.
Import SourceSemantics Parameters.
Import QT QQ QdH.
Import asm.
Import QoT Qao Qay Qa7 QmZ.
Import Qaa Qar QkO Qf0.
Import alignment.
Import QtL QF7 Quj Qcs.
Import QPW QAJ.
Import Qa2 Qpy Qa7.
Import ProtectedGlobal Qat Qa9.
Import QMs QaM QKr QCO.
Import QG QT QQ Qgk QaG QaH QJ Qao Qay QaP Qab.
Import Qap Qaa FrameIterationWork.
Import QJA Qar Qb7 QDP Qkz Qa3 Qb0 QkN QeG QKN QbD.
Import QcE Qbp.
Open Scope N_scope.
  Definition Yfzk {F}(start x:state 64 F):=Yb4 start x/\YIh(dec_clock x).
  Theorem Yfzl {F}(start head:state 64 F)cut:Yfzk start(Qb7.Ydf head) -> (forall x y,Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->cut<=clock y ->Yfzk start x ->Yfzk start y) ->forall x,Qbp.driver_prefix head x ->Yam Yap x=true ->cut<=clock x ->Yfzk start x.
Proof.
intros Seed Step x Past;induction Past as[|x y Past IH On Run];intros Active Time;[exact Seed|].
pose proof(evaluate_clock _ _ _ _ Run)as Cl;change(clock(dec_clock x))with(clock x-1)in Cl.
exact(Step x y Past On Run Active Time(IH On ltac:(lia))).
Qed.
Lemma Yfzm {F}(start x:state 64 F):Yfzk start x ->YWL start x.
Proof. intros(B&_);exact(Yfze start x B). Qed.
Import QkN QKN Qhh.
  Lemma Yfzn {F}(start s t:state 64 F)k:mapped s ->Yb4 start s ->YZ s ->evaluate(YR,s)=(None,t) ->source_work YA YR s=Some k -> (forall ev,YF t ev ->Yad t ev) -> (forall fp fp',FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp') -> (YfEW s t k ->Yb4 start t) ->Yb4 start t.
Proof.
intros M(ev&rec&tail&root&stack&Live&Nest&Spill&Launch&Banks&Buf&fp&Fp&Chk)Arena Run Work BufT Mono Rest.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
destruct(YfEX s t ev rec k M Fr Gap Live Arena Run Work)as[Other|(Next&Keep)];[exact(Rest Other)|].
destruct(YZa start s t root stack ev rec tail Nest Spill Launch(evaluate_clock _ _ _ _ Run)Keep)as(Sp&La).
assert(Old:parked_banks(memory t)tail=true).
{ rewrite(YfEb s t root stack ev rec tail Nest);[exact Banks|].
intros a A;apply Keep;split;[now right|];intro Eq;rewrite Eq,Yq in A by(pose proof(w2n_lt ev);lia);lia. }
pose proof(BufT ev(proj1(proj1 Next)))as Bt.
pose proof Bt as(fp' &Fp' &_).
exists ev,rec,tail,root,stack;split;[exact Next|split;[exact Nest|split;[exact Sp|split;[exact La|split;[exact Old|split;[exact Bt|]]]]]].
exists fp';split;[exact Fp'|exact(Yfzj s t root stack ev rec tail fp fp' Nest Keep(Mono fp fp' Fp Fp')Chk)].
Qed.
Import finite_map alist.
Import extra.
Import QT QJ QPP QG QQh Qow Quj QbX Qap QCu.
Import list.
Import QQ Qcs QtL Qkz QVW QF7.
Import Qa3 FrameIterationWork.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QmN QG QT QQ Qar Qsx Qhj QbY Qem QSF.
Import Qa3 FrameIterationWork Qww QAw Qao QJ QaP Qf0.
Import Qa2 Qb0 Qgp.
  Lemma Yfzo {F}(start x:state 64 F):Yb4 start x ->Yfzk start x.
Proof.
intros H;split;[exact H|].
destruct H as(ev&rec&tail&root&stack&Live&Nest&_&_&_&Buf&_).
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
exists ev,rec;split;[exact Fr|split;[exact Gap|split;[exact(proj1 Live)|exact Buf]]].
Qed.
  Lemma Yfzp {F}(start s:state 64 F):Yoy s ->Ydzc start s -> (forall ev,YF s ev ->Yad s ev) ->Yb4 start s.
Proof.
intros(p&r&E&R&Tag)(ev&rec&tail&root&stack&S&Nest&Ch&Launch)Buf.
destruct(proj1 S)as(Ev&Cur&_);unfold YF in Ev;rewrite E in Ev;injection Ev as<-;rewrite R in Cur;injection Cur as<-.
pose proof(YmQ s p r _ Ch _(spill_root s p r Tag))as Eq;injection Eq as ->.
pose proof(Buf p E)as Bp;pose proof Bp as(fp&Fp&_).
exists p,r,[],root,stack;split;[exact S|split;[exact Nest|split;[exact Ch|split;[exact Launch|split;[reflexivity|split;[exact Bp|]]]]]].
exists fp;split;[exact Fp|reflexivity].
Qed.
Import Qj5 QkN Qbu Qb0 Qgp QbF.
  Definition Yfzq {F}(start:state 64 F)lower:=forall head x y j,reached QG.entry_call start driver head ->driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->Yb4 start x ->source_work YA YR(dec_clock x)=Some j ->Yb4 start y.
  End Qmw.
Module Q8h.
Import Qnc Qb8.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaG Qai QaH QN QT QJ QQ QG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qah Qac QSa QalI QkP Qd5 QaI Qmw Qfy QkN Qb7 QcE QbD Qgm.
Import panLang.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Lemma Yfzr input ctxt s0 k b sys fin lower rv head:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaM b ->Yvc Yk2 b sys ->reached QG.entry_call start body sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->reached body sys driver head ->exists n,YBo 1 head=Some n/\ n<=30000002.
Proof.
intros D start Site Entry At U P Cut Run H.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct(Ydfu input ctxt s0 k sys fin rv lower D At Run Cut U P)as(b' &first&frame&rec&fee&n&B&R&Order&_&_&Entries).
assert(b'=b)by exact(YeT start b' b(proj1 M)B Site);subst b'.
assert(first=sys).
{ destruct Order as[E|Before];[exact E|exfalso].
destruct beacon_call_shape as(S&A).
assert(R':reached(Seq(panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")Yk2)Yof)b body first)by(rewrite<-A,<-S;exact R).
destruct(Yfza Yk2 Yof b first(path_mapped _ _ _ _ M Site)R')as(en&_&_&E&W).
assert(en=sys)by exact(YfzZ _ _ _ _ E Entry);subst en.
destruct W as[<-|(v&mid&t&Ev&_&Cl&_&Rs)];[lia|].
pose proof(Yas _ _ _ _ Rs);pose proof(evaluate_clock _ _ _ _ Ev);lia. }
subst first;destruct(Entries head H)as(_&_&Meter&Max&_);exists n;split;[exact Meter|lia].
Qed.
Lemma Yfzs {F}(start head:state 64 F): (exists n,YBo 1 head=Some n/\ n<=30000002) -> (forall ev,YF head ev ->Yad head ev) ->YWL start(Ydf head) ->Yb4 start(Ydf head).
Proof.
intros(n&Pot&_)Buf B.
apply(Yfzp start(Ydf head)(YdYU head n Pot)(YfEe _ _ B)).
exact Buf.
Qed.
Import QZV QfB QaR QZ Qj5 Q6B QCW Qey Qa2 QbCJ QwM Qab.
  Definition YJF {F}(head:state 64 F):=forall ev rec,YF head ev ->FLOOKUP(globals head)(strlit "cur_cont")=Some(ValWord rec) ->exists l,YcG head ev rec/\YEY head ev rec l/\Yl head ev 88=panSem.Word l/\ (forall a,YeP head ev a ->scratchStart<=w2n a) /\ Yl head l 16=panSem.Word(n2w 4) /\ (forall data,Yl head l 0=panSem.Word data ->scratchStart<=w2n data).
Theorem Yfzt input ctxt s0 k lower head bs tx msg fence first owns:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start driver head ->lower<=clock head -> (exists n,YBo 1 head=Some n/\ n<=30000002) ->Y4h head ->Y7 head bs tx msg fence first owns ->YJF head ->Yw9 start(Ydf head)bs tx msg fence first.
Proof.
intros D start U P At Time(n&Credit&_)Place Rt Fields.
assert(Un:YC QG.entry_call start(lower+1))by(intros p x f args b ls sh C0 S0 A E B Arenas;exact(U p x f args b ls sh C0 S0 A E ltac:(lia)Arenas)).
assert(Pn:YB QG.entry_call start(lower+1))by(intros tag x sp fp S0 B;exact(P tag x sp fp S0 ltac:(lia))).
pose proof(YdYU head n Credit)as Root.
pose proof(YfEf start(Ydf head)Root(Ydzd input ctxt s0 k lower head D Un Pn At ltac:(lia)Root Place))as B.
split.
- apply(YfRg start(Ydf head)Root B).
intros ev rec Ev Cur.
destruct B as(ev0&rec0&tail&root&stack&S&N&Ch&L&Pk).
pose proof S as((A0&C0&_) &_).
unfold YF in A0,Ev;rewrite Ev in A0;injection A0 as<-;rewrite Cur in C0;injection C0 as<-.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M At)as Mh.
destruct(Fields ev rec Ev Cur)as(l&Ph&Pl&L88&_).
assert(Mi:mapped(Ydf head))by exact Mh.
destruct(YfHG head(Ydf head)ev rec eq_refl Mh Mi Ph)as(Pi&_).
exists l;split;[exact S|split;[split;[exact Pi|split;[intros p r[]|intros tab stride _ _ _ p r b len[]]]|split;[exact Pl|exact L88]]].
- intros ev rec tail(E' &R' &Ch).
pose proof Root as(p&r&E&R&Tag).
assert(E2:FLOOKUP(globals head)(strlit "ev")=Some(ValWord ev))by exact E'.
assert(R2:FLOOKUP(globals head)(strlit "cur_cont")=Some(ValWord rec))by exact R'.
rewrite E in E2;injection E2 as<-;rewrite R in R2;injection R2 as<-.
pose proof(YmQ(Ydf head)p r _ Ch _(spill_root(Ydf head)p r Tag))as Eq;injection Eq as ->.
assert(Ri:Y7(Ydf head)bs tx msg fence first owns).
{ apply(Yji head(Ydf head)bs tx msg fence first owns Rt eq_refl eq_refl);intros;reflexivity. }
apply(YfHK(Ydf head)bs tx msg fence first owns p r Ri).
destruct(Fields p r E R)as(l&_&_&_&Scr&_);exact Scr.
Qed.
End Q8h.
Module QbOx.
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
Import QN QbOo QbFl Qvo Qat QcF.
Open Scope N_scope.
Local Opaque Yi evaluate.
  Theorem Yfzu {F}(s:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L R:let Rows:=YbN s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo in Rows L ->Rows R ->exists keep,Rows keep/\forall q,List.In q keep ->List.In q L/\List.In q R.
Proof.
intros Rows(prior& (rn&A) &Floor) (other& (rn' &B) &_).
destruct(YfzC s bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior other(ex_intro _ rn(ex_intro _ L A)) (ex_intro _ rn'(ex_intro _ R B)))as(small&Meet&Spec).
destruct Meet as(m&all&Key&Cap&Dir&Hist&RM&OH&_).
destruct A as(_&_&_&_&_&_&Ext&Cv).
destruct B as(_&_&_&_&_&_&Ext' &Cv').
destruct(YfZU small L)as(keep&I).
exists keep;split.
- exists small;split;[exists m|intros p Reg;exact(Floor p(proj1(proj1(Spec p)Reg)))].
refine(conj Key(conj Cap(conj Dir(conj Hist(conj RM(conj OH(conj _ _))))))).
+intros hp old fresh warm Lay.
destruct(Ext hp old fresh warm Lay)as((Each&Pair) &Ne).
assert(Sub:forall q,List.In q(keep++(old++fresh)++warm) ->List.In q(L++(old++fresh)++warm)).
{ intros q Hit;apply in_or_app;apply in_app_or in Hit as[Left|Right];[left;exact(proj1(proj1(I q)Left))|now right]. }
split;[split|].
*intros q Hit;exact(Each q(Sub q Hit)).
*intros q r A B;exact(Pair q r(Sub q A)(Sub r B)).
*intros q r A;exact(Ne q r(proj1(proj1(I q)A))).
+intros p Reg;destruct(Cv _(proj1(proj1(Spec p)Reg)))as(q&Hit&Eq).
exists q;split;[apply I;rewrite Eq;auto|exact Eq].
- intros q Hit;apply I in Hit as(J&Reg);split;[exact J|].
destruct(Cv' _(proj2(proj1(Spec _)Reg)))as(r&K&Eq).
destruct RM as(hp&old&fresh&warm&Lay).
pose proof(proj1(proj1(proj1(Ext hp old fresh warm Lay))q(in_or_app _ _ _(or_introl J))))as Q.
pose proof(proj1(proj1(proj1(Ext' hp old fresh warm Lay))r(in_or_app _ _ _(or_introl K))))as T.
now rewrite<-(Yba s hp hp r q T Q Eq).
Qed.
End QbOx.
Module QbOy.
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
Import QbBS Qtq QLt QZ QT QU Qgp QeY Qb1 QdM Qaa QbBR Qap QfB QbD QbDs QQ QCn QN QbAq QdU Qar Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
  Definition Yfzv(ev rec a:word 64):= (exists off,off<64/\a=(rec+n2w off)%w) \/w2n ev<=w2n a.
Lemma Yfzw {F}(s:state 64 F)ev rec:YH ev ->scratchStart<=w2n rec ->YcG s ev rec ->YjJ s ev(Yfzv ev rec).
Proof.
intros Fe Rlo(tab&keys&nodes&ord&cap&size&stride&P136&Rd&Order&Own&Rb&Lh&Cl).
pose proof Order as(O1&O2&O3&O4&O5).
destruct Own as(l&data&count&c&L88&Words&Sl&Lp&Pos&Fit&Span&Disj).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
pose proof(Lh l L88)as Lt.
pose proof(w2n_lt l)as Ll.
exists l,data,count,c;split;[exact L88|split;[exact Words|split;[exact Sl|split;[exact Lp|split;[exact Pos|split;[exact Fit|split;[exact Span|]]]]]]].
assert(Ro:forall off,off<64 ->w2n(rec+n2w off)%w=w2n rec+off)by(intros off O;apply Yq;change(dimword 64)with 18446744073709551616 in*;lia).
assert(Lo:forall i,List.In i[0;8;16] ->w2n(l+n2w i)%w=w2n l+i)by(intros i I;apply Yq;cbn in I;change(dimword 64)with 18446744073709551616 in*;intuition lia).
assert(Small:c<dimword 64)by(change(dimword 64)with 18446744073709551616 in*;lia).
destruct(Cl l data c L88(proj1 Words)(proj2(proj2 Words))Small)as(S1&S2).
intros a X W;destruct W as[(i&Ii& ->)|(Dlo&Dhi)];destruct X as[(off&Off&E)|Hi].
- apply(f_equal(@w2n 64))in E;rewrite Lo,Ro in E by assumption;lia.
- rewrite Lo in Hi by assumption;cbn in Ii;intuition lia.
- subst a;rewrite Ro in*by assumption.
destruct(N.lt_ge_cases(w2n data)scratchStart)as[Low|High].
+destruct(S2 Low(c-1)ltac:(lia))as((hp&_&End&Limit) &_).
change(w2n Yy)with scratchStart in Limit;lia.
+specialize(S1 High);lia.
- lia.
Qed.
Import QZV.
Lemma Yfzx {F}(s t:state 64 F)ev rec l:YjJ s ev(Yfzv ev rec) ->Yl s ev 88=panSem.Word l ->Yl t ev 88=panSem.Word l -> (forall i,List.In i[0;8;16] ->Yl t l i=Yl s l i) ->YjJ t ev(Yfzv ev rec).
Proof.
intros(l0&data&count&cap&Old& (V0&V8&V16) &Rest)L T Keep.
rewrite L in Old;injection Old as<-.
exists l,data,count,cap;split;[exact T|split;[|exact Rest]].
split;[rewrite Keep by(cbn;auto);exact V0|split;rewrite Keep by(cbn;auto);assumption].
Qed.
Definition YOq {F}(s:state 64 F)ev rec l:= (w2n rec+104<=w2n l/\YjJ s ev(Yfzv ev rec)) /\ YEY s ev rec l/\Yl s ev 88=panSem.Word l.
Lemma Yfzy {F}(s:state 64 F)ev rec tail l:YH ev ->xinv ev rec tail l s ->YOq s ev rec l.
Proof.
intros Fe(S& (Act&_) &Pl&L).
split;[split;[|exact(Yfzw s ev rec Fe(YcS s ev rec S)Act)]|exact(conj Pl L)].
destruct Act as(tab&keys&nodes&ord&cap&size&stride&_&_& (O1&O2&O3&O4&_) &_&Rb&Lh&_).
specialize(Lh l L);lia.
Qed.
Definition Y75 {F}(en:state 64 F)ev rec l(s:state 64 F):= (YaE s ev rec/\YOq s ev rec l) /\Yad s ev/\YZ s/\ Yeu en s ev rec/\YiG en s ev rec.
Lemma Yfzz {F}(en s t:state 64 F)ev rec l entry rv:mapped s ->YH ev ->w2n rec+104<=w2n ev ->Ya s(strlit "e")ev ->Ya s(strlit "log")entry ->Y75 en ev rec l s ->evaluate(Yh guestFn_log_append,s)=(Some(panSem.Return rv),t) ->Y75 en ev rec l t.
Proof.
intros M Fe Gap E Log((Sx& (Lo&Own) &Plx&L88) &Bf&Ba&Obs&Gas)Run.
pose proof(YcS s ev rec Sx)as Rlo.
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
pose proof Ba as(cursor&fb&sb& (Hc&Fb&Sb) & (A1&Lim&A3&A4&A5&Ac&A7&A8)).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Band:forall a,Yfzv ev rec a ->w2n a+8<=w2n cursor \/scratchStart<=w2n a).
{ intros a[(i&I& ->)|Hi];right;[rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia|lia]. }
change scratchStart with(w2n Yy)in Lim.
destruct(Yf8b s t ev entry cursor rv(Yfzv ev rec)M Fe Hc Lim Band ltac:(right;rewrite Off by lia;lia)Own E Log Run)as(OwnT&Keep).
assert(Kev:forall a,w2n ev<=w2n a ->memory t a=memory s a)by(intros a A;apply Keep;right;exact A).
assert(Kg:forall k,List.In k YfPS ->FLOOKUP(globals t)k=FLOOKUP(globals s)k)by(intros k I;exact(YfPT s t _ k(proj1 M)I Run)).
assert(St:YaE t ev rec).
{ apply(YfPR s t ev rec Fe Gap);[intros k I;apply Kg;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];cbn;tauto|intros i I;apply Kev;rewrite Off by lia;lia| |exact Sx].
intros off O;apply Keep;left;exists off;split;[exact O|reflexivity]. }
split.
- split;[exact St|split].
+exact(conj Lo OwnT).
+split.
*intros b0 c0 B0 C0;apply Plx;unfold Yl in*;[rewrite<-(Kev(ev+n2w 8)%w ltac:(rewrite Off by lia;lia));exact B0|rewrite<-(Kev(ev+n2w 232)%w ltac:(rewrite Off by lia;lia));exact C0].
*unfold Yl in*;rewrite Kev by(rewrite Off by lia;lia);exact L88.
- split;[apply(YjP s t ev);[apply Kg;cbn;tauto|intros i I;unfold Yl;apply Kev;unfold Yn8 in I;rewrite Off by lia;lia|exact Bf]|].
split.
+destruct Own as(l0&data&count&c&L0&Words&Sl&Lp&Pos&Fit&Span&_).
assert(Fls:YHI s ev l0 cursor(fun _=>False)).
{ exists data,count,c;split;[exact Hc|split;[exact Lim|split;[exact Words|split;[exact Pos|split;[exact Fit|split;[exact Sl|split;[exact Lp|split;[exact Span|intros a[]]]]]]]]]. }
destruct(YfCP s t ev entry l0 cursor rv(fun _=>False)M ltac:(change scratchEnd with 2965299200;lia)E Log L0 Fls Run)as(stop& (d&n&c' &Hst&Hi&_) &_&Growth&Alg&_).
exists stop,fb,sb;split;[split;[exact Hst|split;[rewrite Kg by(cbn;tauto);exact Fb|rewrite Kg by(cbn;tauto);exact Sb]]|].
specialize(Alg Ac);repeat split;try lia;assumption.
+split.
*intros a A;rewrite Keep;[exact(Obs a A)|destruct A as([L|Hi] &_);[now left|right;lia]].
*refine(Yrh en s t ev rec Gas St _);intros i I;apply Kev;rewrite Off by lia;lia.
Qed.
End QbOy.
Module QbOz.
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
Import Qbt Qfa QbOy Qtq QLt QrV QZ QT QeY Qi9 Qaa Qap Qcf QAb QCw QAB QbDu QbE5 QQ Qbu Qax Qhq Qac Qe0 Qaq QJ QbK QY QN QG Qkh Qak Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Lemma Yg00 {F}(x t:state 64 F)ev rec l:YH ev ->YOq x ev rec l -> (forall i,List.In i[8;88;232] ->Yl t ev i=Yl x ev i) -> (forall a,w2n rec+104<=w2n a<w2n ev ->memory t a=memory x a) ->YOq t ev rec l.
Proof.
intros Fe((Low&Own) &Pl&L)K W.
assert(Lt:Yl t ev 88=panSem.Word l)by(rewrite K by(cbn;auto);exact L).
split;[split;[exact Low|]|split;[intros b c B C;apply Pl;rewrite<-K by(cbn;auto);assumption|exact Lt]].
refine(Yfzx x t ev rec l Own L Lt _).
destruct Own as(l0&d&n&c&P&_&_&Top&_);rewrite L in P;injection P as<-.
intros i I;apply W;destruct I as[<-|[<-|[<-|[]]]];rewrite Yq by(pose proof(w2n_lt ev);lia);lia.
Qed.
Lemma Yg01 {F}(start en:state 64 F)ev rec l:mapped start ->reached QG.entry_call start(Yh guestFn_op_log)en ->mapped en ->YH ev ->w2n rec+104<=w2n ev ->forall site f args,YfPh f=true ->YJ site f args ->YcR(Yh guestFn_op_log)en(Y75 en ev rec l)site f args.
Proof.
intros Ms Root M Fe Gap site f args B Here x p ls rt r t At((Sx&Logs) &Bf&Ba&Ox&Gx)Enter Body Fl.
pose proof(proj1 Ms)as Cs.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YfQP start en rec[]ev rec[]Cs Root M(single_frame ev rec Fe Gap)site f args B Here x p ls rt r t At(conj Sx(conj Bf(conj Ba Ox)))Enter Body Fl)as(St&Bt&At' &Ot).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
pose proof(YcS x ev rec Sx)as Rlo.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Finish:YOq t ev rec l ->YiG en t ev rec ->Y75 en ev rec l t)by(intros A G;exact(conj(conj St A)(conj Bt(conj At'(conj Ot G))))).
assert(Same:memory t=memory x ->Y75 en ev rec l t).
{ intro Mem;apply Finish.
- apply(Yg00 x t ev rec l Fe Logs);intros;unfold Yl;now rewrite Mem.
- refine(Yrh en x t ev rec Gx St _);intros;unfold Yl;now rewrite Mem. }
assert(Stack:(f=strlit "stack_pop" \/f=strlit "charge_gas" \/f=strlit "pc_add") ->Y75 en ev rec l t).
{ intros Name.
assert(Se:YcN f=true)by(destruct Name as[->|[->| ->]];reflexivity).
destruct Logs as((Low&Own) &Pl&L).
destruct(Y8o _ en ev rec l M Fe Gap site f args Se Here x p ls rt r t At(conj Sx(conj Pl L))Enter Body Fl)as(_&Pt&Lt).
apply Finish.
- split;[split;[exact Low|]|exact(conj Pt Lt)].
refine(Yfzx x t ev rec l Own L Lt _).
destruct Own as(l0&d&n&c&P&_&_&Top&_);rewrite L in P;injection P as<-.
intros i I.
assert(A:w2n(l+n2w i)%w=w2n l+i)by(apply Yq;pose proof(w2n_lt ev);cbn in I;intuition lia).
assert(K:Yna ev rec(l+n2w i)%w).
{ split;[right;lia|intros j J E;apply(f_equal w2n)in E;rewrite A,Off in E by(cbn in J;intuition lia);cbn in I;intuition lia]. }
assert(Bank:YvG x ev(l+n2w i)%w).
{ intros base cap H T;destruct(Pl base cap H T);cbn in I;intuition lia. }
exact(proj2(proj2(YD9 _ en ev rec _ _ M Fe Gap K site f args Se Here x p ls rt r t At(conj Sx(conj Bank eq_refl))Enter Body Fl))).
- refine(Yffn _ en ev rec M Fe Gap site f args _ Here x p ls rt r t At Gx Enter Body Fl).
destruct Name as[->|[->| ->]];[left|right|left];reflexivity. }
apply Ync in B;cbn in B.
destruct B as[E|[E|[E|[E|[E|[E|[E|[]]]]]]]];subst f.
- apply Stack;auto.
- exact(Same(proj1(YAW x t _ args p ls rt r YfPG(proj1 Mx)Enter Body))).
- apply Stack;auto.
- destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Safe:primitive_evm_safe_callee 6(strlit "alloc")=true)by(vm_compute;reflexivity).
exact(YfOy _ _ _ _ _ x t ex Safe(proj1 Mx)Enter Body). }
pose proof Enter as(vs&_&Look&_);rewrite(proj1 Mx)in Look.
destruct(Yed _ _ _ _ _ _ _ _ Yey Look)as(bytes& -> &Arg& ->).
destruct(Yd8(set_locals ls(dec_clock x))t bytes rv(proj1 Mx)Arg Body)as(h1&_&_&_&_&Mem&G).
exact(Same Mem).
- set(u:=set_locals ls(dec_clock x))in*.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydm,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
assert(Hit:reached QG.entry_call start Ydm u).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root At)|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Ylq _(YkU 4)Ydm ltac:(vm_compute;reflexivity)u t _(proj1 Mx)Body). }
destruct(Ys4 start u Cs Hit)as(amount&Arg&Small).
destruct(YqL u t ev rec amount rv Mu Fe Gap Ba Bf Sx Arg Small Body)as(Sz&Bz&Az&_&Hz&_).
apply Finish.
+apply(Yg00 x t ev rec l Fe Logs).
*intros i I;unfold Yl;apply Hz;[rewrite Off by(cbn in I;intuition lia);lia|..];intro Eq;apply(f_equal w2n)in Eq;rewrite !Off in Eq by(cbn in I;intuition lia);cbn in I;intuition lia.
*intros a Range;apply Hz;[lia|..];intro Eq;subst a;rewrite Off in Range by lia;lia.
+exact(Y3H start en ev rec Ms Fe Gap u t amount rv Hit Mu Gx Sx Bf Ba Arg Small Body).
- exact(Same(proj1(YAW x t _ args p ls rt r YfPH(proj1 Mx)Enter Body))).
- apply Stack;auto.
Qed.
End QbOz.
Module QbP0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qng Qap Qil QiK Qaa QZ QaV QaG QG Qaf QJ Qaq SiteTracker Qab QbF QN QT Qx4.
Open Scope N_scope.
Import Qwz QVF QlX QQi Qf5 Qca.
  Theorem Yg02 input ctxt s0 k site x child args b ls rt outcome y off:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)site x ->YJ site(strlit "run_precompile")args ->QJ.entry_call x(strlit "run_precompile")args b ls rt ->YF x child ->YH child -> (off=168 \/off=176) ->evaluate(b,set_locals ls(dec_clock x))=(outcome,y) ->Yah outcome ->Yl y child off=Yl x child off.
Proof.
intros D At Call Entry Active Fr Off Run Flow.
assert(C:code(set_clock k s0)=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YN _ _ C _ _ At)as Code.
assert(Body:b=Yia).
{ rewrite(Qca.entry_body x _ _ _ _ _ Code Entry);reflexivity. }
subst b.
assert(High:scratchStart<=w2n(child+n2w off)%w).
{ destruct Fr as(Low&Bound&_);change scratchEnd with 2965299200 in Bound.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
exact(YfGc input ctxt s0 k site x args ls rt child(child+n2w off)%w outcome y D At Call Entry Active Fr High(or_intror(ex_intro _ off(conj(or_introl Off)eq_refl))) (Y5R _ High)Run Flow).
Qed.
End QbP0.
Module QbP1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qgk QZ Qdg QaM QJ QQ QN QT QfF Qbb Qaj Qab QaH Q0u.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qaci QbL0 Q6p QcT Qav QbMb Q4I QyN Qae Qjf Qc9 QaG.
Definition Yg03(f:funname):=bool_decide(f=strlit "set_delegation").
Example delegation_body_origin:forallb(Yrq YfAU Yg03)(functions guestAst)=true/\ forallb(YaD(Yiw YfAU(fun _=>false))(fun _=>true))(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Yg04 {F}(en entry:state 64 F):code en=Yi ->reached Ya4 en YcL entry ->Yx entry=Yx en.
Proof.
intros C At;destruct delegation_body_origin as(Decl&Parents).
destruct(Ygm YfAU(fun _=>false)Yg03 Decl Parents Ya4 en entry YcL C eq_refl eq_refl At eq_refl)as(site&caller&Prior&_& [No|(f&args&ls&rt&Tag&Here&Call& ->)]);[discriminate No|].
apply bool_decide_spec in Tag;subst f;exact(YfoV en caller site args C Prior Here).
Qed.
Definition Yg05 {F}(en:state 64 F)msg:=exists key hp,Yn en hp/\w2n msg+176<=w2n hp/\sourceBase<=w2n key/\w2n key+27<=w2n hp/\Yl en msg 32=Word key.
Theorem Yg06 {F}(en entry:state 64 F)ev msg:mapped en ->YF en ev ->memaddrs en(ev+n2w 112)%w ->Yl en ev 112=Word msg ->reached Ya4 en YcL entry ->Yg05 en msg ->Yfsw entry.
Proof.
intros M E Dom Cell At(key&hp&Ptr&Bound&Low&High&Slot).
pose proof(Yg04 en entry(proj1 M)At)as Data.
assert(Mem:memory entry=memory en)by exact(f_equal fst Data).
assert(Gl:globals entry=globals en)by exact(f_equal snd Data).
assert(R:eval entry Yfhy=Some(ValWord msg)).
{ change(eval entry(Yhb 112)=Some(ValWord msg));apply(Yfl entry ev 112 msg); [rewrite Gl;exact E|rewrite(YbH _ _ _ _ At);exact Dom|unfold Yl;rewrite Mem;exact Cell]. }
exists msg,key,hp;split;[exact R|split;[unfold Yn;rewrite Gl;exact Ptr|split;[exact Bound|split;[exact Low|split;[exact High|unfold Yl;rewrite Mem;exact Slot]]]]].
Qed.
End QbP1.
Module QJd.
Import Base.
Import words alignment.
Import lemmas.
Import panSem.
Import SourceSemantics Parameters.
Import Qap QQ Qaa.
Open Scope N_scope.
Lemma Yg07 {F} (s:state 64 F)parent:mapped s ->YH parent ->forall i,i+8<=280 ->i mod 8=0 ->memaddrs s(parent+n2w i)%w.
Proof.
intros[_ D] (Low&Hi&Al)i Fit Mod;rewrite D.
change(2952790016<=w2n parent)in Low;change(w2n parent+280<=2965299200)in Hi.
apply aligned_iff in Al;change(w2n parent mod 8=0)in Al.
pose proof(Yq parent i ltac:(change(dimword 64)with 18446744073709551616;lia))as Addr.
unfold ordinaryDomain;apply pan_globalsProof.in_addresses;exists((w2n parent+i-sourceBase)/8);split.
- change((parent+n2w i)%w=(n2w sourceBase+n2w((w2n parent+i-sourceBase)/8)*n2w 8)%w).
rewrite word_mul_n2w,word_add_n2w;rewrite<-(n2w_w2n(parent+n2w i)%w)at 1;rewrite Addr;f_equal;unfold sourceBase;lia.
- change((w2n parent+i-2701131776)/8<3888119741);lia.
Qed.
End QJd.
Module QbP2.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU.
Open Scope N_scope.
Local Opaque evaluate.
Import QsD QlG QagQ Qgj QaA QaQ QQ.
Import extra.
Import alist.
Lemma Yg08 {F} f args(s t:state 64 F)r:evaluate(panLang.Call(Some(None,None))f args,s)=(r,t) ->YXt r ->r=None.
Proof.
intros E Good;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(OPT_MMAP _ _)as[vs|];[|injection E as<- <-;contradiction].
destruct(lookup_code _ _ _)as[[pc[ls sh]]|];[|injection E as<- <-;contradiction].
destruct(clock s=?0);[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[[| | | |v| |]|]u];try solve[injection E as<- <-;contradiction].
destruct(negb _);injection E as<- <-;[contradiction|reflexivity].
Qed.
Theorem Yg09 {F}(s t:state 64 F)bs frame r:mapped s ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n bs+80<dimword 64 -> (forall a,cells frame a ->w2n a<w2n bs+56 \/w2n bs+72<=w2n a) ->evaluate(YpM,s)=(r,t) ->YXt r ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros M Bl Fit Cells Run Good Held;pose proof(Yg08 _ _ s t r Run Good)as ->.
destruct(YbP _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&val&z&Args&Look&Body&_& ->).
change(Some[ValWord(n2w 1)]=Some vs)in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "track_ancestor_access")=Some([(strlit "offset",One)],(Yh guestFn_track_ancestor_access,One)))by(vm_compute;reflexivity).
destruct(YdSa s _ _ _ _ _ _ _ _(proj1 M)Fn Look)as(-> & -> & ->).
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(O:Ya en(strlit "offset")(n2w 1))by(unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
apply(holds_local frame(memory s)(memory z));[|exact Held];intros a Own.
exact(proj2(YYn en z bs(n2w 1)a val Bl O Fit(Cells a Own)Body)).
Qed.
End QbP2.
Module QbP3.
Import finite_map.
Import QY.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qb8 QG QN QT QJ Qaf SiteTracker Qac QQ Qb6 QaS QaQ Qdc Qab Qak Qah QiZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QahL QaM QnG QagH QQV QbP2 QgP Qag QU8 QdG Qh0 QahU QahT.
Theorem Yg0A input ctxt s0 k b s low bs frame:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yhl start ->reached QG.entry_call start YaM b ->YaJ low(globals b) ->(forall a,cells frame a ->w2n a+8<=low) ->FLOOKUP(globals b)(strlit "bs")=Some(ValWord bs) ->w2n bs+80<dimword 64 -> (forall a,cells frame a ->w2n a<w2n bs+56 \/w2n bs+72<=w2n a) ->caller_path(YvV(strlit "txroot"))tx_root_allocation s YaM b ->YlE YaM b(fun u=>holds frame(memory u))YdWl ->holds frame(memory b) ->holds frame(memory s).
Proof.
intros D start Sites At Floor Bound Bl Fit Apart Cut Other Held.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(YN _ _(proj1 M)_ _ At)as C.
apply(Ydrx YaM b frame YdWT(YvV(strlit "txroot"))YdWV tx_root_allocation s YaM b C);try assumption;try apply lr0;try exact contextual_prefix_checked.
- intros p H;apply Ydrv;apply Bool.orb_true_iff in H as[Lit|Pure];[apply YdWS in Lit;subst p|exact(YdWJ _ _ _ _ Pure)].
intros u v r Site Run Good Own.
destruct(Yaf _ _(proj1 QgP.block_pointer_after_init)YaM b _ u C eq_refl Site)as(_&Same).
apply(Yg09 u v bs frame r(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ At Site)));try assumption;rewrite Same;exact Bl.
- intros site caller f args body ls rt Trace Here Check Entry.
pose proof(Y8 _ _ _ _ Trace)as Visit.
pose proof(YeF _ _ _ _ _ _ _ _ _ Visit Here Entry)as Inner.
apply Bool.orb_true_iff in Check as[W|Reader].
2:{ exact(Ydrw YaM b _(returning_memory_reader 8)site caller f args body ls rt C(YdWK YaM b frame 8 C)Trace Here Reader Entry). }
pose proof Entry as(vs&_&Lookup&_);rewrite(Ydb _ _ _ _ C Trace)in Lookup.
apply Bool.orb_true_iff in W as[Paid|Fresh].
+destruct(bool_decide(f=strlit "decode_transaction"))eqn:Test.
*apply bool_decide_spec in Test;subst f.
assert(Fn:FLOOKUP Yi(strlit "decode_transaction")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_decode_transaction,One)))by(vm_compute;reflexivity).
assert(Eq:body=Yh guestFn_decode_transaction)by(eapply(Yal b _ _ _ _ _ _ _ _ C Fn);rewrite C;exact Lookup);subst body.
intros z v Run Before;exact(YdWk input ctxt s0 k b _ z low frame v D Sites At Floor Inner Bound Before Run).
*apply(Other site caller f args body ls rt Trace Here);[unfold YdWl;rewrite Paid,Test;reflexivity|exact Entry].
+apply bool_decide_spec in Fresh;subst f.
assert(Fn:FLOOKUP Yi(strlit "state_fresh_tx")=Some([],(Yh guestFn_state_fresh_tx,One)))by(vm_compute;reflexivity).
assert(Eq:body=Yh guestFn_state_fresh_tx)by(eapply(Yal b _ _ _ _ _ _ _ _ C Fn);rewrite C;exact Lookup);subst body.
intros z v Run Before;exact(YdWO input ctxt s0 k b _ z low frame v D Sites At Floor Inner Bound Before Run).
Qed.
End QbP3.
Module QbP4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qb8 QaQ Qaa Qhu Qafq QY QJ Qaq SiteTracker QbY Qb6 QG QaS QU QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import extra.
Import Qdc QS9 Qaf QY Qe0 QT QagF QaQ QrM QaM QagH QahO QahP Qag QgP QdG QbP3 QahU Qaz QeS.
Definition Yg0B {F}(start:state 64 F) (obligation:state 64 F ->word 64 ->word 64 ->word 64 ->word 64 ->word 64 ->N ->Prop):=forall block b site caller args pl arr mark n(bo bs:word 64),reached QG.entry_call start Yjs block ->lreach Yjs block site caller ->YJ site(strlit "build_mpt_indexed")args ->Some args=List.nth_error Y5k 2 ->reached Yjs block YaM b ->lreach YaM b site caller ->Ya b(strlit "pl")pl ->FLOOKUP(globals caller)Y0A=Some(ValWord arr) ->FLOOKUP(globals b)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals b)(strlit "bs")=Some(ValWord bs) ->YaJ(w2n bo+88)(globals b) ->w2n(pl+n2w 56)%w+8<=w2n bs ->w2n bs+80<=w2n arr ->w2n(YE bs)+64<=w2n arr ->w2n arr+16*n<=w2n mark ->w2n mark<=w2n bo ->holds(YdSA pl arr mark n)(memory b) ->obligation b bo bs pl arr mark n.
Definition Yg0C {F}(start:state 64 F):=Yg0B start(fun b bo bs pl arr mark n=>YlE YaM b(fun u=>holds(YdSA pl arr mark n)(memory u))YdWl).
Theorem Yg0D input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yhl start ->Yg0C start ->YdWZ start.
Proof.
intros D start Sites Writers block b s site caller args bo pl arr n mark At Path Reach Cut Rest Here Which Pl Ptr Bo Floor Room Gap Below Held.
destruct(YdWY input ctxt s0 k block site caller args pl arr D Sites At Path Here Pl Ptr)as(bs&Block&Before&After&Key).
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(Yaf _ _(proj1 QgP.block_pointer_after_init)Yjs block _ b(YN _ _ C _ _ At)eq_refl Reach)as(_&Same).
assert(Bs:FLOOKUP(globals b)(strlit "bs")=Some(ValWord bs))by(now rewrite Same).
apply(Yg0A input ctxt s0 k b s(w2n bo+88)bs(YdSA pl arr mark n)D Sites(reached_trans _ _ _ _ _ _ At Reach)Floor).
- intros a Own;specialize(Below a Own);lia.
- exact Bs.
- pose proof(w2n_lt arr);lia.
- intros a[Eq|(j&J& [->| ->])].
+change(a=(pl+n2w 56)%w)in Eq;subst a;left;lia.
+right;rewrite(Yq arr(16*j))by(pose proof(w2n_lt mark);lia);lia.
+right;unfold Ynm;rewrite(Yq arr(16*j+8))by(pose proof(w2n_lt mark);lia);lia.
- exact Cut.
- assert(Trace:lreach YaM b site caller)by(exact(YdSK _ _ _ _ _ _(YAH _ _ _ _ _ Cut)Rest)).
assert(Pb:Ya b(strlit "pl")pl).
{ unfold Ya in*;rewrite(YjI(strlit "pl")YaM b site caller ltac:(vm_compute;reflexivity)Trace)in Pl;exact Pl. }
exact(Writers block b site caller args pl arr mark n bo bs At Path Here Which Reach Trace Pb Ptr Bo Bs Floor Before After Key Room Gap Held).
- exact Held.
Qed.
End QbP4.
Module QbP5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QJ QN QT QdK QbY Qp1 QlG Qcb QtR QAV Qae Qad QeV.
Open Scope N_scope.
Local Opaque Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation Yg5:=(Yh guestFn_process_general_purpose_requests).
Local Abbreviation catalog:=YbR.
Local Abbreviation heap_bound s:=(forall hp,Yn s hp ->w2n hp<=w2n Yy).
Import Qab.
Import Qaa QU1 Qh5.
  Lemma Yg0E {F}(s:state 64 F)bo arr pl rows n bs ws:w2n pl+64<=w2n bo ->catalog s bo arr pl rows n bs ws ->forall c,c=ws \/c=(pl+n2w 48)%w \/c=(pl+n2w 56)%w ->catalog s bo arr pl rows n bs c.
Proof.
intros Order C.
pose proof C as((_&PlLow&Fit&_) & (idx&h&key&log&hdr&tab&_&_&_&_&_&_&_&Gap&_) &_).
assert(Word:forall off,16<=off<=56 ->catalog s bo arr pl rows n bs(pl+n2w off)%w).
{ intros off Bound;apply(YeZD s bo arr pl rows n bs ws _ C);rewrite Yq by(pose proof(w2n_lt bo);lia);lia. }
intros c[-> | [-> | ->]];[exact C|apply Word;lia|apply Word;lia].
Qed.
End QbP5.
Module QbP6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import alignment.
Import Qaax QED QT Qae QdY Qat QaQ QaT.
Open Scope N_scope.
Import QasA QaZg QasE QiN QcM QaE.
Theorem Yg0F {F}(s t:state 64 F)w bo arr idx suffix stop hp next:withdrawal_tables s bo arr idx w ->Ye4n s w bo arr suffix stop ->Yn s hp ->Yn t next ->w2n hp<=w2n next ->memaddrs t=memaddrs s ->be t=be s ->Yy8 s t hp(w_log w) ->Ye4n t w bo arr suffix stop.
Proof.
intros St(Order&Low&Room&Rows&h&a&d&e&Ph&Top&Group)Hp Next Grow D B Frame.
unfold Yn in Ph;rewrite Hp in Ph;injection Ph as<-.
destruct St as(old&aa&dd&ee&P&_&_&_&_&_&_&_&_&_&Past&Gap&Fit&_).
assert(End:w2n(w_ts w)+72<dimword 64)by(pose proof(w2n_lt hp);lia).
split;[exact Order|split;[exact Low|split;[exact Room|split]]].
- apply(Ye4o s t w suffix stop Rows End D);intros b n cell[(-> & ->)|(-> & ->)] [L H];apply Frame;lia.
- exists next,a,d,e;split;[exact Next|split;[lia|]].
eapply(Ycy0 s t hp next _ _ Group Grow D B);intros x Bound Away;apply(Frame x Bound).
apply(Away(w_log w)YP);left;unfold Y0Y,YcyU,journal_output_regions;auto 8.
Qed.
End QbP6.
Module QbP7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QaT Qae Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM Qe7 QaNv QNn QaNw Qnb QaNx QaNz QPX Qt3 QaT QaQ QaZf QbV QaZg Qa9 Qat QED QdY QhX QiN Qaaw Qaax QlH Qac QasE QbP6 QEC QaA.
Theorem Yg0G {F}(s t:state 64 F)bo arr idx w dest key val ret suffix stop:mapped s ->withdrawal_tables s bo arr idx w ->Ye4n s w bo arr suffix stop ->(dest=w_bt w \/dest=w_rd w \/dest=w_wr w) ->sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->Ya s(strlit "t")dest ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->Ye4n t w bo arr suffix stop.
Proof.
intros M State Passive Dest Lo Bound T K V Run.
pose proof State as(hp&a&d&e&H&_&Hi&_&J&Cap&_&_&_&_&Past&_).
destruct(Y2i(Yh guestFn_jset)s s t hp(w_log w)dest key val ret M H Hi ltac:(pose proof(w2n_lt bo);lia)J Cap T K V(reached_root _ _)Run)as(en&fin&rv&next&n&Site&Call&Frame&Clock&Te&Ke&Ve&Al&Span&_&G&D&B&Write).
assert(Gl:Y6N s en).
{ intros k Mem;rewrite G;cbn[Yys List.map List.In]in Mem;destruct Mem as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Hn:Yn en next)by(unfold Yn;rewrite G,!FLOOKUP_UPDATE;reflexivity).
pose proof(Yd3A s en bo arr idx w hp next State H Hn Al Span Gl D B Write)as In.
pose proof(Yg0F s en w bo arr idx suffix stop hp next State Passive H Hn(proj1 Span)D B Write)as Entry.
pose proof(Ye4p en fin bo arr idx w suffix stop dest key val rv(path_mapped _ _ _ _ M Site)In Entry Dest Lo Bound Te Ke Ve Call)as Out.
change(Ye4n(Yj t)w bo arr suffix stop);rewrite Frame;exact Out.
Qed.
Lemma Yg0H {F}(s t:state 64 F)bo arr idx w f key v addr val suffix stop:mapped s ->withdrawal_tables s bo arr idx w ->Ye4n s w bo arr suffix stop ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->eval s key=Some(ValWord addr) ->eval s v=Some(ValWord val) ->evaluate(YGm f key v,s)=(None,t) ->Ye4n t w bo arr suffix stop.
Proof.
intros M W Pass Lo End K V Run;pose proof W as(hp&a&d&e&_&_&_&_&_&_&Bs&Ts&_&_&_&_&_&_&_&_&_&_&_&_&_&Bslot&Rd&Wr&_).
assert(Dst:eval s(YGo f)=Some(ValWord(YLO w f)))by(destruct f;first[eapply YEi;[exact Bs|exact Bslot]|eapply YEi;[exact Ts|exact Rd]|eapply YEi;[exact Ts|exact Wr]]).
destruct(YbP _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&rv&z&Args&L&Body&_& ->).
change(extra.OPT_MMAP(eval s)[YGo f;key;v]=Some vs)in Args;cbn[extra.OPT_MMAP]in Args;rewrite Dst,K,V in Args;injection Args as<-.
unfold lookup_code in L;rewrite(proj1 M),(withdrawal_writer_lookup f)in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(S:withdrawal_tables en bo arr idx w)by(exact(Yd3S bo arr idx w s en eq_refl eq_refl eq_refl eq_refl W)).
assert(D:YLO w f=w_bt w \/YLO w f=w_rd w \/YLO w f=w_wr w)by(destruct f;cbn;auto).
assert(PassEn:Ye4n en w bo arr suffix stop)by(exact Pass).
change(Ye4n z w bo arr suffix stop);destruct f;first[exact(Ye4p en z bo arr idx w suffix stop _ addr val rv M S PassEn D Lo End eq_refl eq_refl eq_refl Body)|exact(Yg0G en z bo arr idx w _ addr val rv suffix stop M S PassEn D Lo End eq_refl eq_refl eq_refl Body)].
Qed.
End QbP7.
Module QbP8.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qas QED QiN Qcx Qae.
Open Scope N_scope.
Import QasE QD1 QI0 Qaud.
Inductive withdrawal_layout_kind:Type:= |PassiveLayout(suffix stop:word 64) |ActiveLayout(payload rows count:word 64)(builder:builder_region) |IndexedLayout(payload rows count buf:word 64).
Definition Yg0I {F} layout(s:state 64 F)w bo arr:=match layout with|PassiveLayout suffix stop=>Ye4n s w bo arr suffix stop|ActiveLayout pl rows n builder=>Ya6 s(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder|IndexedLayout pl rows n buf=>Ya6 s(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) /\ YF0 s(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)buf end.
Lemma Yg0J {F}(s t:state 64 F)pl rows n bo arr w builder:memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->Yg0I(ActiveLayout pl rows n builder)s w bo arr ->Yg0I(ActiveLayout pl rows n builder)t w bo arr.
Proof.
intros M G D B Gr;apply(active_same_data s t _ _ _ _ _ _ _ _ _ Gr);[change((memory t,globals t)=(memory s,globals s));now rewrite M,G|exact D|exact B].
Qed.
Lemma Yg0K {F}(s t:state 64 F)pl rows n bo arr w buf:memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->Yg0I(IndexedLayout pl rows n buf)s w bo arr ->Yg0I(IndexedLayout pl rows n buf)t w bo arr.
Proof.
intros M G D B(Group&Index);split;[exact(Yg0J s t pl rows n bo arr w(BuilderKeyBuffer buf)M G D B Group)|].
pose proof Group as(hp&old&fresh&H&A&Hi&_).
apply(YeBd s t(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)hp hp buf Group H);try assumption;try lia;try now rewrite G;try solve[intros;now rewrite M].
all:try solve[unfold Yn;rewrite G;exact H].
all:try solve[split;lia].
intros x _ _;exact(f_equal(fun m:word 64 ->_=>m x)M).
Qed.
End QbP8.
Module QbP9.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import QED QiN Qcx QbE Qbm Qa0 QZ.
Open Scope N_scope.
Import Ast.
Import Parameters.
Import QkW QQ QT QED QbE Qab QU Qat QaT.
Theorem Yg0L {F}(s t:state 64 F)bs pl rows n bo arr tx log builder(block:bool)spec dest key value ret:Ya6 s bs pl rows n bo arr tx log builder ->List.In spec(if block then block_rows++[YaL]else tx_rows) ->record_key_size spec=20 ->Yl s(if block then bs else tx)(record_offset spec)=Word dest ->96<=w2n key ->w2n key+20<=w2n bs ->mapped s ->Ya s(strlit "t")dest ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Ya6 t bs pl rows n bo arr tx log builder.
Proof.
intros Group In Width Field Low High M Tab K V Run.
pose proof Group as(hp&old&fresh&_&_&_&BsEnd&TxEnd&_).
refine(proj1(Ycz8 s t bs pl rows n bo arr tx log builder block spec dest key value ret Group In Field M Tab K V ltac:(rewrite Width;pose proof(w2n_lt bs);lia)_ Run)).
rewrite Width;exact(Yzg bs pl rows n log bo arr builder tx key 20 Low High ltac:(pose proof(w2n_lt hp);lia)).
Qed.
Corollary Yg0M {F}(s t:state 64 F)pl rows n bo arr idx w log builder dest key value ret:withdrawal_tables s bo arr idx w ->Ya6 s(w_bs w)pl rows n bo arr(w_ts w)log builder -> (dest=w_bt w \/dest=w_rd w \/dest=w_wr w) ->sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->mapped s ->Ya s(strlit "t")dest ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Ya6 t(w_bs w)pl rows n bo arr(w_ts w)log builder.
Proof.
intros(hp&a&d&e&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_& (_&Block) & (_&Read) & (_&Write) &Rest)Group Target Low High M T K V Run.
assert(Lo:96<=w2n key)by(unfold sourceBase in Low;lia).
destruct Target as[->|[->| ->]].
- exact(Yg0L s t _ _ _ _ _ _ _ _ _ true YaL _ key value ret Group ltac:(apply in_or_app;right;left;reflexivity)eq_refl Block Lo ltac:(lia)M T K V Run).
- exact(Yg0L s t _ _ _ _ _ _ _ _ _ false(Build_record_table 8 20 24 32)_ key value ret Group ltac:(left;reflexivity)eq_refl Read Lo ltac:(lia)M T K V Run).
- exact(Yg0L s t _ _ _ _ _ _ _ _ _ false(Build_record_table 16 20 24 32)_ key value ret Group ltac:(right;left;reflexivity)eq_refl Write Lo ltac:(lia)M T K V Run).
Qed.
End QbP9.
Module QbPA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QaT Qae Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM Qe7 QaNv QNn QaNw Qnb QaNx QaNz QPX Qt3 QaT QaQ QaZf QbV QaZg Qa9 Qat QED QdY QhX QiN Qaaw Qaax QlH Qac QEC QaA Qcx QavU QbP9.
Theorem Yg0N {F}(s t:state 64 F)bo arr idx w dest key val ret pl rows n builder:mapped s ->withdrawal_tables s bo arr idx w ->Ya6 s(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder ->(dest=w_bt w \/dest=w_rd w \/dest=w_wr w) ->sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->Ya s(strlit "t")dest ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->Ya6 t(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder.
Proof.
intros M State Passive Dest Lo Bound T K V Run.
pose proof State as(hp&a&d&e&H&_&Hi&_&J&Cap&_&_&_&_&Past&_).
destruct(Y2i(Yh guestFn_jset)s s t hp(w_log w)dest key val ret M H Hi ltac:(pose proof(w2n_lt bo);lia)J Cap T K V(reached_root _ _)Run)as(en&fin&rv&next&count&Site&Call&Frame&Clock&Te&Ke&Ve&Al&Span&_&G&D&B&Write).
assert(Gl:Y6N s en).
{ intros k Mem;rewrite G;cbn[Yys List.map List.In]in Mem;destruct Mem as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Hn:Yn en next)by(unfold Yn;rewrite G,!FLOOKUP_UPDATE;reflexivity).
pose proof(Yd3A s en bo arr idx w hp next State H Hn Al Span Gl D B Write)as In.
pose proof(YeDu s en pl rows n bo arr idx w builder hp next Passive State H Hn Al Span Gl D B Write)as Entry.
pose proof(Yg0M en fin pl rows n bo arr idx w _ builder dest key val rv In Entry Dest Lo Bound(path_mapped _ _ _ _ M Site)Te Ke Ve Call)as Out.
change(Ya6(Yj t)(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder);rewrite Frame;exact Out.
Qed.
Lemma Yg0O {F}(s t:state 64 F)bo arr idx w f key v addr val pl rows n builder:mapped s ->withdrawal_tables s bo arr idx w ->Ya6 s(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->eval s key=Some(ValWord addr) ->eval s v=Some(ValWord val) ->evaluate(YGm f key v,s)=(None,t) ->Ya6 t(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder.
Proof.
intros M W Pass Lo End K V Run;pose proof W as(hp&a&d&e&_&_&_&_&_&_&Bs&Ts&_&_&_&_&_&_&_&_&_&_&_&_&_&Bslot&Rd&Wr&_).
assert(Dst:eval s(YGo f)=Some(ValWord(YLO w f)))by(destruct f;first[eapply YEi;[exact Bs|exact Bslot]|eapply YEi;[exact Ts|exact Rd]|eapply YEi;[exact Ts|exact Wr]]).
destruct(YbP _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&rv&z&Args&L&Body&_& ->).
change(extra.OPT_MMAP(eval s)[YGo f;key;v]=Some vs)in Args;cbn[extra.OPT_MMAP]in Args;rewrite Dst,K,V in Args;injection Args as<-.
unfold lookup_code in L;rewrite(proj1 M),(withdrawal_writer_lookup f)in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(S:withdrawal_tables en bo arr idx w)by(exact(Yd3S bo arr idx w s en eq_refl eq_refl eq_refl eq_refl W)).
assert(D:YLO w f=w_bt w \/YLO w f=w_rd w \/YLO w f=w_wr w)by(destruct f;cbn;auto).
assert(PassEn:Ya6 en(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder)by(exact Pass).
change(Ya6 z(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder);destruct f;first[exact(Yg0M en z pl rows n bo arr idx w _ builder _ addr val rv S PassEn D Lo End M eq_refl eq_refl eq_refl Body)|exact(Yg0N en z bo arr idx w _ addr val rv pl rows n builder M S PassEn D Lo End eq_refl eq_refl eq_refl Body)].
Qed.
End QbPA.
Module QbPB.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import QED QiN Qcx QbE Qbm Qa0 QZ.
Open Scope N_scope.
Import Ast.
Import Parameters.
Import QQ QT QED QbE Qab QU Qat QaT Qaug QI0.
Theorem Yg0P {F}(s t:state 64 F)bs pl rows n bo arr tx log builder(block:bool)spec dest key value ret buf:Ya6 s bs pl rows n bo arr tx log builder ->YF0 s bs pl rows n bo arr tx log builder buf ->List.In spec(if block then block_rows++[YaL]else tx_rows) ->record_key_size spec=20 ->Yl s(if block then bs else tx)(record_offset spec)=Word dest ->96<=w2n key ->w2n key+20<=w2n bs ->mapped s ->Ya s(strlit "t")dest ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YF0 t bs pl rows n bo arr tx log builder buf.
Proof.
intros Group Index In Width Field Low High M Tab K V Run.
pose proof Group as(hp&old&fresh&_&_&_&BsEnd&TxEnd&_).
refine(YeBh s t bs pl rows n bo arr tx log builder block spec dest key value ret buf Group In Field M Tab K V ltac:(rewrite Width;pose proof(w2n_lt bs);lia)_ Index Run).
rewrite Width;exact(Yzg bs pl rows n log bo arr builder tx key 20 Low High ltac:(pose proof(w2n_lt hp);lia)).
Qed.
Corollary Yg0Q {F}(s t:state 64 F)pl rows n bo arr idx w log builder dest key value ret buf:withdrawal_tables s bo arr idx w ->Ya6 s(w_bs w)pl rows n bo arr(w_ts w)log builder ->YF0 s(w_bs w)pl rows n bo arr(w_ts w)log builder buf -> (dest=w_bt w \/dest=w_rd w \/dest=w_wr w) ->sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->mapped s ->Ya s(strlit "t")dest ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YF0 t(w_bs w)pl rows n bo arr(w_ts w)log builder buf.
Proof.
intros(hp&a&d&e&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_& (_&Block) & (_&Read) & (_&Write) &Rest)Group Index Target Low High M T K V Run.
assert(Lo:96<=w2n key)by(unfold sourceBase in Low;lia).
destruct Target as[->|[->| ->]].
- exact(Yg0P s t _ _ _ _ _ _ _ _ _ true YaL _ key value ret buf Group Index ltac:(apply in_or_app;right;left;reflexivity)eq_refl Block Lo ltac:(lia)M T K V Run).
- exact(Yg0P s t _ _ _ _ _ _ _ _ _ false(Build_record_table 8 20 24 32)_ key value ret buf Group Index ltac:(left;reflexivity)eq_refl Read Lo ltac:(lia)M T K V Run).
- exact(Yg0P s t _ _ _ _ _ _ _ _ _ false(Build_record_table 16 20 24 32)_ key value ret buf Group Index ltac:(right;left;reflexivity)eq_refl Write Lo ltac:(lia)M T K V Run).
Qed.
End QbPB.
Module QbPC.
Import Qas.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import QED QhX QaE QiN Qcx QdY QbE Qdq Qbm Qa0 Qad Qae QbO Qc2 Qau.
Open Scope N_scope.
Import QI0 QcC Qat QbV Qbi Qa9 Qb5.
Lemma Yg0R {F}(s t:state 64 F)pl rows n bo arr idx w builder hp next buf:let bs:=w_bs w in let tx:=w_ts w in let log:=w_log w in Ya6 s bs pl rows n bo arr tx log builder ->withdrawal_tables s bo arr idx w ->Yn s hp ->Yn t next ->aligned 3 next ->w2n hp<=w2n next<=w2n Yy ->Y6N s t ->memaddrs t=memaddrs s ->be t=be s ->Yy8 s t hp log ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->YF0 s bs pl rows n bo arr tx log builder buf ->YF0 t bs pl rows n bo arr tx log builder buf.
Proof.
intros bs tx log(h&old&fresh&Ptr&A&Hi&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Gr&Bounds)State H Ht Al Span Gl D B W Name Live;unfold Yn in Ptr;rewrite H in Ptr;injection Ptr as<-.
pose proof State as(hp0&a&d&e&Ph&_&_&_&_&_&_&_&_&_&Past&Gap&Fit&_&Bgap&Bt&Lr&Lw&Ls&End&_&_&_&_&_&_&Sep&Rest).
assert(SepB:=Sep log YP(or_intror(conj eq_refl eq_refl))).
destruct(Live hp old fresh H Block Tx Gr)as(r&Index&Width&Order&Ready&Apart&Scratch).
set(owns:=YdP(YbE bs pl rows n log bo arr builder tx)tx).
assert(Gr':Yeq t next owns(old++fresh)).
{ apply(Ycy0 s t hp next _ _ Gr(proj1 Span)D B);intros x Earlier Apart';apply(W x Earlier).
apply(Apart' log YP);left;unfold YbE;right;right;right;left;right;auto. }
assert(Bo:List.Forall2(YaU t bs)(block_rows++[YaL])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact D|intros x[Lo E];apply W;[lia|destruct SepB;unfold bs in*;lia]]|exact Block].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(YjB _ _ block_rows_checked _ I)|reflexivity]. }
assert(Tf:List.Forall2(YaU t tx)tx_rows fresh).
{ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact D|intros x[Lo E];apply W;unfold tx,log in*;lia]|exact Tx].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate). }
intros h xs ys P B' T' G;unfold Yn in P;rewrite Ht in P;injection P as<-.
destruct(Yrs t next next bs tx _ _ old fresh xs ys _ _ Bo Tf Gr' B' T' G)as(<- & <-).
exists r;split;[now rewrite Name|split;[exact Width|split;[exact Order|split;[|auto]]]].
pose proof Ready as(L&Width' &Wide&Content);split;[exact L|split;[exact Width'|split;[exact Wide|]]].
refine(Ygu s t hp next _ _ _(table_lanes r)_ Content(proj1 Span)Width' eq_refl D B _).
intros b len x Seg Cell;pose proof(Ydw s hp r b len Ready Seg).
unfold YD in Cell;apply W;unfold log;lia.
Qed.
End QbPC.
Module QbPD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QaT Qae Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM Qe7 QaNv QNn QaNw Qnb QaNx QaNz QPX Qt3 QaT QaQ QaZf QbV QaZg Qa9 Qat QED QdY QhX QiN Qaaw Qaax QlH Qac QEC QaA Qcx QavU QbPB QbPC Qb5 QI0.
Theorem Yg0S {F}(s t:state 64 F)bo arr idx w dest key val ret pl rows n builder buf:mapped s ->withdrawal_tables s bo arr idx w ->Ya6 s(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder ->YF0 s(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder buf ->(dest=w_bt w \/dest=w_rd w \/dest=w_wr w) ->sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->Ya s(strlit "t")dest ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->YF0 t(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder buf.
Proof.
intros M State Passive Index Dest Lo Bound T K V Run.
pose proof State as(hp&a&d&e&H&_&Hi&_&J&Cap&_&_&_&_&Past&_).
destruct(Y2i(Yh guestFn_jset)s s t hp(w_log w)dest key val ret M H Hi ltac:(pose proof(w2n_lt bo);lia)J Cap T K V(reached_root _ _)Run)as(en&fin&rv&next&count&Site&Call&Frame&Clock&Te&Ke&Ve&Al&Span&_&G&D&B&Write).
assert(Gl:Y6N s en).
{ intros k Mem;rewrite G;cbn[Yys List.map List.In]in Mem;destruct Mem as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Hn:Yn en next)by(unfold Yn;rewrite G,!FLOOKUP_UPDATE;reflexivity).
pose proof(Yd3A s en bo arr idx w hp next State H Hn Al Span Gl D B Write)as In.
pose proof(YeDu s en pl rows n bo arr idx w builder hp next Passive State H Hn Al Span Gl D B Write)as Entry.
assert(Name:FLOOKUP(globals en)(Yag false)=FLOOKUP(globals s)(Yag false))by(rewrite G,!FLOOKUP_UPDATE;reflexivity).
pose proof(Yg0R s en pl rows n bo arr idx w builder hp next buf Passive State H Hn Al Span Gl D B Write Name Index)as Indexed.
pose proof(Yg0Q en fin pl rows n bo arr idx w _ builder dest key val rv buf In Entry Indexed Dest Lo Bound(path_mapped _ _ _ _ M Site)Te Ke Ve Call)as Out.
change(YF0(Yj t)(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder buf);rewrite Frame;exact Out.
Qed.
Lemma Yg0T {F}(s t:state 64 F)bo arr idx w f key v addr val pl rows n builder buf:mapped s ->withdrawal_tables s bo arr idx w ->Ya6 s(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder ->YF0 s(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder buf ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->eval s key=Some(ValWord addr) ->eval s v=Some(ValWord val) ->evaluate(YGm f key v,s)=(None,t) ->YF0 t(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder buf.
Proof.
intros M W Pass Index Lo End K V Run;pose proof W as(hp&a&d&e&_&_&_&_&_&_&Bs&Ts&_&_&_&_&_&_&_&_&_&_&_&_&_&Bslot&Rd&Wr&_).
assert(Dst:eval s(YGo f)=Some(ValWord(YLO w f)))by(destruct f;first[eapply YEi;[exact Bs|exact Bslot]|eapply YEi;[exact Ts|exact Rd]|eapply YEi;[exact Ts|exact Wr]]).
destruct(YbP _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&rv&z&Args&L&Body&_& ->).
change(extra.OPT_MMAP(eval s)[YGo f;key;v]=Some vs)in Args;cbn[extra.OPT_MMAP]in Args;rewrite Dst,K,V in Args;injection Args as<-.
unfold lookup_code in L;rewrite(proj1 M),(withdrawal_writer_lookup f)in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(S:withdrawal_tables en bo arr idx w)by(exact(Yd3S bo arr idx w s en eq_refl eq_refl eq_refl eq_refl W)).
assert(D:YLO w f=w_bt w \/YLO w f=w_rd w \/YLO w f=w_wr w)by(destruct f;cbn;auto).
assert(PassEn:Ya6 en(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder)by(exact Pass).
change(YF0 z(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder buf);destruct f;first[exact(Yg0Q en z pl rows n bo arr idx w _ builder _ addr val rv buf S PassEn Index D Lo End M eq_refl eq_refl eq_refl Body)|exact(Yg0S en z bo arr idx w _ addr val rv pl rows n builder buf M S PassEn Index D Lo End eq_refl eq_refl eq_refl Body)].
Qed.
End QbPD.
Module QW1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QaT Qae Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA.
Import lemmas.
Import QaB Qax.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM Qe7 QaNv QNn QaNw Qnb QaNx QaNz QPX Qt3 QaT QaQ QaZf QbV QaZg Qa9 Qat QED QdY QhX QiN Qaaw Qaax Qab1 Qab3 QEC QaY QRR Q3u Qab2 Qbf QbC Qic QbP7 QbP6 QbP8 QbPA QbPD Qas.
Section PassiveCommit.
Variable layout:withdrawal_layout_kind.
Definition withdrawal_complete_tables_layout {F}(s:state 64 F)bo arr idx w:=withdrawal_tables s bo arr idx w/\Yg0I layout s w bo arr.
Lemma complete_tables_at_frame_layout {F}(s t:state 64 F)bo arr idx w:Yj t=Yj s ->withdrawal_complete_tables_layout s bo arr idx w ->withdrawal_complete_tables_layout t bo arr idx w.
Proof. intros E S;destruct layout;change(withdrawal_complete_tables_layout(Yj t)bo arr idx w);rewrite E;exact S. Qed.
Lemma complete_tables_same_layout {F} bo arr idx w:@Yd3R F(fun s=>withdrawal_complete_tables_layout s bo arr idx w).
Proof.
intros s t Mem G D B(St&Pass);split;[exact(Yd3S bo arr idx w s t Mem G D B St)|].
destruct layout as[suffix stop|pl rows n builder|pl rows n buf].
3:{ exact(Yg0K s t pl rows n bo arr w buf Mem G D B Pass). }
2:{ exact(Yg0J s t pl rows n bo arr w builder Mem G D B Pass). }
destruct St as(hp&a&d&e&H&Rest);assert(Ht:Yn t hp)by(unfold Yn;now rewrite G).
eapply(Yg0F s t w bo arr idx suffix stop hp hp);[exists hp,a,d,e;exact(conj H Rest)|exact Pass|exact H|exact Ht|lia|exact D|exact B|intros x _ _;now rewrite Mem].
Qed.
Lemma write_complete_return_layout {F}(s t:state 64 F)bo arr idx w f key v addr val:mapped s ->withdrawal_complete_tables_layout s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->eval s key=Some(ValWord addr) ->eval s v=Some(ValWord val) ->evaluate(YGm f key v,s)=(None,t) ->withdrawal_complete_tables_layout t bo arr idx w.
Proof.
intros M(W&P)L H K V Run;split;[exact(Yd3V s t bo arr idx w f key v addr val M W L H K V Run)|destruct layout as[suffix stop|pl rows n builder|pl rows n buf];[exact(Yg0H s t bo arr idx w f key v addr val suffix stop M W P L H K V Run)|exact(Yg0O s t bo arr idx w f key v addr val pl rows n builder M W P L H K V Run)|split;[exact(Yg0O s t bo arr idx w f key v addr val pl rows n(BuilderKeyBuffer buf)M W(proj1 P)L H K V Run)|exact(Yg0T s t bo arr idx w f key v addr val pl rows n(BuilderKeyBuffer buf)buf M W(proj1 P)(proj2 P)L H K V Run)]]].
Qed.
Lemma set_account_complete_layout {F}(s t:state 64 F)bo arr idx w addr val ret:mapped s ->withdrawal_complete_tables_layout s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->Ya s(strlit "a")val ->evaluate(Yh guestFn_set_account,s)=(Some(panSem.Return ret),t) ->withdrawal_complete_tables_layout t bo arr idx w.
Proof.
intros M W Lo Hi A V Run;destruct(YaG(YGm TransactionWrite(Var Local(strlit "addr"))(Var Local(strlit "a")))_ s t ret eq_refl Run)as(u&Call&End).
apply(complete_tables_at_frame_layout u t _ _ _ _(Ykz _ _ _ _ End));exact(write_complete_return_layout s u bo arr idx w TransactionWrite(Var Local(strlit "addr"))(Var Local(strlit "a"))addr val M W Lo Hi A V Call).
Qed.
Lemma set_account_call_complete_layout {F}(s t:state 64 F)bo arr idx w addr val e1 e2:mapped s ->withdrawal_complete_tables_layout s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->eval s e1=Some(ValWord addr) ->eval s e2=Some(ValWord val) ->evaluate(YBA(strlit "set_account")[e1;e2],s)=(None,t) ->withdrawal_complete_tables_layout t bo arr idx w.
Proof.
intros M W Lo Hi A V Run;destruct(Yd3X s t(strlit "set_account")e1 e2(Yh guestFn_set_account)addr val(proj1 M)ltac:(vm_compute;reflexivity)A V Run)as(en&fin&rv&E&K&Va&Entry&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
exact(complete_tables_at_frame_layout fin t _ _ _ _ Exit(set_account_complete_layout en fin bo arr idx w addr val rv Me(complete_tables_at_frame_layout s en _ _ _ _ Entry W)Lo Hi K Va E)).
Qed.
Lemma withdraw_empty_complete_layout {F}(s t:state 64 F)bo arr idx w ret:mapped s ->withdrawal_complete_tables_layout s bo arr idx w ->evaluate(Yh guestFn_destroy_storage,s)=(Some(panSem.Return ret),t) ->withdrawal_complete_tables_layout t bo arr idx w.
Proof.
intros M S Run;pose proof(YSH s t ret M(Yd3Q _ _ _ _ _(proj1 S))Run)as Data;injection Data as Mem Gl.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_);exact(complete_tables_same_layout bo arr idx w s t Mem Gl D B S).
Qed.
Lemma withdrawal_destroy_complete_layout {F}(s t:state 64 F)bo arr idx w addr ret:mapped s ->withdrawal_complete_tables_layout s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->evaluate(Yh guestFn_destroy_account,s)=(Some(panSem.Return ret),t) ->withdrawal_complete_tables_layout t bo arr idx w.
Proof.
intros M S Lo Hi A Run.
destruct(YaG(YBA(strlit "destroy_storage")[Var Local(strlit "addr")])_ s t ret eq_refl Run)as(u&Clear&Rest).
destruct(Yd3W s u(strlit "destroy_storage") (Var Local(strlit "addr")) (strlit "addr")(Yh guestFn_destroy_storage)addr(proj1 M)ltac:(vm_compute;reflexivity)A Clear)as(en&fin&v&E&Key&Entry&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
pose proof(complete_tables_at_frame_layout fin u _ _ _ _ Exit(withdraw_empty_complete_layout en fin bo arr idx w v Me(complete_tables_at_frame_layout s en _ _ _ _ Entry S)E))as U.
assert(Ku:Ya u(strlit "addr")addr)by(unfold Ya;rewrite(Yil _ _ _ _ Clear);exact A).
destruct(YaG(YBA(strlit "set_account")[Var Local(strlit "addr");Const(n2w 1)])_ u t ret eq_refl Rest)as(z&SetIt&End).
apply(complete_tables_at_frame_layout z t _ _ _ _(Ykz _ _ _ _ End));exact(set_account_call_complete_layout u z bo arr idx w addr(n2w 1)(Var Local(strlit "addr"))(Const(n2w 1)) (YI _ _ _ _ Clear M)U Lo Hi Ku eq_refl SetIt).
Qed.
Theorem withdrawal_commit_complete_layout {F}(s t:state 64 F)bo arr idx w addr val ret:mapped s ->withdrawal_complete_tables_layout s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->Ya s(strlit "a")val ->evaluate(Yh guestFn_modify_state_commit,s)=(Some(panSem.Return ret),t) ->withdrawal_complete_tables_layout t bo arr idx w.
Proof.
intros M S Lo Hi A V Run;destruct(YaG(YBA(strlit "set_account")[Var Local(strlit "addr");Var Local(strlit "a")])_ s t ret eq_refl Run)as(u&Write&Rest).
pose proof(set_account_call_complete_layout s u bo arr idx w addr val(Var Local(strlit "addr"))(Var Local(strlit "a"))M S Lo Hi A V Write)as U.
pose proof(YI _ _ _ _ Write M)as Mu.
assert(Au:Ya u(strlit "addr")addr)by(unfold Ya;rewrite(Yil _ _ _ _ Write);exact A).
destruct(Ybd _ _ _ _ _ _ _ _ Rest)as(vs&pc&ls&sh&v&mid&last&Args&L&Call&Tail& ->).
rewrite(proj1 Mu)in L;lazymatch type of Call with evaluate(_,?en)=_=>pose proof(Yb3 8(strlit "acct_is_empty")ltac:(vm_compute;reflexivity)vs pc ls sh L en mid _(proj1 Mu)Call)as Data end.
injection Data as Mem G;destruct(evaluate_invariants _ _ _ _ Call)as(D&_&B&_).
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Up:withdrawal_complete_tables_layout b bo arr idx w)by(exact(complete_tables_same_layout bo arr idx w u b Mem G D B U)).
assert(Ab:Ya b(strlit "addr")addr)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Au).
assert(Mb:mapped b)by(exact(YI _ _ _ _ Call Mu)).
lazymatch type of Tail with evaluate(Seq ?p ?q,_)=_=>destruct(YaG p q b last ret eq_refl Tail)as(z&Test&End)end.
change(withdrawal_complete_tables_layout last bo arr idx w);apply(complete_tables_at_frame_layout z last _ _ _ _(Ykz _ _ _ _ End)).
destruct(YrC _ _ _ _ Test)as[(bit&_&_&Destroy)| ->];[|exact Up].
destruct(Yd3W b z(strlit "destroy_account") (Var Local(strlit "addr")) (strlit "addr")(Yh guestFn_destroy_account)addr(proj1 Mb)ltac:(vm_compute;reflexivity)Ab Destroy)as(en&fin&v0&E&Addr&Entry&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Mb).
exact(complete_tables_at_frame_layout fin z _ _ _ _ Exit(withdrawal_destroy_complete_layout en fin bo arr idx w addr v0 Me(complete_tables_at_frame_layout b en _ _ _ _ Entry Up)Lo Hi Addr E)).
Qed.
End PassiveCommit.
Definition Yg0U(suffix stop:word 64) {F:Type} := @withdrawal_complete_tables_layout(PassiveLayout suffix stop)F.
End QW1.
Module QbPE.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qas QED QaE QiN Qcx QbE Qad Qae QbO Qc2 Qau.
Open Scope N_scope.
Import QcC Qat QbV Qa9 Qb5 Qe2 Qb3j QTm QdO QQ.
Import Parameters.
Theorem Yg0V {F}(s t:state 64 F)pl rows n bo arr idx w hp next buf cell directory floor:let bs:=w_bs w in let tx:=w_ts w in let log:=w_log w in let builder:=BuilderKeyBuffer buf in mapped s ->Ya6 s bs pl rows n bo arr tx log builder ->withdrawal_tables s bo arr idx w ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->Yn s hp ->Yn t next ->w2n hp<=w2n next<=w2n Yy ->memaddrs t=memaddrs s ->be t=be s ->Yy8 s t hp log ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->w2n log+YP<=floor ->withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros bs tx log builder M(h&old&fresh&Ptr&A&Hi&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Gr&Bounds)State(h0&parts&records&zones&Dir&Snap&Live&Floor&Bound&Regions)H Ht Span D B W Name Accounts Limit.
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof(proj1 Dir)as Ph0;unfold Yn in Ph0;rewrite H in Ph0;injection Ph0 as<-.
pose proof State as(hp0&a&d&e&Ph&_&_&_&_&_&_&_&_&_&Past&Gap&Fit&_&Bgap&Bt&Lr&Lw&Ls&End&_&_&_&_&_&_&Sep&Rest).
assert(SepB:=Sep log YP(or_intror(conj eq_refl eq_refl))).
destruct(Live hp old fresh H Block Tx Gr)as(r&Index&Width&Order&Ready&Apart&Scratch&Protected).
set(owns:=YdP(YbE bs pl rows n log bo arr builder tx)tx).
assert(Journal:owns log YP).
{ left;unfold YbE;right;right;right;left;right;auto. }
assert(Bo:Ypp s t bs 80).
{ split;[exact D|intros x[Lo E];apply W;[lia|destruct SepB;unfold bs in*;lia]]. }
assert(Tf:Ypp s t tx 72).
{ split;[exact D|intros x[Lo E];apply W;unfold tx,log in*;lia]. }
assert(Keep:forall q b len a,List.In q(old++fresh) ->YV q b len ->YD b len a ->memory t a=memory s a).
{ intros q base len x Member Seg Cell;destruct(proj1 Gr q Member)as(Q&Frame).
pose proof(Ydw s hp q base len Q Seg)as(_&LimitQ).
pose proof(Frame log YP base len Journal Seg)as Out.
unfold YD in Cell;unfold YU in Out;apply W;lia. }
destruct(YeAI s t hp next bs pl rows n bo arr tx log builder old fresh Block Tx Gr(proj1 Span)ltac:(pose proof(w2n_lt hp);lia)ltac:(pose proof(w2n_lt hp);lia)D B Bo Tf Keep)as(Bt' &Tt' &After).
exists next,parts,records,zones;split.
- exact(Yen9 s t hp next directory parts records zones floor log M Dir Floor Limit Ht(proj1 Span)D B Accounts W).
- split.
+exists old,fresh;split;[exact Bt'|split;[exact Tt'|split;[exact After|]]].
destruct Snap as(xs&ys&X&Y&Old&Separated).
destruct(Yrs s hp hp bs tx _ _ old fresh xs ys _ _ Block Tx Gr X Y Old)as(<- & <-).
exact Separated.
+split;[|exact(conj Floor(conj(ltac:(lia):floor<=w2n next)Regions))].
intros h xs ys Ptr B' T' G;unfold Yn in Ptr,Ht;rewrite Ht in Ptr;injection Ptr as<-.
destruct(Yrs t next next bs tx _ _ old fresh xs ys _ _ Bt' Tt' After B' T' G)as(<- & <-).
exists r;split;[now rewrite Name|split;[exact Width|split;[exact Order|split;[|exact(conj Apart(conj Scratch Protected))]]]].
pose proof Ready as(L&Width' &Wide&Content);split;[exact L|split;[exact Width'|split;[exact Wide|]]].
refine(Ygu s t hp next _ _ _(table_lanes r)_ Content(proj1 Span)Width' eq_refl D B _).
intros base len x Seg Cell;pose proof(Ydw s hp r base len Ready Seg).
unfold YD in Cell;apply W;unfold log;lia.
Qed.
End QbPE.
Module QbPF.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qas QED QiN Qcx QbE Qbm Qa0 QZ.
Open Scope N_scope.
Import Ast.
Import Parameters.
Import QQ QT QED QbE Qab QU Qat QaT QF9 Qe2 Qaz.
Theorem Yg0W {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor(block:bool)spec dest key value ret:let builder:=BuilderKeyBuffer buf in Ya6 s bs pl rows n bo arr tx log builder ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->List.In spec(if block then block_rows++[YaL]else tx_rows) ->record_key_size spec=20 ->Yl s(if block then bs else tx)(record_offset spec)=Word dest ->96<=w2n key ->w2n key+20<=w2n bs ->mapped s ->Ya s(strlit "t")dest ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros builder Group Catalog Cell Buf Code In Width Field Low High M Tab K V Run.
pose proof Group as(hp&old&fresh&_&_&_&BsEnd&TxEnd&_).
refine(YeEA s t bs pl rows n bo arr tx log buf cell directory floor block spec dest key value ret Group Catalog Cell Buf Code In Field M Tab K V ltac:(rewrite Width;pose proof(w2n_lt bs);lia)_ Run).
intros h xs ys B Y Gr a Q;rewrite Width in Q.
destruct(Yzg bs pl rows n log bo arr builder tx key 20 Low High ltac:(pose proof(w2n_lt hp);lia)a Q)as(b&len&R&C);exists b,len;auto.
Qed.
Corollary Yg0X {F}(s t:state 64 F)pl rows n bo arr idx w buf cell directory floor dest key value ret:let bs:=w_bs w in let tx:=w_ts w in let log:=w_log w in let builder:=BuilderKeyBuffer buf in withdrawal_tables s bo arr idx w ->Ya6 s bs pl rows n bo arr tx log builder ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx -> (dest=w_bt w \/dest=w_rd w \/dest=w_wr w) ->sourceBase<=w2n key ->w2n key+27<=w2n bs ->mapped s ->Ya s(strlit "t")dest ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros bs tx log builder(hp&a&d&e&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_& (_&Block) & (_&Read) & (_&Write) &Rest)Group Catalog Cell Buf Code Target Low High M T K V Run.
assert(Lo:96<=w2n key)by(unfold sourceBase in Low;lia).
destruct Target as[->|[->| ->]].
- exact(Yg0W s t bs pl rows n bo arr tx log buf cell directory floor true YaL _ key value ret Group Catalog Cell Buf Code ltac:(apply in_or_app;right;left;reflexivity)eq_refl Block Lo ltac:(lia)M T K V Run).
- exact(Yg0W s t bs pl rows n bo arr tx log buf cell directory floor false(Build_record_table 8 20 24 32)_ key value ret Group Catalog Cell Buf Code ltac:(left;reflexivity)eq_refl Read Lo ltac:(lia)M T K V Run).
- exact(Yg0W s t bs pl rows n bo arr tx log buf cell directory floor false(Build_record_table 16 20 24 32)_ key value ret Group Catalog Cell Buf Code ltac:(right;left;reflexivity)eq_refl Write Lo ltac:(lia)M T K V Run).
Qed.
End QbPF.
Module QbPG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QaT Qae Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM Qe7 QaNv QNn QaNw Qnb QaNx QaNz QPX Qt3 QaE QaT QaQ QaZf QbV QaZg Qa9 Qat QED QdY QhX QiN Qaaw Qaax QlH Qac QEC QaA Qcx QavU Qb5 Qe2 QbPE QbPF Qaz Qas.
Theorem Yg0Y {F}(s t:state 64 F)bo arr idx w dest key val ret pl rows n buf cell directory floor:let bs:=w_bs w in let tx:=w_ts w in let log:=w_log w in let builder:=BuilderKeyBuffer buf in mapped s ->withdrawal_tables s bo arr idx w ->Ya6 s bs pl rows n bo arr tx log builder ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->w2n log+YP<=floor -> (dest=w_bt w \/dest=w_rd w \/dest=w_wr w) ->sourceBase<=w2n key ->w2n key+27<=w2n bs ->Ya s(strlit "t")dest ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros bs tx log builder M State Group Catalog Cell Buf Code Floor Dest Lo Bound T K V Run.
pose proof State as(hp&a&d&e&H&_&Hi&_&J&Cap&_&_&_&_&Past&_).
destruct(Y2i(Yh guestFn_jset)s s t hp(w_log w)dest key val ret M H Hi ltac:(pose proof(w2n_lt bo);lia)J Cap T K V(reached_root _ _)Run)as(en&fin&rv&next&count&Site&Call&Frame&Clock&Te&Ke&Ve&Al&Span&_&G&D&B&Write).
assert(Gl:Y6N s en).
{ intros k Mem;rewrite G;cbn[Yys List.map List.In]in Mem;destruct Mem as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Hn:Yn en next)by(unfold Yn;rewrite G,!FLOOKUP_UPDATE;reflexivity).
pose proof(Yd3A s en bo arr idx w hp next State H Hn Al Span Gl D B Write)as In.
pose proof(YeDu s en pl rows n bo arr idx w builder hp next Group State H Hn Al Span Gl D B Write)as Entry.
assert(Name:FLOOKUP(globals en)(Yag false)=FLOOKUP(globals s)(Yag false))by(rewrite G,!FLOOKUP_UPDATE;reflexivity).
assert(Accounts:FLOOKUP(globals en)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts"))by(rewrite G,!FLOOKUP_UPDATE;reflexivity).
pose proof(Yg0V s en pl rows n bo arr idx w hp next buf cell directory floor M Group State Catalog H Hn Span D B Write Name Accounts Floor)as Current.
apply(withdrawal_scan_catalog_frame fin t bs pl rows n bo arr tx log buf cell directory floor Frame).
exact(Yg0X en fin pl rows n bo arr idx w buf cell directory floor dest key val rv In Entry Current Cell Buf Code Dest Lo Bound(path_mapped _ _ _ _ M Site)Te Ke Ve Call).
Qed.
Lemma Yg0Z {F}(s t:state 64 F)bo arr idx w f key v addr val pl rows n buf cell directory floor:let bs:=w_bs w in let tx:=w_ts w in let log:=w_log w in let builder:=BuilderKeyBuffer buf in mapped s ->withdrawal_tables s bo arr idx w ->Ya6 s bs pl rows n bo arr tx log builder ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->w2n log+YP<=floor ->sourceBase<=w2n addr ->w2n addr+27<=w2n bs ->eval s key=Some(ValWord addr) ->eval s v=Some(ValWord val) ->evaluate(YGm f key v,s)=(None,t) ->withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros bs tx log builder M W Pass Catalog Cell Buf Code Floor Lo End K V Run.
pose proof W as(hp&a&d&e&_&_&_&_&_&_&Bs&Ts&_&_&_&_&_&_&_&_&_&_&_&_&_&Bslot&Rd&Wr&_).
assert(Dst:eval s(YGo f)=Some(ValWord(YLO w f)))by(destruct f;first[eapply YEi;[exact Bs|exact Bslot]|eapply YEi;[exact Ts|exact Rd]|eapply YEi;[exact Ts|exact Wr]]).
destruct(YbP _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&rv&z&Args&L&Body&_& ->).
change(extra.OPT_MMAP(eval s)[YGo f;key;v]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite Dst,K,V in Args;injection Args as<-.
unfold lookup_code in L;rewrite(proj1 M),(withdrawal_writer_lookup f)in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(S:withdrawal_tables en bo arr idx w)by(exact(Yd3S bo arr idx w s en eq_refl eq_refl eq_refl eq_refl W)).
assert(D:YLO w f=w_bt w \/YLO w f=w_rd w \/YLO w f=w_wr w)by(destruct f;cbn;auto).
assert(PassEn:Ya6 en bs pl rows n bo arr tx log builder)by(exact Pass).
assert(Cat:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf cell directory floor).
{ exact(withdrawal_scan_catalog_frame s en bs pl rows n bo arr tx log buf cell directory floor eq_refl Catalog). }
apply(withdrawal_scan_catalog_frame z(set_locals(locals s)z)bs pl rows n bo arr tx log buf cell directory floor eq_refl).
destruct f;first[exact(Yg0X en z pl rows n bo arr idx w buf cell directory floor _ addr val rv S PassEn Cat Cell Buf Code D Lo End M eq_refl eq_refl eq_refl Body)|exact(Yg0Y en z bo arr idx w _ addr val rv pl rows n buf cell directory floor M S PassEn Cat Cell Buf Code Floor D Lo End eq_refl eq_refl eq_refl Body)].
Qed.
End QbPG.
Module QXL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QaT Qae Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA.
Import lemmas.
Import QaB Qax.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM Qe7 QaNv QNn QaNw Qnb QaNx QaNz QPX Qt3 QaE QaT QaQ QaZf QbV QaZg Qa9 Qat QED QdY QhX QiN Qaaw Qaax Qab1 QEC QaY QRR Q3u Qab2 Qbf QbC Qic QbP7 QbP8 QbPA QbPD QbPG QbPE Qe2 QW1 Qaz Qas.
Definition Yg0a {F}(s:state 64 F)bo arr idx w pl rows n buf cell directory floor:=withdrawal_complete_tables_layout(IndexedLayout pl rows n buf)s bo arr idx w/\ withdrawal_scan_catalog s(w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf cell directory floor.
Section CatalogCommit.
Context(bo arr idx:word64)(w:withdrawal_addresses)(pl rows n buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n(w_bs w).
Hypothesis BufFit:w2n buf+64<=w2n(w_ts w).
Hypothesis CodeFit:w2n(YE(w_bs w))+52<=w2n(w_ts w).
Hypothesis JournalFloor:w2n(w_log w)+YP<=floor.
Local Definition catalog_complete {F}(s:state 64 F):=Yg0a s bo arr idx w pl rows n buf cell directory floor.
Lemma Y7a {F}(s t:state 64 F):Yj t=Yj s ->catalog_complete s ->catalog_complete t.
Proof.
intros Frame(Tables&Catalog);split.
- exact(complete_tables_at_frame_layout(IndexedLayout pl rows n buf)s t bo arr idx w Frame Tables).
- exact(withdrawal_scan_catalog_frame s t(w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf cell directory floor Frame Catalog).
Qed.
Lemma Yg0b {F}(s t:state 64 F):mapped s ->memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->catalog_complete s ->catalog_complete t.
Proof.
intros M Mem G D B(Tables&Catalog);split.
- exact(complete_tables_same_layout(IndexedLayout pl rows n buf)bo arr idx w s t Mem G D B Tables).
- pose proof(proj1 Tables)as(hp&a&d&e&H&_&High&_).
refine(Yg0V s t pl rows n bo arr idx w hp hp buf cell directory floor M(proj1(proj2 Tables)) (proj1 Tables)Catalog H ltac:(unfold Yn;rewrite G;exact H)ltac:(lia)D B _ ltac:(now rewrite G)ltac:(now rewrite G)JournalFloor).
unfold Yy8;intros x _ _;exact(f_equal(fun data=>data x)Mem).
Qed.
Lemma Yg0c {F}(s t:state 64 F)f key v addr val:mapped s ->catalog_complete s ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->eval s key=Some(ValWord addr) ->eval s v=Some(ValWord val) ->evaluate(YGm f key v,s)=(None,t) ->catalog_complete t.
Proof.
intros M(Tables&Catalog)Lo Hi K V Run;split.
- exact(write_complete_return_layout(IndexedLayout pl rows n buf)s t bo arr idx w f key v addr val M Tables Lo Hi K V Run).
- exact(Yg0Z s t bo arr idx w f key v addr val pl rows n buf cell directory floor M(proj1 Tables)(proj1(proj2 Tables))Catalog CellFit BufFit CodeFit JournalFloor Lo Hi K V Run).
Qed.
Lemma Yg0d {F}(s t:state 64 F)addr val ret:mapped s ->catalog_complete s ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->Ya s(strlit "a")val ->evaluate(Yh guestFn_set_account,s)=(Some(panSem.Return ret),t) ->catalog_complete t.
Proof.
intros M W Lo Hi A V Run;destruct(YaG(YGm TransactionWrite(Var Local(strlit "addr"))(Var Local(strlit "a")))_ s t ret eq_refl Run)as(u&Call&End).
apply(Y7a u t(Ykz _ _ _ _ End));exact(Yg0c s u TransactionWrite(Var Local(strlit "addr"))(Var Local(strlit "a"))addr val M W Lo Hi A V Call).
Qed.
Lemma Yg0e {F}(s t:state 64 F)addr val e1 e2:mapped s ->catalog_complete s ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->eval s e1=Some(ValWord addr) ->eval s e2=Some(ValWord val) ->evaluate(YBA(strlit "set_account")[e1;e2],s)=(None,t) ->catalog_complete t.
Proof.
intros M W Lo Hi A V Run;destruct(Yd3X s t(strlit "set_account")e1 e2(Yh guestFn_set_account)addr val(proj1 M)ltac:(vm_compute;reflexivity)A V Run)as(en&fin&rv&E&K&Va&Entry&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
exact(Y7a fin t Exit(Yg0d en fin addr val rv Me(Y7a s en Entry W)Lo Hi K Va E)).
Qed.
Lemma Yg0f {F}(s t:state 64 F)ret:mapped s ->catalog_complete s ->evaluate(Yh guestFn_destroy_storage,s)=(Some(panSem.Return ret),t) ->catalog_complete t.
Proof.
intros M S Run;pose proof(YSH s t ret M(Yd3Q _ _ _ _ _(proj1(proj1 S)))Run)as Data;injection Data as Mem Gl.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_);exact(Yg0b s t M Mem Gl D B S).
Qed.
Lemma Yg0g {F}(s t:state 64 F)addr ret:mapped s ->catalog_complete s ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->evaluate(Yh guestFn_destroy_account,s)=(Some(panSem.Return ret),t) ->catalog_complete t.
Proof.
intros M S Lo Hi A Run.
destruct(YaG(YBA(strlit "destroy_storage")[Var Local(strlit "addr")])_ s t ret eq_refl Run)as(u&Clear&Rest).
destruct(Yd3W s u(strlit "destroy_storage") (Var Local(strlit "addr")) (strlit "addr")(Yh guestFn_destroy_storage)addr(proj1 M)ltac:(vm_compute;reflexivity)A Clear)as(en&fin&v&E&Key&Entry&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
pose proof(Y7a fin u Exit(Yg0f en fin v Me(Y7a s en Entry S)E))as U.
assert(Ku:Ya u(strlit "addr")addr)by(unfold Ya;rewrite(Yil _ _ _ _ Clear);exact A).
destruct(YaG(YBA(strlit "set_account")[Var Local(strlit "addr");Const(n2w 1)])_ u t ret eq_refl Rest)as(z&SetIt&End).
apply(Y7a z t(Ykz _ _ _ _ End));exact(Yg0e u z addr(n2w 1)(Var Local(strlit "addr"))(Const(n2w 1)) (YI _ _ _ _ Clear M)U Lo Hi Ku eq_refl SetIt).
Qed.
Theorem Yg0h {F}(s t:state 64 F)addr val ret:mapped s ->catalog_complete s ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->Ya s(strlit "a")val ->evaluate(Yh guestFn_modify_state_commit,s)=(Some(panSem.Return ret),t) ->catalog_complete t.
Proof.
intros M S Lo Hi A V Run;destruct(YaG(YBA(strlit "set_account")[Var Local(strlit "addr");Var Local(strlit "a")])_ s t ret eq_refl Run)as(u&Write&Rest).
pose proof(Yg0e s u addr val(Var Local(strlit "addr"))(Var Local(strlit "a"))M S Lo Hi A V Write)as U.
pose proof(YI _ _ _ _ Write M)as Mu.
assert(Au:Ya u(strlit "addr")addr)by(unfold Ya;rewrite(Yil _ _ _ _ Write);exact A).
destruct(Ybd _ _ _ _ _ _ _ _ Rest)as(vs&pc&ls&sh&v&mid&last&Args&L&Call&Tail& ->).
rewrite(proj1 Mu)in L;lazymatch type of Call with evaluate(_,?en)=_=>pose proof(Yb3 8(strlit "acct_is_empty")ltac:(vm_compute;reflexivity)vs pc ls sh L en mid _(proj1 Mu)Call)as Data end.
injection Data as Mem G;destruct(evaluate_invariants _ _ _ _ Call)as(D&_&B&_).
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Up:catalog_complete b)by(exact(Yg0b u b Mu Mem G D B U)).
assert(Ab:Ya b(strlit "addr")addr)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Au).
assert(Mb:mapped b)by(exact(YI _ _ _ _ Call Mu)).
lazymatch type of Tail with evaluate(Seq ?p ?q,_)=_=>destruct(YaG p q b last ret eq_refl Tail)as(z&Test&End)end.
eapply(Y7a z);[exact(Ykz _ _ _ _ End)|].
destruct(YrC _ _ _ _ Test)as[(bit&_&_&Destroy)| ->];[|exact Up].
destruct(Yd3W b z(strlit "destroy_account") (Var Local(strlit "addr")) (strlit "addr")(Yh guestFn_destroy_account)addr(proj1 Mb)ltac:(vm_compute;reflexivity)Ab Destroy)as(en&fin&v0&E&Addr&Entry&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Mb).
exact(Y7a fin z Exit(Yg0g en fin addr v0 Me(Y7a b en Entry Up)Lo Hi Addr E)).
Qed.
End CatalogCommit.
End QXL.
Module QbPH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QaT Qae Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA.
Import lemmas.
Import Qbj.
Import panLang.
Import Qag.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM Qe7 Qan QaNv QNn QaNw Qnb QaNx QaNz QPX QG Qt3 QaT QaQ QaZf QbV QaZg Qa9 Qat QED QdY Qag QhX QiN Qaaw Qaax Qac Qab1 QEC Qbj QRR Qab2 QhB Qaq Qci Qex.
Import SourceSemantics.
Import Qu2 QDE QavV QI0 QbPC Qb5.
Example empty_keeps_index:forallb(Qag.entry_ok(Yag false)empty_account_family)(functions guestAst)=true/\keeps_key(Yag false)empty_account_family Yg7=true.
Proof. vm_compute;split;reflexivity. Qed.
Import Qcx.
Theorem Yg0i {F}(start s t:state 64 F)bo arr idx w pl rows n builder buf:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yg7 s ->withdrawal_tables s bo arr idx w ->Ya6 s(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder ->YF0 s(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder buf ->evaluate(Yg7,s)=(None,t) ->YF0 t(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder buf.
Proof.
intros M Base Site St Group Index Run;pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof St as(hp&a&d&e&Hp&Al&Hi&Sk&J&Cap&Bs&Ts&Low&Key&Past&Gap&Fit&Floor&Bgap&Btend&Lr&Lw&Ls&End&_).
assert(Range:YgZ s).
{ exists hp;split;[exact Hp|unfold Yt2;change(w2n hp<=scratchStart)in Hi;assert(sourceBase<=w2n YG)by(vm_compute;discriminate);split;[lia|exact(conj Hi Al)]]. }
destruct(YxZ QG.entry_call start 0(proj1 M)Base(Yxd start M Base)(Yg7,s)Site eq_refl _ _ Run Logic.I(N.le_0_l _)Range)as(next&Pt&_&Top&Align).
destruct(Ydh s t(Some(strlit "a"))(strlit "acct_empty")[]Run)as(pc&ls&rt&rv&z& (vs&Args&Look&Nz) &Body&Frame&L).
rewrite(proj1 Ms)in Look;destruct(YbWM(w2n hp)(strlit "acct_empty")eq_refl vs pc ls rt Look(dec_clock s)z _ Ms ltac:(exists hp;split;[exact Hp|lia])Body)as(other&Pn&Size&Bound).
assert(Pt':Yn t other)by(change(Yn(Yj t)other);rewrite Frame;exact Pn).
unfold Yn in Pt';rewrite Pt in Pt';injection Pt' as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(Yg0R s t pl rows n bo arr idx w builder hp next buf Group St Hp Pt Align(conj Size Bound));try assumption.
- intros key In;pose proof empty_withdrawal_globals as All;rewrite forallb_forall in All;specialize(All key In);apply andb_true_iff in All as(OK&Check);exact(Yao _ _ OK(_,s)(proj1 Ms)Check _ _ Run).
- intros x Old _;apply(YcbN s t hp Ms Hp Hi Run);lia.
- exact(Yao _ _(proj1 empty_keeps_index) (Yg7,s)(proj1 Ms)(proj2 empty_keeps_index)_ _ Run).
Qed.
End QbPH.
Module QbPI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QaT Qae Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA.
Import lemmas.
Import panLang.
Import Qag.
Import Parameters.
Import alignment.
Import QaX Qc7.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM Qe7 QaNv QNn QaNw Qnb QaNx QaNz QPX Qai Qaf QG Qaw Qt3 QaT QaQ QaZf QbV QaZg Qa9 Qat QED QdY Qag QhX QiN Qaaw Qaax Qab1 QEC QRR Qab2 Qc7 Qcw QhW Qh9.
Import SourceSemantics.
Import Qc1.
Example witness_withdrawal_globals:forallb(fun k=>forallb(Qag.entry_ok k Yr6)(functions guestAst)&&keeps_key k Yr6 after_block_read)Yys=true.
Proof. vm_compute;reflexivity. Qed.
Import Qah.
Local Opaque guestAst Yi.
Import QasE.
Theorem Yg0j input ctxt s0 k en last bo arr idx w nib lower rv suffix stop:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start after_block_read en ->withdrawal_tables en bo arr idx w ->Ye4n en w bo arr suffix stop ->w2n(w_bs w)<=w2n bo ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->w2n nib+64<=w2n(w_bs w) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->Ye4n last w bo arr suffix stop.
Proof.
intros D start At St(Slo&BaseLow&Room&Rows&h&aa&dd&ee&P0&Top&Group)Order Nib Nlo U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as Base;pose proof(YN _ _(proj1 M)_ _ At)as C.
pose proof St as(hp&a&d&e&Hp&Al&Hi&Sk&J&Cap&Bs&Ts&Low&Key&Past&Gap&Fit&Floor&Bgap&Btend&Lr&Lw&Ls&End&Out&Bslot&Rd&Wr&Sto&Root&Sep&Gr).
assert(Old:forall x,w2n(w_bs w)<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x L H;apply(YkW en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi H Nib);try assumption;lia. }
destruct(Yie after_block_read en last(w2n hp)rv C eq_refl eq_refl eq_refl(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Run)as(next&H&Span).
unfold Yn in P0;rewrite Hp in P0;injection P0 as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(FitTx:w2n(w_ts w)+72<dimword 64)by(pose proof(w2n_lt hp);lia).
split;[exact Slo|split;[exact BaseLow|split;[exact Room|split]]].
- apply(Ye4o en last w suffix stop Rows FitTx Dom);intros b n cell[(-> & ->)|(-> & ->)] [L Hx];apply Old;lia.
- exists next,aa,dd,ee;split;[exact H|split;[lia|]].
apply(YyO en last hp next _ _ Group(proj1 Span)Dom Byte).
intros row b n x In Seg[Lo Hx];destruct(Ydw en hp row b n(proj1(proj1 Group row In))Seg)as(L&R).
apply Old;[|lia];destruct In as[<-|[<-|[<-|[]]]];cbn[Yo YnT]in L;lia.
Qed.
End QbPI.
Module QbPJ.
Import QGw Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QeO QaT Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA.
Import lemmas.
Import QaB.
Import panLang.
Import Parameters.
Import alignment.
Import QaX Qc7.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM Qe7 Qan QaNv QNn QaNw Qnb QaNx QaNz QPX Qai QG Qt3 QaT QaQ QaZf QbV QaZg Qa9 Qat QED QdY QhX QiN Qaaw Qaax Qac Qab1 QEC QaY QRR Qab2 Qic QHD Qkt Qc7 QaU QY.
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Local Abbreviation keyexp:=(Var Local(strlit "addr"):exp 64).
Local Abbreviation one:=(Const(n2w 1):exp 64).
Import SourceSemantics.
Import QmK QyJ Qb9 Qah.
Local Opaque guestAst Yi.
Import QW1 QbPI QbP8 Qrq.
Section Lift.
Variable layout:withdrawal_layout_kind.
Lemma withdraw_record_passive_layout {F}(s t:state 64 F)bo arr idx w addr rv:mapped s ->(withdrawal_complete_tables_layout layout)s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return rv),t) ->(withdrawal_complete_tables_layout layout)t bo arr idx w.
Proof.
intros M W Lo Hi A Run;destruct(YaG(YGm BlockRead keyexp one)_ s t rv eq_refl Run)as(u&SetIt&End).
apply((complete_tables_at_frame_layout layout)u t _ _ _ _(Ykz _ _ _ _ End));exact((write_complete_return_layout layout)s u bo arr idx w BlockRead keyexp one addr(n2w 1)M W Lo Hi A eq_refl SetIt).
Qed.
Theorem withdraw_optional_complete_layout {F}(s t:state 64 F)bo arr idx w addr rv:mapped s ->(withdrawal_complete_tables_layout layout)s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr -> (forall en last v,reached opt s after_block_read en ->(withdrawal_complete_tables_layout layout)en bo arr idx w ->evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->(withdrawal_complete_tables_layout layout)last bo arr idx w) ->evaluate(opt,s)=(Some(panSem.Return rv),t) ->(withdrawal_complete_tables_layout layout)t bo arr idx w.
Proof.
intros M W Lo Hi A Witness Run.
destruct(YaG(Yep 8 "addr")_ s t rv eq_refl Run)as(u&Mark&Tail).
pose proof((write_complete_return_layout layout)s u bo arr idx w TransactionRead keyexp one addr(n2w 1)M W Lo Hi A eq_refl Mark)as U.
assert(Au:Ya u(strlit "addr")addr)by(unfold Ya;rewrite(Yil _ _ _ _ Mark);exact A).
assert(Here:reached opt s(Yoe opt)u)by(eapply reached_child;[constructor 1|apply seq_right_run;exact Mark]).
pose proof(YI _ _ _ _ Mark M)as Mu.
destruct(Yd3a _ _ _ _ addr rv Here(proj1 Mu)Au Tail)as[Frame|(m&z&fin&v&Frame&Key&Again&Block&Rest&Final)].
- exact((complete_tables_at_frame_layout layout)u t _ _ _ _ Frame U).
- assert(Mm:mapped m)by(change(mapped(Yj m));rewrite Frame;exact Mu).
pose proof((write_complete_return_layout layout)m z bo arr idx w TransactionRead keyexp one addr(n2w 1)Mm((complete_tables_at_frame_layout layout)u m _ _ _ _ Frame U)Lo Hi Key eq_refl Again)as Zt.
assert(Az:Ya z(strlit "addr")addr)by(unfold Ya;rewrite(Yil _ _ _ _ Again);exact Key).
pose proof(YI _ _ _ _ Again Mm)as Mz.
destruct(YqK _ _ _ _ addr v Block(proj1 Mz)Az Rest)as[Same|(en&f&before&last&r&Site&Entry&Ae&Record&Exit&Ab&Visit&End&Last)].
+exact((complete_tables_at_frame_layout layout)z t _ _ _ _(eq_trans Final Same)Zt).
+assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Mz).
pose proof(withdraw_record_passive_layout en f bo arr idx w addr r Me((complete_tables_at_frame_layout layout)z en _ _ _ _ Entry Zt)Lo Hi Ae Record)as Ft.
pose proof(YaP _ _ _ _ Visit)as Time;rewrite Run,End in Time.
exact((complete_tables_at_frame_layout layout)last t _ _ _ _(eq_trans Final Last)(Witness before last v Visit((complete_tables_at_frame_layout layout)f before _ _ _ _ Exit Ft)End Time)).
Qed.
Theorem output_withdrawal_optional_complete_layout input ctxt s0 k out s t bo arr idx w addr lower rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out(Yh guestFn_get_account_optional)s -> (withdrawal_complete_tables_layout layout)s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->(withdrawal_complete_tables_layout layout)t bo arr idx w.
Proof.
intros D start Out Site St Order Lo Hi A U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
apply(withdraw_optional_complete_layout s t bo arr idx w addr rv(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out Site))St Lo Hi A);[|exact Run].
intros en last v Here W End Ct;pose proof(reached_trans _ _ _ _ _ _ Site Here)as Visit.
destruct(YGE input ctxt s0 k out _ en D Out Visit)as(bs&nib&B&Nib&Above).
pose proof(proj1 W)as(hp&a&d&e&H&Al&Top&Sk&J&Cap&Bs&_);rewrite Bs in B;injection B as<-.
split;[exact(Yd3b input ctxt s0 k en last bo arr idx w nib lower v D(reached_trans _ _ _ _ _ _ Out Visit)(proj1 W)Order Nib Above U P End ltac:(lia))|].
assert(Floor':w2n YG<=w2n(w_bs w))by(destruct(proj1 W)as(h&aa&dd&ee&_&_&_&_&_&_&_&_&_&_&_&_&_&Floor&_);exact Floor).
destruct layout as[suffix stop|pl rows n builder|pl rows n buf];[exact(Yg0j input ctxt s0 k en last bo arr idx w nib lower v suffix stop D(reached_trans _ _ _ _ _ _ Out Visit)(proj1 W)(proj2 W)Order Nib Above U P End ltac:(lia))| |].
- apply(Yd6P input ctxt s0 k en last lower(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder nib v D(reached_trans _ _ _ _ _ _ Out Visit)Nib Above U P(proj2 W));[exact Floor'|exact End|lia].
- split.
+apply(Yd6P input ctxt s0 k en last lower(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)nib v D(reached_trans _ _ _ _ _ _ Out Visit)Nib Above U P(proj1(proj2 W)));[exact Floor'|exact End|lia].
+apply(YeDL input ctxt s0 k en last lower(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)nib v buf D(reached_trans _ _ _ _ _ _ Out Visit)Nib Above U P(proj1(proj2 W))(proj2(proj2 W)));[exact Floor'|exact End|lia].
Qed.
End Lift.
End QbPJ.
Module QbPK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QaT Qae Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA.
Import lemmas.
Import Qbj.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM Qe7 Qan QaNv QNn QaNw Qnb QaNx QaNz QPX QG Qt3 QaT QaQ QaZf QbV QaZg Qa9 Qat QED QdY QhX QiN Qaaw Qaax Qac Qab1 QEC Qbj QRR Qab2 QhB Qaq Qci Qex.
Import SourceSemantics.
Import Qu2 QDE QasE QbP6.
Theorem Yg0k {F}(start s t:state 64 F)bo arr idx w suffix stop:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yg7 s ->withdrawal_tables s bo arr idx w ->Ye4n s w bo arr suffix stop ->evaluate(Yg7,s)=(None,t) ->Ye4n t w bo arr suffix stop.
Proof.
intros M Base Site St Pass Run;pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof St as(hp&a&d&e&Hp&Al&Hi&Sk&J&Cap&Bs&Ts&Low&Key&Past&Gap&Fit&Floor&Bgap&Btend&Lr&Lw&Ls&End&_).
assert(Range:YgZ s).
{ exists hp;split;[exact Hp|unfold Yt2;change(w2n hp<=scratchStart)in Hi;assert(sourceBase<=w2n YG)by(vm_compute;discriminate);split;[lia|exact(conj Hi Al)]]. }
destruct(YxZ QG.entry_call start 0(proj1 M)Base(Yxd start M Base)(Yg7,s)Site eq_refl _ _ Run Logic.I(N.le_0_l _)Range)as(next&Pt&_&Top&Align).
destruct(Ydh s t(Some(strlit "a"))(strlit "acct_empty")[]Run)as(pc&ls&rt&rv&z& (vs&Args&Look&Nz) &Body&Frame&L).
rewrite(proj1 Ms)in Look;destruct(YbWM(w2n hp)(strlit "acct_empty")eq_refl vs pc ls rt Look(dec_clock s)z _ Ms ltac:(exists hp;split;[exact Hp|lia])Body)as(other&Pn&Size&Bound).
assert(Pt':Yn t other)by(change(Yn(Yj t)other);rewrite Frame;exact Pn).
unfold Yn in Pt';rewrite Pt in Pt';injection Pt' as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(Yg0F s t w bo arr idx suffix stop hp next St Pass Hp Pt Size Dom Byte).
intros x Old _;apply(YcbN s t hp Ms Hp Hi Run);lia.
Qed.
End QbPK.
Module QbPL.
Import QbPH Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QaT Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA.
Import lemmas.
Import QaB.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM Qe7 QaNv QNn QaNw Qnb QaNx QaNz QPX Qai QG Qaw Qt3 QaT QaQ QaZf QbV QaZg Qa9 Qat QED QdY QhX QiN Qaaw Qaax Qac Qab1 QEC QRR Qab2 QbC Qic QY.
Import SourceSemantics.
Import QmK Qb9 Qah.
Local Opaque guestAst Yi.
Import QbPJ QIp Qu2 Qfv QbPK QW1 QbP8 QavV.
Section Complete.
Variable layout:withdrawal_layout_kind.
Theorem output_withdrawal_account_complete_layout input ctxt s0 k out s t bo arr idx w addr lower rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out(Yh guestFn_get_account)s -> (withdrawal_complete_tables_layout layout)s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->(withdrawal_complete_tables_layout layout)t bo arr idx w.
Proof.
intros D start Out Site W Order Lo Hi A U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out Site))as Ms.
rewrite YxI in Run,Site.
destruct(Yfw _ _ _ _ _ _ _ _ _ _ Site Run)as(vs&pc&ls&rt&v&z&fin&Args&L&Here&Get&Next&Rest&Exit&Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in A;rewrite A in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Z:(withdrawal_complete_tables_layout layout)z bo arr idx w).
{ apply((output_withdrawal_optional_complete_layout layout)input ctxt s0 k out en z bo arr idx w addr lower v D Out Here((complete_tables_at_frame_layout layout)s en _ _ _ _ eq_refl W)Order Lo Hi eq_refl U P Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock fin<=clock z)in Le;lia. }
pose proof((complete_tables_at_frame_layout layout)z b _ _ _ _ eq_refl Z)as B.
destruct(YaG(If YrW Yg7 Skip)_ b fin rv eq_refl Rest)as(mid&Test&End).
apply((complete_tables_at_frame_layout layout)mid t _ _ _ _(eq_trans Exit(Ykz _ _ _ _ End))).
destruct(YrC _ _ _ _ Test)as[(flag&G&Nonzero&Call)| ->];[|exact B].
assert(E:reached Yaq out Yg7 b).
{ eapply reached_child;[eapply reached_child;[exact Next|apply seq_left_run]|].
pose proof(branch_run _ Yg7 Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
split;[exact(Ye6X start b mid bo arr idx w M(Yaa _ _ _ D)(reached_trans _ _ _ _ _ _ Out E)(proj1 B)Call)|].
destruct layout as[suffix stop|pl rows n builder|pl rows n buf];[exact(Yg0k start b mid bo arr idx w suffix stop M(Yaa _ _ _ D)(reached_trans _ _ _ _ _ _ Out E)(proj1 B)(proj2 B)Call)|exact(YeDv start b mid bo arr idx w pl rows n builder M(Yaa _ _ _ D)(reached_trans _ _ _ _ _ _ Out E)(proj1 B)(proj2 B)Call)|split;[exact(YeDv start b mid bo arr idx w pl rows n(BuilderKeyBuffer buf)M(Yaa _ _ _ D)(reached_trans _ _ _ _ _ _ Out E)(proj1 B)(proj1(proj2 B))Call)|exact(Yg0i start b mid bo arr idx w pl rows n(BuilderKeyBuffer buf)buf M(Yaa _ _ _ D)(reached_trans _ _ _ _ _ _ Out E)(proj1 B)(proj1(proj2 B))(proj2(proj2 B))Call)]].
Qed.
End Complete.
End QbPL.
Module QbPM.
Import QbPC Qas Qb5.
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
Import Qagq Qbf QaB QT Qaaz QU QQ Qac QJ Qab Qfv Qbj QN Qae Qad.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import SourceSemantics Parameters.
Import Qagr QbPL QW1 QbP8 QbP6 QavU Qaaw QhX QED Qai QG Qb9 Qah QiN QRR QEC QaO Qic.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Section Complete.
Variable layout:withdrawal_layout_kind.
Lemma complete_tables_across_journal_layout {F}(s t:state 64 F)bo arr idx w hp next:withdrawal_complete_tables_layout layout s bo arr idx w ->Yn s hp ->Yn t next ->aligned 3 next ->w2n hp<=w2n next<=w2n Yy ->Y6N s t ->memaddrs t=memaddrs s ->be t=be s ->Yy8 s t hp(w_log w) -> (match layout with IndexedLayout _ _ _ _=>FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false)|_=>True end) ->withdrawal_complete_tables_layout layout t bo arr idx w.
Proof.
intros(St&Pass)H N A Span Gl D B W Name;split;[exact(Yd3A s t bo arr idx w hp next St H N A Span Gl D B W)|destruct layout as[suffix stop|pl rows n builder|pl rows n buf];[exact(Yg0F s t w bo arr idx suffix stop hp next St Pass H N(proj1 Span)D B W)|exact(YeDu s t pl rows n bo arr idx w builder hp next Pass St H N A Span Gl D B W)|split;[exact(YeDu s t pl rows n bo arr idx w(BuilderKeyBuffer buf)hp next(proj1 Pass)St H N A Span Gl D B W)|exact(Yg0R s t pl rows n bo arr idx w(BuilderKeyBuffer buf)hp next buf(proj1 Pass)St H N A Span Gl D B W Name(proj2 Pass))]]].
Qed.
Theorem output_withdrawal_credit_complete_layout input ctxt s0 k out s t bo arr idx w addr lower rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out credit_body s -> (withdrawal_complete_tables_layout layout)s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(credit_body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->(withdrawal_complete_tables_layout layout)t bo arr idx w.
Proof.
intros D start Out Site Input Order Lo HiKey Akey U P Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo;pose proof(path_mapped _ _ _ _ Mo Site)as Ms.
destruct(Yfw _ _ _ _ _ _ _ _ _ _ Site Run)as(vs&pc&ls&rt&ret&z&fin&A&L&Enter&Look&Next&Rest&End&Cfin).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in A;cbn[extra.OPT_MMAP eval]in A;unfold Ya in Akey;rewrite Akey in A;injection A as<-.
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
change(evaluate(Yd3J,b)=(Some(panSem.Return rv),fin))in Rest.
change(reached Yaq out Yd3J b)in Next.
assert(Zs:(withdrawal_complete_tables_layout layout)z bo arr idx w).
{ apply((output_withdrawal_account_complete_layout layout)input ctxt s0 k out _ z bo arr idx w addr lower ret D Out Enter((complete_tables_at_frame_layout layout)s _ _ _ _ _ eq_refl Input)Order Lo HiKey eq_refl U P Look).
pose proof(evaluate_clock _ _ _ _ Rest)as Cl;change(clock fin<=clock z)in Cl;lia. }
pose proof((complete_tables_at_frame_layout layout)z b _ _ _ _ eq_refl Zs)as State.
pose proof(proj1 State)as(hp&Ye6r&read_arrays&write_arrays&H&Al&Hi&_).
destruct(YaG Y03 YZJ b fin rv eq_refl Rest)as(u&Copy&Add).
pose proof(path_mapped _ _ _ _ Mo Next)as Mb.
destruct(YdUJ b u hp Mb H Hi Copy)as(Ac&Range&Fr).
assert(AtU:reached Yaq out YZJ u)by(eapply reached_child;[exact Next|apply seq_right_run;exact Copy]).
destruct(Yfw _ _ _ _ _ _ _ _ _ _ AtU Add)as(args&add&l&sh&nb&sum&post&Args&Lk&SumAt&Plus&St&Rem&Finish&Cpost).
pose proof(YUQ _ _ _ _ _ u fin rv args add l sh nb sum Add Args Lk Plus)as Shape.
pose proof(path_mapped _ _ _ _ Mo AtU)as Mu;rewrite(proj1 Mu)in Lk.
lazymatch type of Plus with evaluate(_,?en)=_=>pose proof(Yb3 8(strlit "u256_add")ltac:(vm_compute;reflexivity)args add l sh Lk en sum _(proj1 Mu)Plus)as Data end.
lazymatch type of Rem with evaluate(_,?en)=_=>set(st:=en)in*end.
assert(Word:Ya st(strlit "a")hp)by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ac).
assert(Nb:FLOOKUP(locals st)(strlit "nb")=Some nb)by(unfold st;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YaG(Store(Op asm.Add[Var Local(strlit "a");Const(n2w 8)])(Var Local(strlit "nb")))Ywk st post rv eq_refl Rem)as(mid&StoreRun&After).
assert(AtMid:reached Yaq out Ywk mid)by(eapply reached_child;[exact St|apply seq_right_run;exact StoreRun]).
destruct(Yd3L st mid hp nb Word Nb Shape ltac:(pose proof(w2n_lt(Yac hp(n2w 56)));lia)StoreRun)as(Gm&Keep).
assert(Fm:YdUH b mid hp(Yac hp(n2w 56))).
{ destruct Fr as(G&W);injection Data as Md Gd;split;[rewrite Gm;change(globals sum=globals b|+(strlit "heap_ptr",ValWord(Yac hp(n2w 56))));rewrite Gd;exact G|intros a Old;rewrite Keep by exact Old;change(memory sum a=memory b a);rewrite Md;exact(W a Old)]. }
destruct(evaluate_invariants _ _ _ _ Copy)as(Du&_&Bu&_);destruct(evaluate_invariants _ _ _ _ Plus)as(Ds&_&Bs&_);destruct(evaluate_invariants _ _ _ _ StoreRun)as(Dm&_&Bm&_).
assert(Sm:(withdrawal_complete_tables_layout layout)mid bo arr idx w).
{ destruct Fm as(G&Old);apply(complete_tables_across_journal_layout b mid bo arr idx w hp(Yac hp(n2w 56))State H).
- unfold Yn;rewrite G,FLOOKUP_UPDATE;reflexivity.
- unfold Yac;apply aligned_align.
- lia.
- intros key In;rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[Eq|Ne];[subst key;cbv[Yys List.map List.In]in In;intuition discriminate|reflexivity].
- rewrite Dm;change(memaddrs sum=memaddrs b);rewrite Ds;exact Du.
- rewrite Bm;change(be sum=be b);rewrite Bs;exact Bu.
- intros x Before _;exact(Old x Before).
- destruct layout;try exact Logic.I;rewrite G,FLOOKUP_UPDATE;reflexivity. }
assert(Kb:Ya b(strlit "addr")addr)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Akey).
destruct(Ydh b u(Some(strlit "a"))(strlit "acct_copy")_ Copy)as(pc0&ls0&rt0&val0&f0&_&_&_&Loc).
assert(Ku:Ya u(strlit "addr")addr)by(unfold Ya;rewrite Loc;cbn[YFM];rewrite FLOOKUP_UPDATE;exact Kb).
assert(Ks:Ya st(strlit "addr")addr)by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ku).
pose proof(proj1(Ybr _ _ _ _ StoreRun))as Lmid.
destruct(YaG(YBA(strlit "modify_state_commit")[Var Local(strlit "addr");Var Local(strlit "a")])_ mid post rv eq_refl After)as(n&Commit&R).
pose proof(path_mapped _ _ _ _ Mo AtMid)as Mm.
destruct(Yd3X mid n(strlit "modify_state_commit")(Var Local(strlit "addr"))(Var Local(strlit "a"))commit_body addr hp(proj1 Mm)ltac:(vm_compute;reflexivity)ltac:(cbn[eval];rewrite Lmid;exact Ks)ltac:(cbn[eval];rewrite Lmid;exact Word)Commit)as(en&f&v&Ev&K&Val&Entry&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Mm).
exact((complete_tables_at_frame_layout layout)f t _ _ _ _(eq_trans End(eq_trans Finish(eq_trans(Ykz _ _ _ _ R)Exit)))((withdrawal_commit_complete_layout layout)en f bo arr idx w addr hp v Me((complete_tables_at_frame_layout layout)mid en _ _ _ _ Entry Sm)Lo HiKey K Val Ev)).
Qed.
End Complete.
End QbPM.
Module QbPN.
Import Base.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import Ast.
Import Parameters.
Import QT QhC Qaa QRR.
Open Scope N_scope.
Definition withdrawal_row_address rows j:=(Yg1 rows(n2w j)44+n2w 16)%w.
Lemma withdrawal_row_in_input(rows bs:word 64)j count:sourceBase<=w2n rows ->w2n rows+44*count<=w2n bs ->j<count ->sourceBase<=w2n(withdrawal_row_address rows j) /\w2n(withdrawal_row_address rows j)+27<=w2n bs.
Proof.
intros Start Span Active;pose proof(w2n_lt bs)as Max.
assert(J:w2n(n2w j:word 64)=j)by(rewrite w2n_n2w,N.mod_small;lia).
assert(Product:w2n(n2w j*n2w 44:word 64)%w=j*44)by(unfold word_mul;rewrite w2n_n2w,J;change(w2n(n2w 44:word 64))with 44;rewrite N.mod_small;lia).
unfold withdrawal_row_address,Yg1;rewrite Yq by(unfold word_add;rewrite w2n_n2w,Product,N.mod_small;lia).
unfold word_add;rewrite w2n_n2w,Product,N.mod_small;lia.
Qed.
Definition withdraw_credit_call:=YBA(strlit "create_ether")[Op asm.Add[Var Local(strlit "w");Const(n2w 16)];Var Local(strlit "wei")].
Definition withdrawal_iteration:=match Yh guestFn_process_withdrawals with Seq _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq(While _ p)_))))=>p|_=>Skip end.
Definition withdrawal_guard:=Cmp asm.Less(Var Local(strlit "i"))(Var Local(strlit "nwd")):exp 64.
End QbPN.
Module QXR.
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
Import QT QU QQ Qac Qaf QJ Qab QN Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import SourceSemantics Parameters.
Import QW1 QbP8 QhX QED Qai QG Qaf Qb9 Qah QaA QiN QRR QEC.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import QbPM QbPN Qasy QhC Qk6 QaZ Qdo QaM QaIw Qd0 QY.
Local Lemma credit_call_clock {F} f args(s t:state 64 F):evaluate(Call(Some(None,None))f args,s)=(None,t) ->clock s<>0.
Proof.
intros E Z;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP(eval s)args)as[vs|]in E;[|discriminate].
destruct(lookup_code(code s)f vs)as[[p[ls sh]]|]in E;[|discriminate].
rewrite Z in E;discriminate.
Qed.
Section CompleteRows.
Variable layout:withdrawal_layout_kind.
Theorem actual_complete_row_credit_layout input ctxt s0 k out s t bo arr idx w rows j count lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out withdraw_credit_call s -> (withdrawal_complete_tables_layout layout)s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*count<=w2n(w_bs w) ->j<count ->Ya s(strlit "w")(Yg1 rows(n2w j)44) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(withdraw_credit_call,s)=(None,t) ->lower<=clock t ->(withdrawal_complete_tables_layout layout)t bo arr idx w.
Proof.
intros D start Out Site State Order Lo Size Active Row U P Run Time.
assert(Code:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(C:code s=Yi)by(exact(YN _ _ Code _ _(reached_trans _ _ _ _ _ _ Out Site))).
destruct(YbP _ _ _ _ _ Run Logic.I)as(vs&pc&ls&rt&v&z&Args&L&Body&_& ->).
set(addr:=withdrawal_row_address rows j).
assert(K:eval s(Op asm.Add[Var Local(strlit "w");Const(n2w 16)])=Some(ValWord addr))by(exact(Ybj s _ _ _ Row)).
change(extra.OPT_MMAP(eval s)[Op asm.Add[Var Local(strlit "w");Const(n2w 16)];Var Local(strlit "wei")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite K in Args;destruct(eval s(Var Local(strlit "wei")))as[amount|]eqn:Amount;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "create_ether")=Some([(strlit "addr",One);(strlit "amount",Comb[One;One;One;One])],(credit_body,One)))by(vm_compute;reflexivity).
pose proof L as Lookup;unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Path:reached Yaq out credit_body en).
{ eapply reached_child;[exact Site|unfold withdraw_credit_call,YBA;apply called_run with(rt:=One);exists[ValWord addr;amount];split;[cbn[extra.OPT_MMAP];rewrite K,Amount;reflexivity|split;[exact Lookup|exact(credit_call_clock _ _ _ _ Run)]]]. }
destruct(withdrawal_row_in_input rows(w_bs w)j count Lo Size Active)as(Begin&End).
change((withdrawal_complete_tables_layout layout)z bo arr idx w);exact((output_withdrawal_credit_complete_layout layout)input ctxt s0 k out en z bo arr idx w addr lower v D Out Path((complete_tables_at_frame_layout layout)s en _ _ _ _ eq_refl State)Order Begin End eq_refl U P Body Time).
Qed.
Lemma withdraw_reset_complete_layout {F}(s t:state 64 F)bo arr idx w: (withdrawal_complete_tables_layout layout)s bo arr idx w ->evaluate(Assign Global(strlit "journal_n")(Const(n2w 0)),s)=(None,t) ->(withdrawal_complete_tables_layout layout)t bo arr idx w.
Proof.
intros S Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(is_valid_value _ _ _ _)in Run;[injection Run as<-|discriminate Run].
pose proof(proj1 S)as(hp&a&d&e&H&Al&Hi&_).
apply((complete_tables_across_journal_layout layout)s _ bo arr idx w hp hp S H);try solve[exact Al|lia|reflexivity|intros;reflexivity].
- unfold Yn;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;exact H.
- intros k In;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|Ne];[subst k;cbv[Yys List.map List.In]in In;intuition discriminate|reflexivity].
- intros x Old Away;reflexivity.
- destruct layout;try exact Logic.I;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem withdrawal_iteration_complete_layout input ctxt s0 k out s t bo arr idx w rows j n lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out withdrawal_iteration s -> (withdrawal_complete_tables_layout layout)s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*n<=w2n(w_bs w) ->j<n ->Ya s(strlit "wd")rows ->Ya s(strlit "i")(n2w j) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(withdrawal_iteration,s)=(None,t) ->lower<=clock t ->(withdrawal_complete_tables_layout layout)t bo arr idx w.
Proof.
intros D start Out Site W Order Lo Span Live Rows Iw U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YwI _ _ _ _ _ _ _ _ Site Run)as(raw&u&V&A1&B1& ->).
change(eval s(indexed_address(strlit "wd")(strlit "i")44)=Some raw)in V;rewrite(Yvy s _ _ _ _ 44 Rows Iw)in V;injection V as<-.
destruct(YwI _ _ _ _ _ _ _ _ A1 B1)as(amt&z&_&A2&B2& ->).
lazymatch type of B2 with evaluate(_,?YRx)=_=>set(b:=YRx)in*end.
assert(Mb:mapped b)by(exact(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out A2))).
destruct(Ye6t _ _ _ _ _ _(strlit "u256_mul")_ _(proj1 Mb)ltac:(vm_compute;reflexivity)A2 B2)as(v&en&last&A3&L&B3&Mem&G&Dom&Byte&Exit&Clock).
destruct(Ya5 _ _ _ _ B3)as(mid&Credit&Rest).
assert(R:Ya en(strlit "w")(Yg1 rows(n2w j)44)).
{ unfold Ya;rewrite L;unfold b;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(We:(withdrawal_complete_tables_layout layout)en bo arr idx w)by(exact((complete_tables_same_layout layout)bo arr idx w b en Mem G Dom Byte((complete_tables_at_frame_layout layout)s b _ _ _ _ eq_refl W))).
assert(Cut:lower<=clock mid)by(pose proof(evaluate_clock _ _ _ _ Rest);change(lower<=clock z)in Time;lia).
assert(At:reached Yaq out withdraw_credit_call en)by(eapply reached_child;[exact A3|apply seq_left_run]).
pose proof(actual_complete_row_credit_layout input ctxt s0 k out en mid bo arr idx w rows j n lower D Out At We Order Lo Span Live R U P Credit Cut)as Mid.
destruct(Ya5 _ _ _ _ Rest)as(after&Clear&Inc).
pose proof(withdraw_reset_complete_layout mid after bo arr idx w Mid Clear)as Cl.
assert(F:Yj last=Yj after).
{ rewrite evaluate_eqn in Inc;cbn[evaluate_body]in Inc;destruct(eval after _)as[val|]in Inc;[|discriminate Inc];destruct(is_valid_value _ _ _ _)in Inc;[injection Inc as<-;reflexivity|discriminate Inc]. }
apply((complete_tables_at_frame_layout layout)last _ _ _ _ _ Exit);exact((complete_tables_at_frame_layout layout)after last _ _ _ _ F Cl).
Qed.
Theorem withdrawal_loop_complete_layout input ctxt s0 k out bo arr idx w rows n lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*n<=w2n(w_bs w) ->n<=2^32 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->forall s t j,reached Yaq out(While withdrawal_guard withdrawal_iteration)s -> (withdrawal_complete_tables_layout layout)s bo arr idx w ->Ya s(strlit "wd")rows ->Ya s(strlit "i")(n2w j) ->Ya s(strlit "nwd")(n2w n) ->j<=n ->evaluate(While withdrawal_guard withdrawal_iteration,s)=(None,t) ->lower<=clock t ->(withdrawal_complete_tables_layout layout)t bo arr idx w.
Proof.
intros D start Out Order Lo Size Cap U P s;remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->t j Site W Rows Iw Nw Bound Run Time;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s withdrawal_guard)as[[[flag]| |]|]eqn:G;try discriminate Run.
destruct(negb _)eqn:On in Run;[|injection Run as<-;exact W].
assert(Nz:flag<>n2w 0)by(intro Eq;subst;discriminate On).
pose proof(Yc8l s "nwd" j n flag Bound Cap Iw Nw G Nz)as Live.
destruct(clock s=?0)eqn:Tick;[discriminate Run|apply N.eqb_neq in Tick].
pose proof(reached_child _ _ _ _ _ _ Site(while_body_run _ _ _ _ G Nz Tick))as Here.
destruct(evaluate(withdrawal_iteration,dec_clock s))as[[r|]mid]eqn:Body in Run.
- pose proof(YfU withdrawal_iteration eq_refl _ _ _ Body)as Ordinary;destruct r;try discriminate;contradiction.
- pose proof(evaluate_clock _ _ _ _ Run)as Past.
pose proof(withdrawal_iteration_complete_layout input ctxt s0 k out(dec_clock s)mid bo arr idx w rows j n lower D Out Here((complete_tables_at_frame_layout layout)s _ _ _ _ _ eq_refl W)Order Lo Size Live Rows Iw U P Body ltac:(lia))as Mid.
assert(L:clock mid<clock s)by(pose proof(evaluate_clock _ _ _ _ Body)as Cl;change(clock mid<=clock s-1)in Cl;lia).
pose proof(YhI(strlit "i")withdrawal_iteration 1 eq_refl(dec_clock s)(n2w j)Iw)as Inc.
pose proof(YhI(strlit "nwd")withdrawal_iteration 0 eq_refl(dec_clock s)(n2w n)Nw)as Count.
pose proof(YhI(strlit "wd")withdrawal_iteration 0 eq_refl(dec_clock s)rows Rows)as Array.
rewrite Body,word_add_n2w in Inc;rewrite Body,(proj1 WORD_ADD_0)in Count,Array.
exact(IH(clock mid)L mid eq_refl t(j+1)(reached_child _ _ _ _ _ _ Site(while_next_run _ _ _ _ _ _ G Nz Tick Body(or_introl eq_refl)))Mid Array Inc Count ltac:(lia)Run Time).
Qed.
End CompleteRows.
Definition Yg0l(suffix stop:word 64) := @withdrawal_loop_complete_layout(PassiveLayout suffix stop).
End QXR.
Module QYb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QaT Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM Qe7 Qan QaNv QNn QaNw Qnb QaNx QaNz QPX Qai QG Qt3 QaT QaQ QaZf QbV QaZg Qa9 Qat QED QdY QhX QiN Qaaw Qaax Qab1 QEC QRR Qab2.
Import SourceSemantics.
Import Qc1 QmK Qasp Qb9.
Local Opaque guestAst Yi.
Import Qasq QIp Qr7.
Import Qab QJ QaX.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import Qasu Qasv Qasw Qasx QaIw QaM.
Import alist.
Import Qasy Qasz QXC QatE.
Theorem Yg0m input ctxt s0 k out bo arr idx w rows n lower cell nib:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*n<=w2n(w_bs w) ->n<=2^32 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->w2n cell+8<=w2n(w_log w) ->w2n nib+64<=w2n cell ->forall s t j,reached Yaq out(While withdrawal_guard withdrawal_iteration)s ->withdrawal_tables s bo arr idx w ->Ya s(strlit "wd")rows ->Ya s(strlit "i")(n2w j) ->Ya s(strlit "nwd")(n2w n) ->j<=n ->evaluate(While withdrawal_guard withdrawal_iteration,s)=(None,t) ->lower<=clock t ->FLOOKUP(globals s)YaF=Some(ValWord nib) ->memory t cell=memory s cell.
Proof.
intros D start Out Order Lo Size Cap U P Front Before Journal Below.
exact(Ye7U input ctxt s0 k out bo arr idx w rows n lower cell nib D Out Order Lo Size Cap U P Front(or_introl(conj Before Journal))Below).
Qed.
End QYb.
Module QX5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QcM QaT Qa9 Qat QaQ Qan.
Open Scope N_scope.
Import QED Qc4 QG QQ QJ Qai Qbz.
Import QasE QasD Qa6 QeA Qag ProtectedGlobal Qaf.
Theorem Yg0n {F}(start s t:state 64 F)lower bo arr idx:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Qc4.fresh_tx_call s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock s ->evaluate(Qc4.fresh_tx_call,s)=(None,t) ->YE9 s bo arr idx ->exists w suffix stop,withdrawal_tables t bo arr idx w/\Ye4n t w bo arr suffix stop.
Proof.
intros M B At U P Cut Run S;destruct(YcyW start s t lower bo arr idx M B At U P Cut Run S)as(w&State).
destruct(Ye4k start s t lower bo arr idx M B At U P Cut Run S)as(stop&buf&log&bs&bt&ts&Sk0&J0&Bs&Bt&Ts&Hp&rd&wr&storage&a&d&e&Rd&Wr&St&Lr&Lw&Ls&End&suffix&Low&High&Rows&Group).
exists w,suffix,stop;split;[exact State|].
destruct State as(old&aa&dd&ee&H&Al&Fit&Sk&J&Cap&Bs' &Ts' &_&_&_&_&_&Floor&Gap&Gap2&_&_&_&_&_&Bt' &Rd' &Wr' &St' &_).
pose proof(YN _ _(proj1 M)_ _ At)as C.
assert(Skeep:FLOOKUP(globals t)sk_key=FLOOKUP(globals s)sk_key).
{ pose proof initialized_tail_checked as(_&_&_&_&_&Closed&_).
exact(Yao _ _ Closed(_,s)C(eq_refl:keeps_key sk_key YdE Qc4.fresh_tx_call=true)_ _ Run). }
destruct journal_globals_fixed as[(_&Fixed)_].
pose proof(Yao _ _ Fixed(_,s)C(eq_refl:keeps_key(strlit "journal")YdE Qc4.fresh_tx_call=true)_ _ Run)as Jkeep.
change(FLOOKUP(globals t)(strlit "journal")=FLOOKUP(globals s)(strlit "journal"))in Jkeep.
rewrite Skeep,Sk0 in Sk;injection Sk as EQ;subst buf;rewrite Jkeep,J0 in J;injection J as EQ;subst log.
rewrite Bs' in Bs;injection Bs as EQ;subst bs;rewrite Ts' in Ts;injection Ts as EQ;subst ts.
destruct Bt as(_&BT);rewrite(proj2 Bt')in BT;injection BT as EQ;subst bt.
destruct Rd as(_&RD);rewrite(proj2 Rd')in RD;injection RD as EQ;subst rd.
destruct Wr as(_&WR);rewrite(proj2 Wr')in WR;injection WR as EQ;subst wr.
destruct St as(_&ST);rewrite(proj2 St')in ST;injection ST as EQ;subst storage.
change(w2n YG)with 2701132496 in Floor.
split;[lia|split;[lia|split;[lia|split;[exact Rows|exists stop,a,d,e;split;[exact Hp|split;[lia|exact Group]]]]]].
Qed.
End QX5.
Module QbPO.
Import QGw Qas Qcx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QeO QaT Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA.
Import lemmas.
Import QaB.
Import panLang.
Import Parameters.
Import alignment.
Import QaX Qc7.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM Qe7 Qan QaNv QNn QaNw Qnb QaNx QaNz QPX Qai QG Qt3 QaE QaT QaQ QaZf QbV QaZg Qa9 Qat QED QdY QhX QiN Qaaw Qaax Qac Qab1 QEC QaY QRR Qab2 Qic QHD Qkt Qc7 QaU QY.
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Local Abbreviation keyexp:=(Var Local(strlit "addr"):exp 64).
Local Abbreviation one:=(Const(n2w 1):exp 64).
Import SourceSemantics.
Import QmK QyJ Qb9 Qah.
Local Opaque guestAst Yi.
Import QW1 QbPI QbP8 Qrq.
Import QXL Qxc Qw5 QeH QeB QdO Qas Qaz.
Section CatalogReads.
Context(bo arr idx:word64)(w:withdrawal_addresses)(pl rows n buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n(w_bs w).
Hypothesis BufFit:w2n buf+64<=w2n(w_ts w).
Hypothesis CodeFit:w2n(YE(w_bs w))+52<=w2n(w_ts w).
Hypothesis JournalFloor:w2n(w_log w)+YP<=floor.
Local Definition catalog_complete {F}(s:state 64 F):=Yg0a s bo arr idx w pl rows n buf cell directory floor.
Local Abbreviation AtFrame:= (Y7a bo arr idx w pl rows n buf cell directory floor).
Local Abbreviation Write:= (Yg0c bo arr idx w pl rows n buf cell directory floor CellFit BufFit CodeFit JournalFloor).
Lemma Yg0o {F}(s t:state 64 F)addr rv:mapped s ->catalog_complete s ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return rv),t) ->catalog_complete t.
Proof.
intros M W Lo Hi A Run;destruct(YaG(YGm BlockRead keyexp one)_ s t rv eq_refl Run)as(u&SetIt&End).
apply(AtFrame u t(Ykz _ _ _ _ End));exact(Write s u BlockRead keyexp one addr(n2w 1)M W Lo Hi A eq_refl SetIt).
Qed.
Theorem Yg0p {F}(s t:state 64 F)addr rv:mapped s ->catalog_complete s ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr -> (forall en last v,reached opt s after_block_read en ->catalog_complete en ->evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->catalog_complete last) ->evaluate(opt,s)=(Some(panSem.Return rv),t) ->catalog_complete t.
Proof.
intros M W Lo Hi A Witness Run.
destruct(YaG(Yep 8 "addr")_ s t rv eq_refl Run)as(u&Mark&Tail).
pose proof(Write s u TransactionRead keyexp one addr(n2w 1)M W Lo Hi A eq_refl Mark)as U.
assert(Au:Ya u(strlit "addr")addr)by(unfold Ya;rewrite(Yil _ _ _ _ Mark);exact A).
assert(Here:reached opt s(Yoe opt)u)by(eapply reached_child;[constructor 1|apply seq_right_run;exact Mark]).
pose proof(YI _ _ _ _ Mark M)as Mu.
destruct(Yd3a _ _ _ _ addr rv Here(proj1 Mu)Au Tail)as[Frame|(m&z&fin&v&Frame&Key&Again&Block&Rest&Final)].
- exact(AtFrame u t Frame U).
- assert(Mm:mapped m)by(change(mapped(Yj m));rewrite Frame;exact Mu).
pose proof(Write m z TransactionRead keyexp one addr(n2w 1)Mm(AtFrame u m Frame U)Lo Hi Key eq_refl Again)as Zt.
assert(Az:Ya z(strlit "addr")addr)by(unfold Ya;rewrite(Yil _ _ _ _ Again);exact Key).
pose proof(YI _ _ _ _ Again Mm)as Mz.
destruct(YqK _ _ _ _ addr v Block(proj1 Mz)Az Rest)as[Same|(en&f&before&last&r&Site&Entry&Ae&Record&Exit&Ab&Visit&End&Last)].
+exact(AtFrame z t(eq_trans Final Same)Zt).
+assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Mz).
pose proof(Yg0o en f addr r Me(AtFrame z en Entry Zt)Lo Hi Ae Record)as Ft.
pose proof(YaP _ _ _ _ Visit)as Time;rewrite Run,End in Time.
exact(AtFrame last t(eq_trans Final Last)(Witness before last v Visit(AtFrame f before Exit Ft)End Time)).
Qed.
Theorem Yg0q input ctxt s0 k out s t addr lower rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out opt s ->catalog_complete s ->w2n(w_bs w)<=w2n bo ->w2n(w_bs w)<=floor ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(opt,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->catalog_complete t.
Proof.
intros D start Out Site St Order CatalogFloor Lo Hi A U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
apply(Yg0p s t addr rv(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out Site))St Lo Hi A);[|exact Run].
intros en last v Here(Tables&Catalog)End Ct;pose proof(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Site Here))as Visit.
destruct(YGE input ctxt s0 k out _ en D Out(reached_trans _ _ _ _ _ _ Site Here))as(bs&nib&B&Nib&Above).
pose proof(proj1 Tables)as(hp&a&d&e&H&Al&Top&Sk&J&Cap&Bs&_);rewrite Bs in B;injection B as<-.
assert(Front:w2n YG<=w2n(w_bs w)).
{ destruct(proj1 Tables)as(h&aa&dd&ee&H0&A0&Max&K0&J0&Cap0&B0&T0&Low&KeyEnd&LogEnd&OutEnd&TxEnd&StartFloor&_);exact StartFloor. }
assert(Group:Ya6 en(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf))by(exact(proj1(proj2 Tables))).
assert(Ct':lower<=clock last)by(lia).
split.
- split.
+exact(Yd3b input ctxt s0 k en last bo arr idx w nib lower v D Visit(proj1 Tables)Order Nib Above U P End Ct').
+split.
*exact(Yd6P input ctxt s0 k en last lower(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)nib v D Visit Nib Above U P Group Front End Ct').
*exact(YeDL input ctxt s0 k en last lower(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)nib v buf D Visit Nib Above U P Group(proj2(proj2 Tables))Front End Ct').
- destruct Catalog as(h0&parts&records&zones&Dir&Snap&Index&Floor&Bound&Regions).
assert(Geo:forall b len,YeW en h0 directory parts records zones b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b).
{ intros b len Piece.
pose proof(Ywb en h0 directory parts records zones floor(proj2(proj2(proj2(proj2(proj2 Dir)))))Floor b len Piece);lia. }
destruct(YeDK input ctxt s0 k en last lower h0 directory parts records zones(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)nib v D Visit Nib Above U P Group Front Dir Snap Geo End Ct')as(top&Grow&Final&Snapshot&_).
exists top,parts,records,zones;split;[exact Final|split;[exact Snapshot|split;[|exact(conj Floor(conj(ltac:(lia):floor<=w2n top)Regions))]]].
exact(YeDN input ctxt s0 k en last lower(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)nib v buf parts records zones D Visit Nib Above U P Group Index Front End Ct').
Qed.
End CatalogReads.
End QbPO.
Module QbPP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QaT Qae Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QiP QhA.
Import lemmas.
Import Qbj QaB.
Import panLang.
Import Qag.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM Qe7 Qan QaNv QNn QaNw Qnb QaNx QaNz QPX Qai QG Qaw Qt3 QaE QaT QaQ QaZf QbV QaZg Qa9 Qat QED QdY Qag QhX QiN Qaaw Qaax Qac Qab1 QEC Qbj QRR Qab2 QbC Qic QY QhB Qaq Qci Qex.
Import SourceSemantics.
Import Qu2 QDE QIp QavV Qb5.
Example empty_keeps_index:forallb(Qag.entry_ok(Yag false)empty_account_family)(functions guestAst)=true/\keeps_key(Yag false)empty_account_family Yg7=true.
Proof. vm_compute;split;reflexivity. Qed.
Import Qcx.
Import QbPE Qe2 Qas QbPO QXL QbPH Qaz Qb9 Qah Qfv.
Example empty_keeps_catalog:forallb(Qag.entry_ok(strlit "bal_accounts")empty_account_family)(functions guestAst)=true/\ keeps_key(strlit "bal_accounts")empty_account_family Yg7=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Yg0r {F}(start s t:state 64 F)bo arr idx w pl rows n buf cell directory floor:let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yg7 s ->withdrawal_tables s bo arr idx w ->Ya6 s(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder ->withdrawal_scan_catalog s(w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf cell directory floor ->w2n(w_log w)+YP<=floor ->evaluate(Yg7,s)=(None,t) ->withdrawal_scan_catalog t(w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf cell directory floor.
Proof.
intros builder M Base Site St Group Catalog FloorBound Run;pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof St as(hp&a&d&e&Hp&Al&Hi&Sk&J&Cap&Bs&Ts&Low&Key&Past&Gap&Fit&Floor&Bgap&Btend&Lr&Lw&Ls&End&_).
assert(Range:YgZ s).
{ exists hp;split;[exact Hp|unfold Yt2;change(w2n hp<=scratchStart)in Hi;assert(sourceBase<=w2n YG)by(vm_compute;discriminate);split;[lia|exact(conj Hi Al)]]. }
destruct(YxZ QG.entry_call start 0(proj1 M)Base(Yxd start M Base)(Yg7,s)Site eq_refl _ _ Run Logic.I(N.le_0_l _)Range)as(next&Pt&_&Top&Align).
destruct(Ydh s t(Some(strlit "a"))(strlit "acct_empty")[]Run)as(pc&ls&rt&rv&z& (vs&Args&Look&Nz) &Body&Frame&L).
rewrite(proj1 Ms)in Look;destruct(YbWM(w2n hp)(strlit "acct_empty")eq_refl vs pc ls rt Look(dec_clock s)z _ Ms ltac:(exists hp;split;[exact Hp|lia])Body)as(other&Pn&Size&Bound).
assert(Pt':Yn t other)by(change(Yn(Yj t)other);rewrite Frame;exact Pn).
unfold Yn in Pt';rewrite Pt in Pt';injection Pt' as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(Yg0V s t pl rows n bo arr idx w hp next buf cell directory floor Ms Group St Catalog Hp Pt(conj Size Bound)Dom Byte _ _ _ FloorBound).
- intros x Old _;apply(YcbN s t hp Ms Hp Hi Run);lia.
- exact(Yao _ _(proj1 empty_keeps_index) (Yg7,s)(proj1 Ms)(proj2 empty_keeps_index)_ _ Run).
- exact(Yao _ _(proj1 empty_keeps_catalog) (Yg7,s)(proj1 Ms)(proj2 empty_keeps_catalog)_ _ Run).
Qed.
Theorem Yg0s input ctxt s0 k out s t bo arr idx w addr lower rv pl rows n buf cell directory floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out(Yh guestFn_get_account)s ->Yg0a s bo arr idx w pl rows n buf cell directory floor ->w2n(w_bs w)<=w2n bo ->w2n(w_bs w)<=floor ->w2n cell+8<=w2n(w_bs w) ->w2n buf+64<=w2n(w_ts w) ->w2n(YE(w_bs w))+52<=w2n(w_ts w) ->w2n(w_log w)+YP<=floor ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Yg0a t bo arr idx w pl rows n buf cell directory floor.
Proof.
intros D start Out Site W Order Floor CellFit BufFit CodeFit JournalFloor Lo Hi A U P Run Time.
pose proof(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)as C.
pose proof(YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)as Dom.
assert(M:mapped start).
{ unfold mapped;split;[exact C|exact Dom]. }
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out Site))as Ms.
rewrite YxI in Run,Site.
destruct(Yfw _ _ _ _ _ _ _ _ _ _ Site Run)as(vs&pc&ls&rt&v&z&fin&Args&L&Here&Get&Next&Rest&Exit&Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in A;rewrite A in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Z:Yg0a z bo arr idx w pl rows n buf cell directory floor).
{ apply(Yg0q bo arr idx w pl rows n buf cell directory floor CellFit BufFit CodeFit JournalFloor input ctxt s0 k out en z addr lower v D Out Here(Y7a bo arr idx w pl rows n buf cell directory floor s en eq_refl W)Order Floor Lo Hi eq_refl U P Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock fin<=clock z)in Le;lia. }
pose proof(Y7a bo arr idx w pl rows n buf cell directory floor z b eq_refl Z)as B.
destruct(YaG(If YrW Yg7 Skip)_ b fin rv eq_refl Rest)as(mid&Test&End).
apply(Y7a bo arr idx w pl rows n buf cell directory floor mid t(eq_trans Exit(Ykz _ _ _ _ End))).
destruct(YrC _ _ _ _ Test)as[(flag&G&Nonzero&Call)| ->];[|exact B].
assert(E:reached Yaq out Yg7 b).
{ eapply reached_child;[eapply reached_child;[exact Next|apply seq_left_run]|].
pose proof(branch_run _ Yg7 Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
pose proof(reached_trans _ _ _ _ _ _ Out E)as FromStart.
split.
- split;[exact(Ye6X start b mid bo arr idx w M(Yaa _ _ _ D)FromStart(proj1(proj1 B))Call)|].
split.
+exact(YeDv start b mid bo arr idx w pl rows n(BuilderKeyBuffer buf)M(Yaa _ _ _ D)FromStart(proj1(proj1 B))(proj1(proj2(proj1 B)))Call).
+exact(Yg0i start b mid bo arr idx w pl rows n(BuilderKeyBuffer buf)buf M(Yaa _ _ _ D)FromStart(proj1(proj1 B))(proj1(proj2(proj1 B)))(proj2(proj2(proj1 B)))Call).
- exact(Yg0r start b mid bo arr idx w pl rows n buf cell directory floor M(Yaa _ _ _ D)FromStart(proj1(proj1 B))(proj1(proj2(proj1 B)))(proj2 B)JournalFloor Call).
Qed.
End QbPP.
Module QbPQ.
Import Qas Qb5.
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
Import Qagq Qbf QaB QT Qaaz QU QQ Qac QJ Qab Qfv Qbj QN Qae Qad.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import SourceSemantics Parameters.
Import Qagr QbP8 QhX QED Qai QG Qb9 Qah QiN QRR QEC QaO Qic.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import QXL QbPP QbPE Qaz QaE QbPM.
Theorem Yg0t input ctxt s0 k out s t bo arr idx w addr lower rv pl rows n buf cell directory floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out credit_body s ->Yg0a s bo arr idx w pl rows n buf cell directory floor ->w2n(w_bs w)<=w2n bo ->w2n(w_bs w)<=floor ->w2n cell+8<=w2n(w_bs w) ->w2n buf+64<=w2n(w_ts w) ->w2n(YE(w_bs w))+52<=w2n(w_ts w) ->w2n(w_log w)+YP<=floor ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(credit_body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Yg0a t bo arr idx w pl rows n buf cell directory floor.
Proof.
intros D start Out Site Input Order Floor CellFit BufFit CodeFit JournalFloor Lo HiKey Akey U P Run Cut.
set(Complete:=fun x:state 64 HostMemory.HostMemory=>Yg0a x bo arr idx w pl rows n buf cell directory floor)in*.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo;pose proof(path_mapped _ _ _ _ Mo Site)as Ms.
destruct(Yfw _ _ _ _ _ _ _ _ _ _ Site Run)as(vs&pc&ls&rt&ret&z&fin&A&L&Enter&Look&Next&Rest&End&Cfin).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in A;cbn[extra.OPT_MMAP eval]in A;unfold Ya in Akey;rewrite Akey in A;injection A as<-.
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
change(evaluate(Yd3J,b)=(Some(panSem.Return rv),fin))in Rest.
change(reached Yaq out Yd3J b)in Next.
lazymatch type of Look with evaluate(_,?st0)=_=>set(account_entry:=st0)in*end.
assert(Zs:Complete z).
{ apply(Yg0s input ctxt s0 k out account_entry z bo arr idx w addr lower ret pl rows n buf cell directory floor D Out Enter(Y7a bo arr idx w pl rows n buf cell directory floor s account_entry eq_refl Input)Order Floor CellFit BufFit CodeFit JournalFloor Lo HiKey eq_refl U P Look).
pose proof(evaluate_clock _ _ _ _ Rest)as Cl;change(clock fin<=clock z)in Cl;lia. }
pose proof(Y7a bo arr idx w pl rows n buf cell directory floor z b eq_refl Zs)as State.
pose proof(proj1(proj1 State))as(hp&Ye6r&read_arrays&write_arrays&H&Al&Hi&_).
destruct(YaG Y03 YZJ b fin rv eq_refl Rest)as(u&Copy&Add).
pose proof(path_mapped _ _ _ _ Mo Next)as Mb.
destruct(YdUJ b u hp Mb H Hi Copy)as(Ac&Range&Fr).
assert(AtU:reached Yaq out YZJ u)by(eapply reached_child;[exact Next|apply seq_right_run;exact Copy]).
destruct(Yfw _ _ _ _ _ _ _ _ _ _ AtU Add)as(args&add&l&sh&nb&sum&post&Args&Lk&SumAt&Plus&St&Rem&Finish&Cpost).
pose proof(YUQ _ _ _ _ _ u fin rv args add l sh nb sum Add Args Lk Plus)as Shape.
pose proof(path_mapped _ _ _ _ Mo AtU)as Mu;rewrite(proj1 Mu)in Lk.
lazymatch type of Plus with evaluate(_,?en)=_=>pose proof(Yb3 8(strlit "u256_add")ltac:(vm_compute;reflexivity)args add l sh Lk en sum _(proj1 Mu)Plus)as Data end.
lazymatch type of Rem with evaluate(_,?en)=_=>set(st:=en)in*end.
assert(Word:Ya st(strlit "a")hp)by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ac).
assert(Nb:FLOOKUP(locals st)(strlit "nb")=Some nb)by(unfold st;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YaG(Store(Op asm.Add[Var Local(strlit "a");Const(n2w 8)])(Var Local(strlit "nb")))Ywk st post rv eq_refl Rem)as(mid&StoreRun&After).
assert(AtMid:reached Yaq out Ywk mid)by(eapply reached_child;[exact St|apply seq_right_run;exact StoreRun]).
destruct(Yd3L st mid hp nb Word Nb Shape ltac:(pose proof(w2n_lt(Yac hp(n2w 56)));lia)StoreRun)as(Gm&Keep).
assert(Fm:YdUH b mid hp(Yac hp(n2w 56))).
{ destruct Fr as(G&W);injection Data as Md Gd;split;[rewrite Gm;change(globals sum=globals b|+(strlit "heap_ptr",ValWord(Yac hp(n2w 56))));rewrite Gd;exact G|intros a Old;rewrite Keep by exact Old;change(memory sum a=memory b a);rewrite Md;exact(W a Old)]. }
destruct(evaluate_invariants _ _ _ _ Copy)as(Du&_&Bu&_);destruct(evaluate_invariants _ _ _ _ Plus)as(Ds&_&Bs&_);destruct(evaluate_invariants _ _ _ _ StoreRun)as(Dm&_&Bm&_).
assert(Sm:Complete mid).
{ destruct Fm as(G&Old).
assert(Ptr:Yn mid(Yac hp(n2w 56)))by(unfold Yn;rewrite G,FLOOKUP_UPDATE;reflexivity).
assert(Align:aligned 3(Yac hp(n2w 56)))by(unfold Yac;apply aligned_align).
assert(Span:w2n hp<=w2n(Yac hp(n2w 56))<=w2n Yy)by(lia).
assert(Gl:Y6N b mid).
{ intros key In;rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[Eq|Ne];[subst key;cbv[Yys List.map List.In]in In;intuition discriminate|reflexivity]. }
assert(Dom:memaddrs mid=memaddrs b)by(rewrite Dm;change(memaddrs sum=memaddrs b);rewrite Ds;exact Du).
assert(Byte:be mid=be b)by(rewrite Bm;change(be sum=be b);rewrite Bs;exact Bu).
assert(Framed:Yy8 b mid hp(w_log w))by(intros x Before _;exact(Old x Before)).
assert(Key:FLOOKUP(globals mid)(Yag false)=FLOOKUP(globals b)(Yag false))by(rewrite G,FLOOKUP_UPDATE;reflexivity).
assert(Accounts:FLOOKUP(globals mid)(strlit "bal_accounts")=FLOOKUP(globals b)(strlit "bal_accounts"))by(rewrite G,FLOOKUP_UPDATE;reflexivity).
split.
- exact(complete_tables_across_journal_layout(IndexedLayout pl rows n buf)b mid bo arr idx w hp(Yac hp(n2w 56)) (proj1 State)H Ptr Align Span Gl Dom Byte Framed Key).
- exact(Yg0V b mid pl rows n bo arr idx w hp(Yac hp(n2w 56))buf cell directory floor Mb(proj1(proj2(proj1 State))) (proj1(proj1 State))(proj2 State)H Ptr Span Dom Byte Framed Key Accounts JournalFloor). }
assert(Kb:Ya b(strlit "addr")addr)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Akey).
destruct(Ydh b u(Some(strlit "a"))(strlit "acct_copy")_ Copy)as(pc0&ls0&rt0&val0&f0&_&_&_&Loc).
assert(Ku:Ya u(strlit "addr")addr)by(unfold Ya;rewrite Loc;cbn[YFM];rewrite FLOOKUP_UPDATE;exact Kb).
assert(Ks:Ya st(strlit "addr")addr)by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ku).
pose proof(proj1(Ybr _ _ _ _ StoreRun))as Lmid.
destruct(YaG(YBA(strlit "modify_state_commit")[Var Local(strlit "addr");Var Local(strlit "a")])_ mid post rv eq_refl After)as(after_commit&Commit&R).
pose proof(path_mapped _ _ _ _ Mo AtMid)as Mm.
destruct(Yd3X mid after_commit(strlit "modify_state_commit")(Var Local(strlit "addr"))(Var Local(strlit "a"))commit_body addr hp(proj1 Mm)ltac:(vm_compute;reflexivity)ltac:(cbn[eval];rewrite Lmid;exact Ks)ltac:(cbn[eval];rewrite Lmid;exact Word)Commit)as(en&f&v&Ev&K&Val&Entry&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Mm).
exact(Y7a bo arr idx w pl rows n buf cell directory floor f t(eq_trans End(eq_trans Finish(eq_trans(Ykz _ _ _ _ R)Exit))) (Yg0h bo arr idx w pl rows n buf cell directory floor CellFit BufFit CodeFit JournalFloor en f addr hp v Me(Y7a bo arr idx w pl rows n buf cell directory floor mid en Entry Sm)Lo HiKey K Val Ev)).
Qed.
End QbPQ.
Module QX6.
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
Import QT QU QQ Qac Qaf QJ Qab QN Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import SourceSemantics Parameters.
Import QbP8 QED Qai QG Qaf Qb9 Qah QaA QiN QRR QEC.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import QbPM QbPN Qasy QhC Qk6 QaZ Qdo QaM QaIw Qd0 QY QaE.
Local Lemma credit_call_clock {F} f args(s t:state 64 F):evaluate(Call(Some(None,None))f args,s)=(None,t) ->clock s<>0.
Proof.
intros E Z;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP(eval s)args)as[vs|]in E;[|discriminate].
destruct(lookup_code(code s)f vs)as[[p[ls sh]]|]in E;[|discriminate].
rewrite Z in E;discriminate.
Qed.
Import QXL QbPQ QbPE QXR Qaz Qas.
Section CatalogCreditRows.
Context(bo arr idx:word64)(w:withdrawal_addresses)(pl input_rows Yg0u buf cell directory:word64)(floor:N).
Hypothesis BlockFloor:w2n(w_bs w)<=floor.
Hypothesis CellFit:w2n cell+8<=w2n(w_bs w).
Hypothesis BufFit:w2n buf+64<=w2n(w_ts w).
Hypothesis CodeFit:w2n(YE(w_bs w))+52<=w2n(w_ts w).
Hypothesis JournalFloor:w2n(w_log w)+YP<=floor.
Local Definition catalog_complete {F}(s:state 64 F):=Yg0a s bo arr idx w pl input_rows Yg0u buf cell directory floor.
Local Abbreviation AtFrame:= (Y7a bo arr idx w pl input_rows Yg0u buf cell directory floor).
Theorem Yg0v input ctxt s0 k out s t rows j count lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out withdraw_credit_call s ->catalog_complete s ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*count<=w2n(w_bs w) ->j<count ->Ya s(strlit "w")(Yg1 rows(n2w j)44) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(withdraw_credit_call,s)=(None,t) ->lower<=clock t ->catalog_complete t.
Proof.
intros D start Out Site State Order Lo Size Active Row U P Run Time.
assert(Code:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(C:code s=Yi)by(exact(YN _ _ Code _ _(reached_trans _ _ _ _ _ _ Out Site))).
destruct(YbP _ _ _ _ _ Run Logic.I)as(vs&pc&ls&rt&v&z&Args&L&Body&_& ->).
set(addr:=withdrawal_row_address rows j).
assert(K:eval s(Op asm.Add[Var Local(strlit "w");Const(n2w 16)])=Some(ValWord addr))by(exact(Ybj s _ _ _ Row)).
change(extra.OPT_MMAP(eval s)[Op asm.Add[Var Local(strlit "w");Const(n2w 16)];Var Local(strlit "wei")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite K in Args;destruct(eval s(Var Local(strlit "wei")))as[amount|]eqn:Amount;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "create_ether")=Some([(strlit "addr",One);(strlit "amount",Comb[One;One;One;One])],(credit_body,One)))by(vm_compute;reflexivity).
pose proof L as Lookup;unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Path:reached Yaq out credit_body en).
{ eapply reached_child;[exact Site|unfold withdraw_credit_call,YBA;apply called_run with(rt:=One);exists[ValWord addr;amount];split;[cbn[extra.OPT_MMAP];rewrite K,Amount;reflexivity|split;[exact Lookup|exact(credit_call_clock _ _ _ _ Run)]]]. }
destruct(withdrawal_row_in_input rows(w_bs w)j count Lo Size Active)as(Begin&End).
apply(AtFrame z(set_locals(locals s)z)eq_refl).
exact(Yg0t input ctxt s0 k out en z bo arr idx w addr lower v pl input_rows Yg0u buf cell directory floor D Out Path(AtFrame s en eq_refl State)Order BlockFloor CellFit BufFit CodeFit JournalFloor Begin End eq_refl U P Body Time).
Qed.
Lemma Yg0w {F}(s t:state 64 F):mapped s ->catalog_complete s ->evaluate(Assign Global(strlit "journal_n")(Const(n2w 0)),s)=(None,t) ->catalog_complete t.
Proof.
intros M(Tables&Catalog)Run;split.
- exact(withdraw_reset_complete_layout(IndexedLayout pl input_rows Yg0u buf)s t bo arr idx w Tables Run).
- rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(is_valid_value _ _ _ _)in Run;[injection Run as<-|discriminate Run].
pose proof(proj1 Tables)as(hp&a&d&e&H&Al&Hi&_).
refine(Yg0V s(set_global(strlit "journal_n")(ValWord(n2w 0))s)pl input_rows Yg0u bo arr idx w hp hp buf cell directory floor M(proj1(proj2 Tables))(proj1 Tables)Catalog H _ ltac:(lia)eq_refl eq_refl _ _ _ JournalFloor).
+unfold Yn;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;exact H.
+intros x Old Outside;reflexivity.
+cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity.
+cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem Yg0x input ctxt s0 k out s t rows j n lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out withdrawal_iteration s ->catalog_complete s ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*n<=w2n(w_bs w) ->j<n ->Ya s(strlit "wd")rows ->Ya s(strlit "i")(n2w j) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(withdrawal_iteration,s)=(None,t) ->lower<=clock t ->catalog_complete t.
Proof.
intros D start Out Site W Order Lo Span Live Rows Iw U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YwI _ _ _ _ _ _ _ _ Site Run)as(raw&u&V&A1&B1& ->).
change(eval s(indexed_address(strlit "wd")(strlit "i")44)=Some raw)in V;rewrite(Yvy s _ _ _ _ 44 Rows Iw)in V;injection V as<-.
destruct(YwI _ _ _ _ _ _ _ _ A1 B1)as(amt&z&_&A2&B2& ->).
lazymatch type of B2 with evaluate(_,?YRx)=_=>set(b:=YRx)in*end.
assert(Mb:mapped b)by(exact(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out A2))).
destruct(Ye6t _ _ _ _ _ _(strlit "u256_mul")_ _(proj1 Mb)ltac:(vm_compute;reflexivity)A2 B2)as(v&en&last&A3&L&B3&Mem&G&Dom&Byte&Exit&Clock).
destruct(Ya5 _ _ _ _ B3)as(mid&Credit&Rest).
assert(R:Ya en(strlit "w")(Yg1 rows(n2w j)44)).
{ unfold Ya;rewrite L;unfold b;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(We:catalog_complete en)by(exact(Yg0b bo arr idx w pl input_rows Yg0u buf cell directory floor CellFit BufFit CodeFit JournalFloor b en Mb Mem G Dom Byte(AtFrame s b eq_refl W))).
assert(Cut:lower<=clock mid)by(pose proof(evaluate_clock _ _ _ _ Rest);change(lower<=clock z)in Time;lia).
assert(At:reached Yaq out withdraw_credit_call en)by(eapply reached_child;[exact A3|apply seq_left_run]).
pose proof(Yg0v input ctxt s0 k out en mid rows j n lower D Out At We Order Lo Span Live R U P Credit Cut)as Mid.
destruct(Ya5 _ _ _ _ Rest)as(after&Clear&Inc).
pose proof(YI _ _ _ _ Credit(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out At)))as Mm.
pose proof(Yg0w mid after Mm Mid Clear)as Cl.
assert(F:Yj last=Yj after).
{ rewrite evaluate_eqn in Inc;cbn[evaluate_body]in Inc;destruct(eval after _)as[val|]in Inc;[|discriminate Inc];destruct(is_valid_value _ _ _ _)in Inc;[injection Inc as<-;reflexivity|discriminate Inc]. }
eapply AtFrame;[exact Exit|exact(AtFrame after last F Cl)].
Qed.
Theorem Yg0y input ctxt s0 k out rows n lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*n<=w2n(w_bs w) ->n<=2^32 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->forall s t j,reached Yaq out(While withdrawal_guard withdrawal_iteration)s ->catalog_complete s ->Ya s(strlit "wd")rows ->Ya s(strlit "i")(n2w j) ->Ya s(strlit "nwd")(n2w n) ->j<=n ->evaluate(While withdrawal_guard withdrawal_iteration,s)=(None,t) ->lower<=clock t ->catalog_complete t.
Proof.
intros D start Out Order Lo Size Cap U P s;remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->t j Site W Rows Iw Nw Bound Run Time;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s withdrawal_guard)as[[[flag]| |]|]eqn:G;try discriminate Run.
destruct(negb _)eqn:On in Run;[|injection Run as<-;exact W].
assert(Nz:flag<>n2w 0)by(intro Eq;subst;discriminate On).
pose proof(Yc8l s "nwd" j n flag Bound Cap Iw Nw G Nz)as Live.
destruct(clock s=?0)eqn:Tick;[discriminate Run|apply N.eqb_neq in Tick].
pose proof(reached_child _ _ _ _ _ _ Site(while_body_run _ _ _ _ G Nz Tick))as Here.
destruct(evaluate(withdrawal_iteration,dec_clock s))as[[r|]mid]eqn:Body in Run.
- pose proof(YfU withdrawal_iteration eq_refl _ _ _ Body)as Ordinary;destruct r;try discriminate;contradiction.
- pose proof(evaluate_clock _ _ _ _ Run)as Past.
pose proof(Yg0x input ctxt s0 k out(dec_clock s)mid rows j n lower D Out Here(AtFrame s(dec_clock s)eq_refl W)Order Lo Size Live Rows Iw U P Body ltac:(lia))as Mid.
assert(L:clock mid<clock s)by(pose proof(evaluate_clock _ _ _ _ Body)as Cl;change(clock mid<=clock s-1)in Cl;lia).
pose proof(YhI(strlit "i")withdrawal_iteration 1 eq_refl(dec_clock s)(n2w j)Iw)as Inc.
pose proof(YhI(strlit "nwd")withdrawal_iteration 0 eq_refl(dec_clock s)(n2w n)Nw)as Count.
pose proof(YhI(strlit "wd")withdrawal_iteration 0 eq_refl(dec_clock s)rows Rows)as Array.
rewrite Body,word_add_n2w in Inc;rewrite Body,(proj1 WORD_ADD_0)in Count,Array.
exact(IH(clock mid)L mid eq_refl t(j+1)(reached_child _ _ _ _ _ _ Site(while_next_run _ _ _ _ _ _ G Nz Tick Body(or_introl eq_refl)))Mid Array Inc Count ltac:(lia)Run Time).
Qed.
End CatalogCreditRows.
End QX6.
Module QYm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qag Qbz.
Import Parameters.
Import Qa6 Qbd.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import extra.
Import option.
Import Qas.
Import asm.
Import list.
Import alist.
Import ffi.
Import QKL Qp1 QED.
Import QXL QX6 Qbd Qa6.
Open Scope N_scope.
Local Opaque Yi guestAst.
Strategy opaque[Yo0 sys_allowed].
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
  Example withdrawal_key_checks:YfA Yeg YcQm YP4 Yh8=false/\ keeps_key sk_key YdE Yh8=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
    End QYm.
Module QYT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDG Qat Qa9 Qau Qc2 QbO Qa0 Qdq QbE QaT Qbm Qcx QZ QQ QG QJ Qaf QY Qab QT QpZ.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QGd QUI QV6 QKV QVv QJq Qe2 QeX QdO Qkv Qas QaB.
Theorem Yg0z {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor off:let builder:=BuilderKeyBuffer buf in mapped initial ->reached QG.entry_call initial(YNB off)s ->List.In off[24;8;40;16;48] ->Ya6 s bs pl rows n bo arr tx log builder ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->88<=w2n cell ->w2n cell+8<=w2n bs ->evaluate(YNB off,s)=(None,t) ->Ya6 t bs pl rows n bo arr tx log builder/\ withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor/\memory t cell=memory s cell.
Proof.
intros builder M At In G Cat Front Prior Run.
pose proof G as(hp&old&fresh&Ptr&A&Max&BFit&TFit&B&T&Block&Tx&ND&Rest).
destruct(YeGX off In)as(br&tr&Br&Tr&Bo&To&Width).
assert(Brow:List.In br(block_rows++[YaL]))by(apply in_or_app;auto).
destruct(Ybv s bs _ _ br Block Brow)as(pre&target&post&_& (DS&_)).
destruct(Ybv s tx _ _ tr Tx Tr)as(pre1&source&post1&_& (SS&_)).
rewrite Bo in DS;rewrite To in SS.
destruct(YcQW s t off bs tx(Yo source)(Yo target)(YN _ _(proj1 M)_ _ At)B T DS SS Run)as(en&end_&val&Edge&Dst&Src&Entry&Body&Exit).
assert(Ge:Ya6 en bs pl rows n bo arr tx log builder)by(change(Ya6(Yj en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(De:Yl en bs(record_offset br)=Word(Yo target))by(change(Yl(Yj en)bs(record_offset br)=Word(Yo target));rewrite Entry,Bo;exact(proj2 DS)).
assert(Se:Yl en tx(record_offset tr)=Word(Yo source))by(change(Yl(Yj en)tx(record_offset tr)=Word(Yo source));rewrite Entry,To;exact(proj2 SS)).
pose proof(withdrawal_scan_catalog_frame s en bs pl rows n bo arr tx log buf cell directory floor Entry Cat)as(h&parts&records&zones&Dir&Snap&Ix&Floor&Bound&Regions).
destruct(YeGV initial en end_ h bs pl rows n bo arr tx log builder buf br tr _ _ val directory parts records zones M(reached_child _ _ _ _ _ _ At Edge)Ge Dir Snap Ix Brow Tr Width De Se Dst Src Body)as(top&more&Grow&Growth&Final&New&Snap' &Ix' &Words).
assert(Prefix:YdP(YbE bs pl rows n log bo arr builder tx)tx(n2w 88)(w2n bs+80-88))by(left;unfold YbE;right;right;right;right;right;auto).
split;[change(Ya6(Yj t)bs pl rows n bo arr tx log builder);rewrite Exit;exact New|].
split.
- apply(withdrawal_scan_catalog_frame end_ t bs pl rows n bo arr tx log buf cell directory floor Exit).
exists top,more,records,zones;split;[exact Final|split;[exact Snap'|split;[exact Ix'|split;[exact Floor|split;[lia|]]]]].
assert(Protect:forall b n,YcP parts records zones b n ->YcP more records zones b n).
{ intros b len((p&size&Cover&L&R) &Separated);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Separated]. }
unfold YU5 in*;destruct Regions as(A1&A2&A3&A4&A5).
exact(conj(Protect _ _ A1)(conj(Protect _ _ A2)(conj(Protect _ _ A3)(conj(Protect _ _ A4)(Protect _ _ A5))))).
- change(memory(Yj t)cell=memory(Yj s)cell);rewrite Exit,<-Entry;apply(Words(n2w 88)(w2n bs+80-88));[exact Prefix|].
unfold YD;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
Local Abbreviation Yid:=(Yh guestFn_merge_tx_into_block).
Lemma Yg10 {F}(initial s t:state 64 F)bs pl rows n bo arr tx log builder(cell:word 64)off:mapped initial ->reached QG.entry_call initial(YNB off)s ->List.In off[24;8;40;16;48] ->Ya6 s bs pl rows n bo arr tx log builder ->88<=w2n cell ->w2n cell+8<=w2n bs ->evaluate(YNB off,s)=(None,t) ->Ypx s ->Ypx t.
Proof.
intros M At In G Front Prior Run(ts&storage&Ts&Slot&Zero).
pose proof G as(h&os&fs&_&_&_&_&_&_&Tx&_).
assert(Eq:ts=tx).
{ change(FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx))in Tx.
rewrite Ts in Tx;now injection Tx. }
subst ts.
destruct(YeGY initial s t bs pl rows n bo arr tx log builder cell storage off M At In G Front Prior Slot Zero Run)as(Next&Ptr&Count&_).
pose proof Next as(h' &os' &fs' &_&_&_&_&_&_&Tnext&_).
exists tx,storage;exact(conj Tnext(conj Ptr Count)).
Qed.
Theorem Yg11 {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor rv:let builder:=BuilderKeyBuffer buf in mapped initial ->reached QG.entry_call initial Yid s ->Ya6 s bs pl rows n bo arr tx log builder ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->88<=w2n cell ->w2n cell+8<=w2n bs ->evaluate(Yid,s)=(Some(panSem.Return rv),t) ->exists mid,reached Yid s YTb mid/\ evaluate(YTb,mid)=(Some(panSem.Return rv),t) /\ Ya6 mid bs pl rows n bo arr tx log builder/\ withdrawal_scan_catalog mid bs pl rows n bo arr tx log buf cell directory floor/\memory mid cell=memory s cell/\ (Ypx s ->Ypx mid).
Proof.
intros builder M Root G C Front Prior R.
assert(Start:reached Yid s Yid s)by(apply reached_root).
assert(Word:memory s cell=memory s cell)by reflexivity.
assert(Empty:Ypx s ->Ypx s)by auto.
do 5(let mid:=fresh "mid" in lazymatch type of R with evaluate(?pg,?st)=_=>let h:=eval hnf in pg in lazymatch h with Seq ?p0 ?q0=>destruct(YaG p0 q0 _ _ _ eq_refl R)as(mid&Run&Rest)end end;lazymatch type of Run with evaluate((panLang.Call _ _ ?args),?st)=_=>lazymatch args with context[panLang.Const(n2w ?off)]=>assert(At:reached Yid s(YNB off)st)by(eapply reached_child;[exact Start|apply seq_left_run]);destruct(Yg0z initial st mid bs pl rows n bo arr tx log buf cell directory floor off M(reached_trans _ _ _ _ _ _ Root At)ltac:(cbn[List.In];tauto)G C Front Prior Run)as(New&Layout&K);assert(E:Ypx s ->Ypx mid)by(intro Begin;exact(Yg10 initial st mid bs pl rows n bo arr tx log builder cell off M(reached_trans _ _ _ _ _ _ Root At)ltac:(cbn[List.In];tauto)G Front Prior Run(Empty Begin)));clear Empty;rename E into Empty;assert(W:memory mid cell=memory s cell)by(exact(eq_trans K Word));clear Word G C K At;rename W into Word,New into G,Layout into C end end;lazymatch type of Rest with evaluate(?q,mid)=_=>assert(Next:reached Yid s q mid)by(eapply reached_child;[exact Start|apply seq_right_run;exact Run])end;clear Start R Run;rename Next into Start,Rest into R).
lazymatch type of R with evaluate(_,?u)=_=>exists u end.
exact(conj Start(conj R(conj G(conj C(conj Word Empty))))).
Qed.
End QYT.
Module QNq.
Import Qaz Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QbU QU Qcv.
Import Parameters.
Import QG QQ QY Qae.
Import SourceSemantics.
Import Qac Qah QaT QaL.
Import lemmas.
Import Qaw QZ Qan Qab Qat Qa0.
Import alignment.
Import QbE Qcx.
Import extra.
Import option.
Import Qe2 Qas.
Import asm.
Import list.
Import alist.
Import Qc1.
Import ffi.
Import QKL Qki QdO QeH QcC QcF Qgq Qkv QED Qev QM4 QU5 QUP QGx QeN QYq QTW Qfc QYj QBZ Qwv QKV Qx6 QXQ QYr QTm QYs QOQ QiL.
Import Qe2 QYT QV6 Qef.
Open Scope N_scope.
Local Opaque Yi guestAst.
Strategy opaque[Yo0 sys_allowed].
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Local Abbreviation Yid:=(Yh guestFn_merge_tx_into_block).
  Theorem Yg12 input ctxt s0 k body en fin w pl rows n bo arr idx buf cell pins nib lower directory floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_withdrawals)body ->reached(Yh guestFn_process_withdrawals)body YaY en ->withdrawal_tables en bo arr idx w ->FLOOKUP(globals en)Ybm=Some(ValWord buf) ->w2n arr+128<=w2n buf ->aligned 3 buf ->w2n buf+64<=w2n(w_ts w) ->w2n YG<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->w2n nib+64<=w2n cell ->map fst pins=[24;32;48] ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(YaY,en)=(None,fin) ->lower<=clock fin ->Ya6 en(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) ->Yvp en(w_ts w)pins ->withdrawal_scan_catalog en(w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf cell directory floor ->w2n nib+64<=floor ->w2n YG<=floor ->Ya6 fin(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) /\ withdrawal_scan_catalog fin(w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf cell directory floor/\memory fin cell=memory en cell.
Proof.
intros D start Root At W KB Arr Align Hi Floor Before Nib NL Off U P Merge Cut Group Pin Catalog NibFloor SpongeFloor.
set(bs:=w_bs w)in*;set(tx:=w_ts w)in*;set(log:=w_log w)in*;set(builder:=BuilderKeyBuffer buf)in*.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Root At)as ToMerge.
pose proof(YN _ _(proj1 M)_ _ ToMerge)as C.
assert(Low:88<=w2n cell)by(change(w2n YG)with 2701132496 in Floor;lia).
destruct(YXM en fin C Merge)as(b&next&tail&z&val&B&Build&B0&E&E0&TailRun&Last&Clock).
pose proof(YN _ _ C _ _ B)as Cb.
destruct(YeAx b next Cb Build)as(first&mid&Here&Entry&Loop&Tail&Exit).
pose proof Group as(hp0&old&fresh&_&_&_&_&_&_&Ts&Bl&Tx&_&Gr&_).
destruct(Ybv en tx tx_rows fresh(Build_record_table 16 20 24 32)Tx(or_intror(or_introl eq_refl)))as(pre&item&post&Row&Slot&Width&_).
assert(Tb:FLOOKUP(globals b)(strlit "ts")=Some(ValWord tx))by(change(FLOOKUP(globals(Yj b))(strlit "ts")=Some(ValWord tx));rewrite B0;exact Ts).
assert(SlotB:Yan b tx 16(Yo item))by(change(Yan(Yj b)tx 16(Yo item));rewrite B0;exact Slot).
assert(Peer:YNF en bs pl rows n bo arr tx log builder item).
{ split;[exact(proj2 Slot)|exists hp0,old,fresh;split;[exact Bl|split;[exact Tx|split;[exact Gr|]]]].
rewrite Row;apply in_or_app;right;left;reflexivity. }
assert(FrameId:forall x:state 64 HostMemory.HostMemory,Yj(Yj x)=Yj x)by(intros[];reflexivity).
destruct(Y2G en bo arr idx w W(YIt input ctxt s0 k body _ en D Root At))as(KeyId&KeyLow&KeyEnd).
change(w2n bs+80<=w2n(YE bs))in KeyLow.
change(w2n(YE bs)+64<=w2n tx)in KeyEnd.
assert(KeyEarly:w2n(YE bs)+64<=w2n arr+128).
{ pose proof W as(_&_&_&_&_&_&_&_&_&_&_&_&_&Bound&Log&Out&_).
change(w_buf w=YE bs)in KeyId;rewrite<-KeyId;lia. }
set(Q:=fun y:state 64 HostMemory.HostMemory=>Ya6 y bs pl rows n bo arr tx log builder/\Yvp y tx pins/\ YNF y bs pl rows n bo arr tx log builder item/\memory y cell=memory en cell/\ withdrawal_scan_catalog y bs pl rows n bo arr tx log buf cell directory floor).
assert(Start:Q(Yj first)).
{ rewrite Entry,B0;split;[exact Group|split;[exact Pin|split;[exact Peer|split;[reflexivity|]]]].
exact(withdrawal_scan_catalog_frame en(Yj en)bs pl rows n bo arr tx log buf cell directory floor(FrameId en)Catalog). }
assert(Step:YHg Ybb b Q YbX).
{ intros x out r It Body Good Init.
pose proof Init as(Gx&_&Px&_&_).
assert(Aw:forall aw,Ya x(strlit "aw")aw ->Yl x tx 16=Word aw).
{ pose proof(YeBY b x tx(Yo item)Cb Tb SlotB It)as Saved.
intros aw Loc;unfold Ya in Loc,Saved;rewrite Saved in Loc;injection Loc as<-;exact(proj1 Px). }
pose proof(YN _ _ Cb _ _ It)as Cx.
refine(YNH YbX x Q Cx(fun _=>false)account_scan_writer(YeAy _ x Q Cx _)ltac:(intros q X;discriminate X)YbX ltac:(vm_compute;reflexivity)x out r(reached_root _ _)Body Good Init).
intros f vs cmd ls rt Check Lookup u result v Visit Run(Gu&Pu&Present&Cell&Current).
unfold Ysy in Check;apply existsb_exists in Check as(name&Inside&Id);apply bool_decide_spec in Id;subst name.
pose proof(reached_trans _ _ _ _ _ _ It Visit)as Under.
destruct(withdrawal_scan_catalog_frame(Yj u)u bs pl rows n bo arr tx log buf cell directory floor(eq_sym(FrameId u))Current)as(h&parts&records&zones&Dir&Snapshot&Iu&HeapFloor&FloorBound&Regions).
pose proof Regions as(BlockOwned&TxOwned&CellOwned&BufOwned&CodeOwned).
pose proof Gu as(h' &_&_&Ptr&_&_&_&FitTx&BsU&_).
unfold Yn in Ptr;rewrite(proj1 Dir)in Ptr;injection Ptr as<-.
assert(Change:exists top more rs zs,w2n h<=w2n top/\YpJ h parts records zones more rs zs/\ YcW result top directory more rs zs/\Ymp result top bs pl rows n bo arr tx log builder more rs zs/\ Ya6 result bs pl rows n bo arr tx log builder/\ Yrl result bs pl rows n bo arr tx log builder buf more rs zs/\ (forall a,YFf tx cell pins a ->memory result a=memory u a) /\YKN u result bs pl rows n bo arr tx log builder).
{ destruct(classical_dec(f=strlit "get_code"))as[->|NCode].
- lookup_merge_table_body Lookup(Yh guestFn_get_code).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ ToMerge B)Under))as Mu.
destruct(YIt input ctxt s0 k body _ u D Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ B Under)))as(bs' &Name&Key).
change(FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs))in BsU.
rewrite BsU in Name;injection Name as<-.
destruct(YeC9 u result h directory parts records zones bs pl rows n bo arr tx log builder buf v Mu Dir Gu Iu Snapshot Key KeyLow KeyEnd KeyEarly(proj1 CodeOwned)(proj2 CodeOwned)Run)as(top&more&Grow&Progress&Final&Tables&GroupResult&Ix&Write).
pose proof(YeBl input ctxt s0 k body en bo arr idx w pl rows n builder cell pins b u result v buf D Root At W Low Before Off B Under Run Gu Pu(Y8O u bs pl rows n bo arr tx log builder buf parts records zones Iu))as(_&_&Keep).
exists top,more,records,zones;exact(conj Grow(conj Progress(conj Final(conj Tables(conj GroupResult(conj Ix(conj Keep Write))))))).
- destruct(classical_dec(f=strlit "idx_start_account"))as[->|NIdx].
+lookup_merge_table_body Lookup(Yh guestFn_idx_start_account).
destruct(YeDS input ctxt s0 k body en fin w pl rows n bo arr idx buf cell pins nib lower b x u result v h directory parts records zones floor D Root At W KB Arr Align Hi Floor Before Nib NL Off U P Merge Cut B It Visit Aw Run Gu Pu Iu Dir Snapshot BufOwned HeapFloor NibFloor SpongeFloor)as(top&more&Grow&Progress&GroupResult&Ix&Final&Tables&Keep&Write).
exists top,more,records,zones;exact(conj Grow(conj Progress(conj Final(conj Tables(conj GroupResult(conj Ix(conj Keep Write))))))).
+assert(Names:List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]))by(cbn[YLL map List.In]in*;intuition congruence).
assert(Target:List.In(f,cmd)Yqi).
{ destruct Names as[<-|[<-|[<-|[<-|[]]]]];first[lookup_merge_table_body Lookup(Yh guestFn_add_balance_change)|lookup_merge_table_body Lookup(Yh guestFn_add_nonce_change)|lookup_merge_table_body Lookup(Yh guestFn_add_code_change)|lookup_merge_table_body Lookup(Yh guestFn_bal_remove_change)];cbn[Yqi List.In];tauto. }
refine(YeDA start en b u result bs pl rows n bo arr tx log buf cell pins h directory parts records zones f vs cmd ls rt v M(Yaa _ _ _ D)ToMerge Floor Before Off Names Lookup B Under Run Gu Iu Pu Dir Snapshot BlockOwned TxOwned CellOwned _).
intros key Key.
refine(YeDj start x u f cmd key bs pl rows n bo arr tx log builder(proj1 M) (reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ ToMerge B)It)Target Visit Key Aw Gx _).
intros h0 xs ys q X Y All Member SlotQ WidthQ.
assert(EqAddr:Yo q=Yo item).
{ pose proof(proj1 Px)as SlotI;change(Yl x tx 16=Word(Yo item))in SlotI.
rewrite SlotQ in SlotI;injection SlotI;auto. }
assert(InI:List.In item ys)by(exact(YeAE x h0 bs pl rows n bo arr tx log builder xs ys item Px X Y All)).
pose proof(proj1(proj1 All q(in_or_app _ _ _(or_intror Member))))as Qready.
pose proof(proj1(proj1 All item(in_or_app _ _ _(or_intror InI))))as Iready.
pose proof(Yba x h0 h0 q item(YaQ x h0 q Qready) (YaQ x h0 item Iready)EqAddr)as ->.
exact(proj2 Present). }
destruct Change as(top&more&rs&zs&Grow&Progress&Final&Tables&GroupResult&Ix&Keep&Write).
split;[exact GroupResult|split;[exact(Ye4q u result tx cell pins Pu(proj1(evaluate_invariants _ _ _ _ Run))Keep)|split]].
- exact(Write item Present).
- split;[change(memory result cell=memory en cell);rewrite(Keep _(or_introl eq_refl));exact Cell|].
apply(withdrawal_scan_catalog_frame result(Yj result)bs pl rows n bo arr tx log buf cell directory floor(FrameId result)).
exists top,more,rs,zs;split;[exact Final|split;[exact Tables|split;[exact Ix|split]]].
+exact(YeA1 h directory parts records zones more rs zs floor HeapFloor FloorBound Progress).
+split;[lia|].
exact(YeDk h parts records zones more rs zs bs tx buf cell Progress ltac:(lia)FitTx ltac:(lia)ltac:(lia)ltac:(lia)Regions). }
pose proof(Ybl8 Ybb b Q outer_guard YbX Step first mid None Here Loop Logic.I Start)as Out.
destruct Out as(Gm&Pins&_&Value&Sm).
assert(Outer:List.In 32(map fst pins))by(rewrite Off;cbn[List.In];tauto).
apply in_map_iff in Outer as([off tab] &Eq&Inside);cbn in Eq;subst off.
destruct(Pins 32 tab Inside)as(Slot32&Zero).
assert(Empty:Ypx mid).
{ destruct Gm as(h&xs&ys&_&_&_&_&_&_&T&_);exists tx,tab;exact(conj T(Pins 32 tab Inside)). }
pose proof(eq_trans E0(Exit Empty))as EqTail.
assert(Gt:Ya6 tail bs pl rows n bo arr tx log builder)by(change(Ya6(Yj tail)bs pl rows n bo arr tx log builder);rewrite EqTail;exact Gm).
pose proof(withdrawal_scan_catalog_frame(Yj mid)tail bs pl rows n bo arr tx log buf cell directory floor ltac:(rewrite EqTail;exact(eq_sym(FrameId mid)))Sm)as St.
assert(Et:Ypx tail)by(change(Ypx(Yj tail));rewrite EqTail;exact Empty).
assert(Vt:memory tail cell=memory en cell)by(change(memory(Yj tail)cell=memory en cell);rewrite EqTail;exact Value).
destruct(Yg11 start tail z bs pl rows n bo arr tx log buf cell directory floor val M(reached_trans _ _ _ _ _ _ ToMerge E)Gt St Low Before TailRun)as(m2&_&Eval2&G2&S2&K2&EI).
pose proof(Ye4g m2 z val(EI Et)Eval2)as Ez.
split;[|split].
- change(Ya6(Yj fin)bs pl rows n bo arr tx log builder);rewrite Last.
change(Ya6(Yj z)bs pl rows n bo arr tx log builder);rewrite Ez;exact G2.
- apply(withdrawal_scan_catalog_frame m2 fin bs pl rows n bo arr tx log buf cell directory floor);[|exact S2].
rewrite<-Ez;change(Yj(Yj fin)=Yj z);rewrite Last;reflexivity.
- change(memory(Yj fin)cell=memory en cell);rewrite Last.
change(memory(Yj z)cell=memory en cell);rewrite Ez;change(memory m2 cell=memory en cell);rewrite K2;exact Vt.
Qed.
End QNq.
Module QYB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qag QaS Qbz.
Import Parameters.
Import Qa6.
Import SourceSemantics.
Import lemmas.
Import QZ QeP.
Import alignment.
Import extra.
Import option.
Import Qas Qt5.
Import asm.
Import list.
Import alist.
Import ffi.
Import QKL Qp1 QED QXL QRu Qev QX6.
Import QYm.
Import QNq.
Open Scope N_scope.
Local Opaque Yi guestAst.
Strategy opaque[Yo0 sys_allowed].
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Definition Yg13 k:=if bool_decide(k=strlit "bal_key_buf" \/k=strlit "bo")then Yht else YdE.
Example merge_catalog_key_checks:forallb(fun k=>forallb(Qag.entry_ok k(Yg13 k))(functions guestAst) &&keeps_key k(Yg13 k)withdrawal_merge) [sk_key;strlit "journal";strlit "journal_cap";strlit "bal_key_buf";strlit "bo"]=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yg14 {F}(s t:state 64 F)bo arr idx:YpS s bo(w2n arr+128)[(56,arr);(64,idx)] ->FLOOKUP(globals t)(strlit "bo")=FLOOKUP(globals s)(strlit "bo") ->memaddrs t=memaddrs s ->(forall a,List.In a[(bo+n2w 56)%w;(bo+n2w 64)%w] ->memory t a=memory s a) ->YaJ(w2n arr+128)(globals t) ->YpS t bo(w2n arr+128)[(56,arr);(64,idx)].
Proof.
intros(B&Gap&_&Fs)Gb D Mem Al;split;[rewrite Gb;exact B|split;[exact Gap|split;[exact Al|]]].
intros off x In;destruct(Fs off x In)as(Le&Sa&Ga);split;[exact Le|split;[rewrite D;exact Sa|]].
unfold Yl in*;rewrite Mem;[exact Ga|].
destruct In as[E|[E|[]]];injection E as<- <-;cbn[List.In];tauto.
Qed.
  End QYB.
Module QYO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qag.
Import Parameters.
Import Qa6.
Import SourceSemantics.
Import lemmas.
Import QeP.
Import alignment.
Import extra.
Import option.
Import Qas Qt5.
Import asm.
Import list.
Import alist.
Import ffi.
Import QKL Qp1 QED QXL QRu QX6.
Import QYm.
Import QNq QYB.
Open Scope N_scope.
Local Opaque Yi guestAst.
Strategy opaque[Yo0 sys_allowed].
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Example merge_bs_check:forallb(Qag.entry_ok(strlit "bs")YdE)(functions guestAst)=true/\ keeps_key(strlit "bs")YdE withdrawal_merge=true.
Proof. vm_compute;split;reflexivity. Qed.
  End QYO.
Module QbPR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qat Qa9 Qau Qae Qc2 QbO Qa0 Qbi QaT Qbm Qcx QQ QG QJ Qaf QY Qab Qac QU Qad QT QN.
Import alignment.
Import Parameters.
Import Qef QatG QaQ Qcv Qasg QatS QbU QGx QcC Qas QeX Qgq QdO QavI Qauw Qav2 Qav7 Q2p Qatr Qats QKI.
Import QaM Qdc ProtectedGlobal.
Import QaX.
Import SourceSemantics.
Import QhI QbY QfS Qbe Qav9.
Open Scope N_scope.
Local Opaque guestAst Yi.
  Lemma Yg15 {F}(s:state 64 F)hp directory segments records zones bs pl rows n bo arr tx log builder old fresh key b0 len0:YcW s hp directory segments records zones ->Ymp s hp bs pl rows n bo arr tx log builder segments records zones ->YcP segments records zones b0 len0 ->aligned 3 hp ->96<=w2n hp<=w2n Yy ->Ya s(strlit "addr")key ->w2n key+20<=dimword 64 ->Yxz s bs pl rows n bo arr tx log builder key 20 ->List.Forall2(YaU s bs)(block_rows++[YaL])old ->List.Forall2(YaU s tx)tx_rows fresh ->Yeq s hp(YdP(YbE bs pl rows n log bo arr builder tx)tx)(old++fresh) ->Ye8z s(Ye84(YD b0 len0)(memory s)).
Proof.
intros Dir Snapshot Prot Align Bound Addr AddrFit Key B Y Group.
pose proof Snapshot as(os&fs&O&Fs&Both&Sep).
destruct(Yrs s hp hp bs tx _ _ os fs old fresh _ _ O Fs Both B Y Group)as(<- & <-).
refine(YeCr s hp directory key segments(YNG records zones)_ bs pl rows n bo arr tx log builder os fs(Ye94 s hp directory segments records zones Dir)Align Bound Addr AddrFit Key O Fs Both _ _ _).
- intros peer b len In S;assert(R:List.In peer(os++fs))by(apply in_or_app;right;exact In);exact(proj1(Sep peer R b len S)).
- intros a A;exact(proj1(YeAP segments records zones b0 len0 a Prot A)).
- intros a A;exact(proj2(YeAP segments records zones b0 len0 a Prot A)).
Qed.
Theorem Yg16 {F}(start en b u z:state 64 F)bs pl rows n bo arr tx log buf hp directory segments records zones f(vs:list(panSem.v 64))cmd ls rt rv b0 len0:let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YaY en ->List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]) ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->reached YaY en Ybb b ->reached Ybb b cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->Ya6 u bs pl rows n bo arr tx log builder ->YcW u hp directory segments records zones ->Ymp u hp bs pl rows n bo arr tx log builder segments records zones ->YcP segments records zones b0 len0 -> (forall key,Ya u(strlit "addr")key ->w2n key+20<=dimword 64/\Yxz u bs pl rows n bo arr tx log builder key 20) ->forall a,YD b0 len0 a ->memory z a=memory u a.
Proof.
intros builder M Base Root Names Look Bsite At Run Group Dir Snapshot Prot Operand.
pose proof(reached_trans _ _ _ _ _ _ Root Bsite)as ToB;pose proof(path_mapped _ _ _ _ M ToB)as Mb;pose proof(YN _ _(proj1 Mb)_ _ At)as C.
assert(Vec:List.In f Ye5m)by(change(List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"add_storage_write";"bal_remove_change";"remove_storage_write"]));cbn[map List.In]in*;tauto).
assert(Full:List.In f QGx.YLL)by(cbn[QGx.YLL map List.In]in*;tauto).
pose proof(Ye7b f vs cmd ls rt Full Vec Look)as Vbody.
pose proof Group as(front&old&fresh&H&A&Hi&BL&TL&_&_&B&T&_&Gr&_).
unfold Yn in H;rewrite(proj1 Dir)in H;injection H as<-;pose proof(proj1 Dir)as H.
assert(Bound:96<=w2n hp<=w2n Yy).
{ destruct Prot as((p&len&Seg&_) &_).
pose proof(proj1(proj2(proj2(proj2 Dir)))p len Seg)as(Lo&Wide&Top);lia. }
set(frame:=Ye84(YD b0 len0)(memory u)).
assert(Key:exists key,Ya u(strlit "addr")key).
{ destruct Vbody as[<-|[<-|[<-|[<-|[]]]]].
- destruct(YeD4 en u(YN _ _(proj1 M)_ _ Root) (reached_trans _ _ _ _ _ _ Bsite At))as(key&_&K&_&_);eauto.
- destruct(YeD5 en u(YN _ _(proj1 M)_ _ Root) (reached_trans _ _ _ _ _ _ Bsite At))as(key&_&_&K&_&_);eauto.
- destruct(YeD6 en u(YN _ _(proj1 M)_ _ Root) (reached_trans _ _ _ _ _ _ Bsite At))as(key&_&K&_&_);eauto.
- destruct(YeD7 en u(YN _ _(proj1 M)_ _ Root) (reached_trans _ _ _ _ _ _ Bsite At))as(key&_&K&_);eauto. }
destruct Key as(key&K);destruct(Operand key K)as(Fit&Words).
pose proof(Yg15 u hp directory segments records zones bs pl rows n bo arr tx log builder old fresh key b0 len0 Dir Snapshot Prot A Bound K Fit Words B T Gr)as EntryDir.
assert(Setup:forall x,reached cmd u(Yh guestFn_bal_ensure_account)x ->Ye8z x frame)by(intros x Here;exact(YeCT cmd u x _ frame Vbody C EntryDir Here(or_introl eq_refl))).
assert(Removal:forall x,reached cmd u(YeCM false)x ->Ye8x x frame)by(intros x Here;apply Ye90;exact(YeCT cmd u x _ frame Vbody C EntryDir Here(or_intror eq_refl))).
intros a In.
refine(YeCb start b u z frame f vs cmd ls rt rv hp M Base ToB Names Look At H Hi Setup _ Run a In).
intros x Here;exact(YeCn cmd start en u x frame Vbody(proj1 M)Root(reached_trans _ _ _ _ _ _ Bsite At)Removal Here).
Qed.
End QbPR.
Module QbPS.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QaT Qae Qab Qau QiP QhA.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX QfM QP8 Qac QbX QQJ Qnb Qbe QaYg QT0 Qio Qac7 Qcx Qaz QD1 QuW QdO QiL QrT Qauj Qaul Qgq Qaur Qkv Qaut QTm Qc2 QbO.
Import Qx6.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Local Abbreviation getcode:=(Yh guestFn_get_code).
  Theorem Yg17 {F}(s t:state 64 F)hp tab segments records zones bs pl rows n bo arr tx log builder keybuf rv:let buf:=YE bs in mapped s ->YcW s hp tab segments records zones ->Ya6 s bs pl rows n bo arr tx log builder ->Yrl s bs pl rows n bo arr tx log builder keybuf segments records zones ->Ymp s hp bs pl rows n bo arr tx log builder segments records zones ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->w2n buf+64<=w2n arr+128 ->Yyy segments buf 52 ->YeAC records zones buf 52 ->w2n buf+52<=w2n bo ->w2n bo+72<=dimword 64 ->evaluate(getcode,s)=(Some(panSem.Return rv),t) ->exists top more,w2n hp<=w2n top/\YpJ hp segments records zones more records zones/\YcW t top tab more records zones/\ Ymp t top bs pl rows n bo arr tx log builder more records zones/\Ya6 t bs pl rows n bo arr tx log builder/\ Yrl t bs pl rows n bo arr tx log builder keybuf more records zones/\YKN s t bs pl rows n bo arr tx log builder/\ (forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a) /\ (forall a,YD bo 72 a ->memory t a=memory s a).
Proof.
intros buf M Dir G Index Snapshot Sk Lo End Early Covered Away BoAfter BoFit Run.
pose proof Dir as(P&_);pose proof G as(h&old&fresh&H&Al&High&BsFit&TxFit&Rest);unfold Yn in H;rewrite P in H;injection H as<-.
refine(YeBn s t hp tab segments records zones buf rv(fun x stop more=>Ymp x stop bs pl rows n bo arr tx log builder more records zones/\ Ya6 x bs pl rows n bo arr tx log builder/\ Yrl x bs pl rows n bo arr tx log builder keybuf more records zones/\YKN s x bs pl rows n bo arr tx log builder/\ (forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory x a=memory s a) /\ (forall a,YD bo 72 a ->memory x a=memory s a))M Dir Sk ltac:(pose proof(w2n_lt tx);lia)Covered Away(conj Snapshot(conj G(conj Index(conj(fun _ H=>H)(conj(fun _ _ _=>eq_refl)(fun _ _=>eq_refl))))))_ _ Run).
- intros x y stop more Grow Data Dom Byte(Snap&Gr&Ix&Retained&Earlier&Out).
assert(Keep:Yeh x y(w2n buf)52)by(intros a _;rewrite(f_equal fst Data:memory y=memory x);reflexivity).
assert(Gl:globals y=globals x)by(exact(f_equal snd Data)).
destruct(YeAM x y stop bs pl rows n bo arr tx log builder more records zones Snap Lo End ltac:(lia)Dom Byte Keep)as(Tables&Retains).
split;[exact Tables|].
split.
+exact(Y9m x y bs pl rows n bo arr tx log builder Gr Lo End Gl Dom Byte Keep).
+split.
*exact(YeC1 x y bs pl rows n bo arr tx log builder keybuf more records zones Lo End Early Gr Ix Gl Dom Byte Keep).
*split.
-- intros r Present;exact(Retains r(Retained r Present)).
-- split;[intros a L E;rewrite(f_equal fst Data:memory y=memory x);exact(Earlier a L E)|].
intros a I;rewrite(f_equal fst Data:memory y=memory x);exact(Out a I).
- intros u mid At Key D Gl Dom Byte W Mark.
pose proof(path_mapped _ _ _ _ M At)as Me.
pose proof(Y9m s u bs pl rows n bo arr tx log builder G Lo End Gl Dom Byte W)as Gu.
pose proof(YeC1 s u bs pl rows n bo arr tx log builder keybuf segments records zones Lo End Early G Index Gl Dom Byte W)as Iu.
assert(Fit:w2n buf+64<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct(YeAM s u hp bs pl rows n bo arr tx log builder segments records zones Snapshot Lo End TxFit Dom Byte W)as(TablesU&Retained).
destruct(YeBq u mid hp tab segments records zones bs pl rows n bo arr tx log builder Me D Gu TablesU Fit Key Mark)as(top&more&Grow&Progress&Final&Tables&Retains).
exists top,more;split;[exact Grow|split;[exact Progress|split;[exact Final|split;[exact Tables|split]]]].
+exact(proj1(Yd6Z u mid bs pl rows n bo arr tx log builder Me Gu Fit Key Mark)).
+split.
*exact(YeC7 u mid bs pl rows n bo arr tx log builder keybuf segments more records zones Me Gu Iu(proj1 Progress)Fit Key Mark).
*split.
-- intros r Present;exact(Retains r(Retained r Present)).
-- destruct(Yd6Z u mid bs pl rows n bo arr tx log builder Me Gu Fit Key Mark)as(_&Words).
split.
2:{ intros a I.
assert(OutReg:YdP(YbE bs pl rows n log bo arr builder tx)tx bo 72)by(left;unfold YbE;right;right;right;left;left;right;left;auto).
rewrite(Words _ _ a OutReg I);apply W;right;unfold YD in I;lia. }
intros a L E.
assert(Prefix:YdP(YbE bs pl rows n log bo arr builder tx)tx(n2w 88)(w2n bs+80-88))by(left;unfold YbE;right;right;right;right;right;auto).
rewrite(Words _ _ a Prefix);[apply W;left;lia|].
unfold YD;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
End QbPS.
Module QbPT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDG Qat Qa9 Qau Qc2 QbO Qa0 Qdq QbE QaT Qbm Qcx QZ QQ QG QJ Qaf QY Qab QT QpZ QGd QUI QV6 QKV QVv QJq Qe2 QeX QdO Qkv Qas QaB.
Import QYT.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation Yid:=(Yh guestFn_merge_tx_into_block).
  Theorem Yg18 {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor off:let builder:=BuilderKeyBuffer buf in mapped initial ->reached QG.entry_call initial(YNB off)s ->List.In off[24;8;40;16;48] ->Ya6 s bs pl rows n bo arr tx log builder ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->88<=w2n cell ->w2n cell+8<=w2n bs ->evaluate(YNB off,s)=(None,t) ->Ya6 t bs pl rows n bo arr tx log builder/\ withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor/\memory t cell=memory s cell/\ (forall a,YD bo 72 a ->memory t a=memory s a).
Proof.
intros builder M At In G Cat Front Prior Run.
pose proof G as(hp&old&fresh&Ptr&A&Max&BFit&TFit&B&T&Block&Tx&ND&Rest).
destruct(YeGX off In)as(br&tr&Br&Tr&Bo&To&Width).
assert(Brow:List.In br(block_rows++[YaL]))by(apply in_or_app;auto).
destruct(Ybv s bs _ _ br Block Brow)as(pre&target&post&_& (DS&_)).
destruct(Ybv s tx _ _ tr Tx Tr)as(pre1&source&post1&_& (SS&_)).
rewrite Bo in DS;rewrite To in SS.
destruct(YcQW s t off bs tx(Yo source)(Yo target)(YN _ _(proj1 M)_ _ At)B T DS SS Run)as(en&end_&val&Edge&Dst&Src&Entry&Body&Exit).
assert(Ge:Ya6 en bs pl rows n bo arr tx log builder)by(change(Ya6(Yj en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(De:Yl en bs(record_offset br)=Word(Yo target))by(change(Yl(Yj en)bs(record_offset br)=Word(Yo target));rewrite Entry,Bo;exact(proj2 DS)).
assert(Se:Yl en tx(record_offset tr)=Word(Yo source))by(change(Yl(Yj en)tx(record_offset tr)=Word(Yo source));rewrite Entry,To;exact(proj2 SS)).
pose proof(withdrawal_scan_catalog_frame s en bs pl rows n bo arr tx log buf cell directory floor Entry Cat)as(h&parts&records&zones&Dir&Snap&Ix&Floor&Bound&Regions).
destruct(YeGV initial en end_ h bs pl rows n bo arr tx log builder buf br tr _ _ val directory parts records zones M(reached_child _ _ _ _ _ _ At Edge)Ge Dir Snap Ix Brow Tr Width De Se Dst Src Body)as(top&more&Grow&Growth&Final&New&Snap' &Ix' &Words).
assert(Prefix:YdP(YbE bs pl rows n log bo arr builder tx)tx(n2w 88)(w2n bs+80-88))by(left;unfold YbE;right;right;right;right;right;auto).
split;[change(Ya6(Yj t)bs pl rows n bo arr tx log builder);rewrite Exit;exact New|].
split.
- apply(withdrawal_scan_catalog_frame end_ t bs pl rows n bo arr tx log buf cell directory floor Exit).
exists top,more,records,zones;split;[exact Final|split;[exact Snap'|split;[exact Ix'|split;[exact Floor|split;[lia|]]]]].
assert(Protect:forall b n,YcP parts records zones b n ->YcP more records zones b n).
{ intros b len((p&size&Cover&L&R) &Separated);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Separated]. }
unfold YU5 in*;destruct Regions as(A1&A2&A3&A4&A5).
exact(conj(Protect _ _ A1)(conj(Protect _ _ A2)(conj(Protect _ _ A3)(conj(Protect _ _ A4)(Protect _ _ A5))))).
- split.
+change(memory(Yj t)cell=memory(Yj s)cell);rewrite Exit,<-Entry;apply(Words(n2w 88)(w2n bs+80-88));[exact Prefix|].
unfold YD;change(w2n(n2w 88:word 64))with 88;lia.
+intros a I;change(memory(Yj t)a=memory(Yj s)a);rewrite Exit,<-Entry;apply(Words bo 72);[|exact I].
left;unfold YbE;right;right;right;left;left;right;left;auto.
Qed.
Theorem Yg19 {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor rv:let builder:=BuilderKeyBuffer buf in mapped initial ->reached QG.entry_call initial Yid s ->Ya6 s bs pl rows n bo arr tx log builder ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->88<=w2n cell ->w2n cell+8<=w2n bs ->evaluate(Yid,s)=(Some(panSem.Return rv),t) ->exists mid,reached Yid s YTb mid/\ evaluate(YTb,mid)=(Some(panSem.Return rv),t) /\ Ya6 mid bs pl rows n bo arr tx log builder/\ withdrawal_scan_catalog mid bs pl rows n bo arr tx log buf cell directory floor/\memory mid cell=memory s cell/\ (Ypx s ->Ypx mid) /\ (forall a,YD bo 72 a ->memory mid a=memory s a).
Proof.
intros builder M Root G C Front Prior R.
assert(Start:reached Yid s Yid s)by(apply reached_root).
assert(Word:memory s cell=memory s cell)by reflexivity.
assert(Empty:Ypx s ->Ypx s)by auto.
assert(OutW:forall a,YD bo 72 a ->memory s a=memory s a)by reflexivity.
do 5(let mid:=fresh "mid" in lazymatch type of R with evaluate(?pg,?st)=_=>let h:=eval hnf in pg in lazymatch h with Seq ?p0 ?q0=>destruct(YaG p0 q0 _ _ _ eq_refl R)as(mid&Run&Rest)end end;lazymatch type of Run with evaluate((panLang.Call _ _ ?args),?st)=_=>lazymatch args with context[panLang.Const(n2w ?off)]=>assert(At:reached Yid s(YNB off)st)by(eapply reached_child;[exact Start|apply seq_left_run]);destruct(Yg18 initial st mid bs pl rows n bo arr tx log buf cell directory floor off M(reached_trans _ _ _ _ _ _ Root At)ltac:(cbn[List.In];tauto)G C Front Prior Run)as(New&Layout&K&KO);assert(E:Ypx s ->Ypx mid)by(intro Begin;exact(Yg10 initial st mid bs pl rows n bo arr tx log builder cell off M(reached_trans _ _ _ _ _ _ Root At)ltac:(cbn[List.In];tauto)G Front Prior Run(Empty Begin)));clear Empty;rename E into Empty;assert(W:memory mid cell=memory s cell)by(exact(eq_trans K Word));assert(WO:forall a,YD bo 72 a ->memory mid a=memory s a)by(intros a I;exact(eq_trans(KO a I)(OutW a I)));clear Word G C K KO At OutW;rename W into Word,New into G,Layout into C,WO into OutW end end;lazymatch type of Rest with evaluate(?q,mid)=_=>assert(Next:reached Yid s q mid)by(eapply reached_child;[exact Start|apply seq_right_run;exact Run])end;clear Start R Run;rename Next into Start,Rest into R).
lazymatch type of R with evaluate(_,?u)=_=>exists u end.
exact(conj Start(conj R(conj G(conj C(conj Word(conj Empty OutW)))))).
Qed.
End QbPT.
Module QbPU.
Import Qaz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ.
Import Parameters.
Import SourceSemantics.
Import QaT.
Import lemmas.
Import Qab Qat Qa0.
Import alignment.
Import extra.
Import option.
Import Qe2 Qas.
Import asm.
Import list.
Import alist.
Import ffi.
Import QKL Qki QdO QeH.
Import Qgq Qkv Ql7 QED QM4 QKI QGx QeN QYj QBZ Qwv QXQ QYr QTm QYs QWe QV6.
Import QbPT QeX Qef.
Open Scope N_scope.
Local Opaque Yi guestAst.
Strategy opaque[Yo0 sys_allowed].
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Local Abbreviation Yid:=(Yh guestFn_merge_tx_into_block).
  Definition Yg1A {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:=exists hp segments records zones,YcW s hp directory segments records zones/\ Ymp s hp bs pl rows n bo arr tx log(BuilderKeyBuffer buf)segments records zones/\ Yrl s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)buf segments records zones/\ YxE directory records zones floor/\floor<=w2n hp/\ YU5 segments records zones bs tx buf cell/\ YcP segments records zones bo 88.
Lemma Yg1B {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:Yg1A s bs pl rows n bo arr tx log buf cell directory floor ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor.
Proof. intros(hp&segments&records&zones&D&S&I&Fl&B&R&_);exists hp,segments,records,zones;exact(conj D(conj S(conj I(conj Fl(conj B R))))). Qed.
Lemma Yg1C {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:Yj t=Yj s ->Yg1A s bs pl rows n bo arr tx log buf cell directory floor ->Yg1A t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros Frame(hp&segments&records&zones&Dir&Snap&Ix&Floor&Bound&Regions&Prot).
exists hp,segments,records,zones;split;[exact(YuX s t hp directory segments records zones Frame Dir)|].
split;[change(Ymp(Yj t)hp bs pl rows n bo arr tx log(BuilderKeyBuffer buf)segments records zones);rewrite Frame;exact Snap|].
split;[exact(YeC2 s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)buf segments records zones Frame Ix)|].
exact(conj Floor(conj Bound(conj Regions Prot))).
Qed.
  End QbPU.
Module QbPV.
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
Import lemmas.
Import alignment.
Import extra.
Import option.
Import Qe2.
Import asm.
Import list.
Import alist.
Import ffi.
Import QbPU QUE Qmu QeX.
Open Scope N_scope.
  Lemma Yg1D parts records zones prefix len b bytes:YcP parts records zones b bytes ->YcP(YeZ6 parts prefix len)records zones b bytes.
Proof. intros((q&n&Known&Lo&Hi) &Apart);split;[exists q,n;exact(conj(or_introl Known)(conj Lo Hi))|exact Apart]. Qed.
Lemma Yg1E parts records zones prefix len r:YvK parts records zones r ->YvK(YeZ6 parts prefix len)records zones r.
Proof. intros Sep b len0 Seg;exact(Yg1D parts records zones prefix len b len0(Sep b len0 Seg)). Qed.
Theorem Yg1F {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->88<=w2n bo ->w2n bo+88<=floor ->Yg1A s bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros(hp&segs&recs&zones&Dir&Snap&Ix&Floor&Bound&Regions)Lo Hi.
destruct(YeZ8 s hp directory segs recs zones floor bo 88 Dir Floor Lo ltac:(lia)Hi Bound)as(D&P).
set(prefix:=bo);set(len:=88)in*.
set(more:=YeZ6 segs prefix len)in*.
exists hp,more,recs,zones;split;[exact D|split].
- destruct Snap as(old&fresh&O&Fs&G&Sep);exists old,fresh;split;[exact O|split;[exact Fs|split;[exact G|]]].
intros item In;exact(Yg1E segs recs zones prefix len item(Sep item In)).
- split.
+intros h old fresh H O Fs G;destruct(Ix h old fresh H O Fs G)as(r&N&W&Ord&R&A1&A2&Sep).
exists r;exact(conj N(conj W(conj Ord(conj R(conj A1(conj A2(Yg1E segs recs zones prefix len r Sep))))))).
+split;[exact Floor|split;[exact Bound|split]].
*unfold YU5 in*;destruct Regions as(A1&A2&A3&A4&A5).
exact(conj(Yg1D _ _ _ prefix len _ _ A1)(conj(Yg1D _ _ _ prefix len _ _ A2)(conj(Yg1D _ _ _ prefix len _ _ A3) (conj(Yg1D _ _ _ prefix len _ _ A4)(Yg1D _ _ _ prefix len _ _ A5))))).
*exact P.
Qed.
End QbPV.
Module QbPW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qat Qa9 Qau Qc2 QbO QbE QaT Qbm Qcx QZ QQ QJ Qab QU QT QN QED QKI Qrz.
Open Scope N_scope.
Local Opaque guestAst Yi.
  Theorem Yg1G {F}(s t:state 64 F)bs pl rows n bo arr tx log builder addr ret:mapped s ->Ya6 s bs pl rows n bo arr tx log builder ->Ya s(strlit "addr")addr ->w2n addr+20<=dimword 64 ->Yxz s bs pl rows n bo arr tx log builder addr 20 ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->Ya6 t bs pl rows n bo arr tx log builder/\ forall b len a,YdP(YbE bs pl rows n log bo arr builder tx)tx b len ->YD b len a ->memory t a=memory s a.
Proof.
intros M G Addr Fit Query Run.
pose proof G as(hp&old&fresh&H&Al&End&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Gr&Bounds).
set(row:=YaL).
assert(Member:List.In row(block_rows++[YaL]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybv s bs _ old row Block Member)as(pre&item&post&_& (Slot&_)).
destruct(Yp7 s t bs(Yo item)ret(proj1 M)Bs Slot Run)as(en&fin&rv&key&Entry&Exit&Input&T&K&V&Body).
unfold Ya in Input,Addr;rewrite Addr in Input;injection Input as<-.
assert(Ge:Ya6 en bs pl rows n bo arr tx log builder)by(change(Ya6(Yj en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(Se:Yl en bs(record_offset row)=Word(Yo item))by(change(Yl(Yj en)bs(record_offset row)=Word(Yo item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Q:Yxz en bs pl rows n bo arr tx log builder addr 20)by(change(Yxz(Yj en)bs pl rows n bo arr tx log builder addr 20);rewrite Entry;exact Query).
destruct(YeA5 en fin bs pl rows n bo arr tx log builder row(Yo item)addr(n2w 1)rv Me Ge Member Se T K V Fit Q Body)as(New&Words&_).
split;[change(Ya6(Yj t)bs pl rows n bo arr tx log builder);rewrite Exit;exact New|].
intros b len a Own C;change(memory(Yj t)a=memory(Yj s)a);rewrite Exit,<-Entry;exact(Words b len a Own C).
Qed.
End QbPW.
Module QbPX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDG Qat Qa9 Qau Qc2 QbO Qa0 Qdq QaT Qbm Qcx QQ QG QJ Qaf QY Qab Qac QU QT Qag QpZ QeO QED QKI QM4.
Import SourceSemantics.
Import QWS Qrq QWW Qkt Qc7 QhW Qh9 Qai Qan Qc1 Qah QaU.
Import QW7 QbPW.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
  Theorem Yg1H input ctxt s0 k entry s t bs pl rows n bo arr tx log builder addr nib lower rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start index_body entry ->reached index_body entry block_lookup_tail s ->FLOOKUP(globals entry)YaF=Some(ValWord nib) ->w2n nib+64<=w2n bs ->w2n YG<=w2n bs ->Ya6 s bs pl rows n bo arr tx log builder ->Ya s(strlit "addr")addr ->w2n addr+20<=dimword 64 ->Yxz s bs pl rows n bo arr tx log builder addr 20 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(block_lookup_tail,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Ya6 t bs pl rows n bo arr tx log builder/\ forall b len a,YdP(YbE bs pl rows n log bo arr builder tx)tx b len ->YD b len a ->w2n nib+64<=w2n a ->w2n YG<=w2n a ->memory t a=memory s a.
Proof.
intros D start Root At Nib NibBs SpBs G Addr Fit Query U P Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YN _ _(proj1 M)_ _ Root)as Ce;pose proof(YN _ _ Ce _ _ At)as Cs.
destruct(YqK block_lookup_tail s s t addr rv(reached_root _ _)Cs Addr Run)as[Fr|(en&fin&before&last&val&Visit&Eq&Arg&Mark&Back&_&Reach&Read&Exit)].
- change(Ya6(Yj t)bs pl rows n bo arr tx log builder/\ forall b len a,YdP(YbE bs pl rows n log bo arr builder tx)tx b len ->YD b len a ->w2n nib+64<=w2n a ->w2n YG<=w2n a ->memory(Yj t)a=memory s a).
rewrite Fr;split;[exact G|reflexivity].
- destruct(Yg1G en fin bs pl rows n bo arr tx log builder addr val(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ At Visit)))ltac:(change(Ya6(Yj en)bs pl rows n bo arr tx log builder);rewrite Eq;exact G)Arg Fit ltac:(change(Yxz(Yj en)bs pl rows n bo arr tx log builder addr 20);rewrite Eq;exact Query)Mark)as(New&Keep).
assert(Gb:Ya6 before bs pl rows n bo arr tx log builder)by(change(Ya6(Yj before)bs pl rows n bo arr tx log builder);rewrite Back;exact New).
pose proof(reached_trans _ _ _ _ _ _ At Reach)as A;pose proof(reached_trans _ _ _ _ _ _ Root A)as Full.
destruct index_witness_checked as(_&_&_&Closed&Key).
assert(Nb:FLOOKUP(globals before)YaF=Some(ValWord nib))by(rewrite(proj2(Yaf _ _ Closed _ _ _ _ Ce Key A));exact Nib).
assert(Time:lower<=clock last)by(pose proof(YaP _ _ _ _ Reach)as T;rewrite Run,Read in T;cbn[snd]in T;lia).
pose proof Gb as(hp&xs&ys&H&Al&Max&BL&TL&_&_&_&_&_&_&Bounds).
split.
+change(Ya6(Yj t)bs pl rows n bo arr tx log builder);rewrite Exit.
exact(Yd6P input ctxt s0 k before last lower bs pl rows n bo arr tx log builder nib rv D Full Nb NibBs U P Gb SpBs Read Time).
+intros b len a Own C NibA SpA.
destruct(Bounds b len Own)as(_&_&Top).
pose proof(YkW before last a rv(YN _ _(proj1 M)_ _ Full) (initialized_witness_word input ctxt s0 k before last hp nib a lower rv D Full H Max ltac:(unfold YD in C;lia)Nb NibA SpA U P Read Time)Read)as W.
change(memory(Yj t)a=memory(Yj s)a);rewrite Exit,<-Eq.
change(memory last a=memory en a);rewrite W;change(memory(Yj before)a=memory en a);rewrite Back;exact(Keep b len a Own C).
Qed.
End QbPX.
Module QbPY.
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
Import QDG Qat Qa9 Qau Qc2 QbO Qa0 Qdq QaT Qbm Qcx QQ QJ Qab Qac QU QT Qag QpZ.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import alignment.
Import Parameters.
Import Qas8 QM4 Qef QaQ Qag QatT QzS Qb5.
Local Abbreviation YhH:=(YhT false).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QWr Qn1 QdC QatU QatW Qpl Qau Qag QatX QI0 Qb97.
Theorem Yg1I {F}(s t:state 64 F)bs pl rows n bo arr tx log buf rv:mapped s ->Ya s(strlit "kb")buf ->Ya6 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->YF0 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)buf ->w2n bo+72<=w2n arr ->w2n bo+72<=w2n buf ->w2n buf+64<=w2n tx ->evaluate(YhH,s)=(Some(panSem.Return rv),t) ->forall a,YD bo 72 a ->memory t a=memory s a.
Proof.
intros M KB Group Index BoArr BoBuf BufTx Run a Cell.
pose proof Group as(hp&old&fresh&H&Al&Max&BL&TL&_&_&B&T&_&Gr&Bounds).
assert(Own:YdP(YbE bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx bo 72)by(left;unfold YbE;right;right;right;left;left;right;left;auto).
destruct(Bounds bo 72 Own)as(Low&_&End).
destruct(Index hp old fresh H B T Gr)as(r&Name&Width&Order&Rest).
assert(Fit:w2n buf+64<=dimword 64)by(pose proof(w2n_lt tx);lia).
refine(Ye85 false YhH s s t a buf hp rv M Fit _ H _ Max _(reached_root _ _)KB Run);try solve[unfold YD in Cell;lia].
intros vs cmd ls rt en fin val Look Site Do.
lookup_merge_table_body Look(Yh guestFn_htab_set).
destruct(Ye0n false s en(proj1 M)Site)as(tab&key&value&Global&Tab&Key&Val).
destruct(Yqf YbkB YhH s en setter(w2n hp)setter_floor_checked(proj1 M)ltac:(vm_compute;reflexivity) (ex_intro _ hp(conj H(conj(N.le_refl _)Max)))Site eq_refl)as(h&Heap&Grow&Limit).
destruct(Ye8J s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)buf M KB Fit Group(Ye8K _ _ _ _ _ _ _ _ _ _ _ Index)hp old fresh H B T Gr en tab h Site Global Heap)as(q&Address&Ready&Apart).
rewrite(proj2(Yaf _ _(proj1 fill_preserves_builder_index)_ _ _ _(proj1 M)(proj2 fill_preserves_builder_index)Site)),Name in Global.
injection Global as<-.
assert(Tq:Ya en(strlit "t")(Yo q))by(rewrite Address;exact Tab).
assert(Early:w2n bo+72<=w2n(Yo q))by(rewrite Address;lia).
exact(Yf1b en fin h q key value val bo 72 a Ready Heap Limit(path_mapped _ _ _ _ M Site)Tq Key Val Do Low ltac:(lia)Early Cell).
Qed.
End QbPY.
Module QbPZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qat Qa9 Qau Qc2 QbO QaT Qcx QQ QG QJ Qab Qac QT QN QED QM4.
Import SourceSemantics.
Import QUC QWW Qai Qan Qc1 Qah QaU QW7 Qev QavK Qas.
Import alignment.
Import Parameters.
Import QavM QavP Qkv QdO Qgq QeX QeH Q3o.
Import extra.
Import asm.
Import Qbe Qf0 QaQ QbPX QavQ Q3o QaU QbPY.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
  Theorem Yg1J input ctxt s0 k s t bs pl rows n bo arr tx log buf nib(cell:word 64)pins lower rv hp directory segments records zones floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in reached QG.entry_call start index_body s ->FLOOKUP(globals s)Ybm=Some(ValWord buf) ->FLOOKUP(globals s)YaF=Some(ValWord nib) ->w2n nib+64<=w2n cell ->w2n YG<=w2n cell ->w2n cell+8<=w2n bs ->w2n bs+80<=w2n buf ->aligned 3 buf ->w2n buf+64<=w2n tx ->Y57 pins ->Ya6 s bs pl rows n bo arr tx log builder ->Yvp s tx pins ->Yrl s bs pl rows n bo arr tx log builder buf segments records zones ->YcW s hp directory segments records zones ->Ymp s hp bs pl rows n bo arr tx log builder segments records zones ->YcP segments records zones buf 64 ->YxE directory records zones floor ->w2n nib+64<=floor ->w2n YG<=floor ->YeDH s bs pl rows n bo arr tx log builder ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(index_body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->w2n bs<=w2n bo ->w2n bo+72<=w2n buf ->w2n bo+72<=w2n arr ->forall a,YD bo 72 a ->memory t a=memory s a.
Proof.
intros D start builder Root KB Nib NL Floor Before Low Align Hi Off G Pin Index Dir Snap BufOwned FloorHeap NibHeap SpongeHeap Source U P Run Cut BsBo BoBuf BoArr.
set(I:=fun x:state 64 HostMemory.HostMemory=>forall a,YD bo 72 a ->memory x a=memory s a).
assert(OwnBo:YdP(YbE bs pl rows n log bo arr builder tx)tx bo 72)by(left;unfold YbE;right;right;right;left;left;right;left;auto).
refine(proj1(YeDP input ctxt s0 k s t bs pl rows n bo arr tx log buf nib cell pins lower rv hp directory segments records zones floor I D Root KB Nib NL Floor Before Low Align Hi Off G Pin Index Dir Snap BufOwned FloorHeap NibHeap SpongeHeap Source U P Run Cut ltac:(intros a _;reflexivity)_ _ _)).
- intros p x y Piece Mx Kx Gx Ev Ix a C.
destruct(YKo x y buf p Piece(proj1 Mx)Kx ltac:(pose proof(w2n_lt tx);lia)Ev)as(_&Around).
change(memory y a=memory s a);rewrite(Around a ltac:(unfold YD in C;lia));exact(Ix a C).
- intros x y addr val At Gx Ax Fx Qx Ev Ix a C.
assert(Time:lower<=clock y)by(pose proof(YaP _ _ _ _ At)as E;rewrite Run,Ev in E;cbn[snd]in E;lia).
destruct(Yg1H input ctxt s0 k s x y bs pl rows n bo arr tx log builder addr nib lower val D Root At Nib ltac:(lia)ltac:(lia)Gx Ax Fx Qx U P Ev Time)as(_&Keep).
change(memory y a=memory s a);rewrite(Keep bo 72 a OwnBo C ltac:(unfold YD in C;lia)ltac:(unfold YD in C;lia));exact(Ix a C).
- intros x y val At Kx Gx Ix Ev Ix0 a C.
change(memory y a=memory s a);assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
rewrite(Yg1I x y bs pl rows n bo arr tx log buf val(path_mapped _ _ _ _(path_mapped _ _ _ _ M Root)At)Kx Gx Ix BoArr BoBuf Hi Ev a C);exact(Ix0 a C).
Qed.
End QbPZ.
Module QbPa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qau Qcx QZ QQ QG QJ Qaf QY QU QT QN Qag QED QM4.
Import SourceSemantics.
Import QUC Qai Qan Qc1 Qah QaU Qev QU5 QUP QVj QkH Qjp QbU Qcv QeN QTG Qas.
Import alignment.
Import Qkv QdO Qgq QeX QeH.
Import Parameters.
Import extra.
Import asm.
Import QbPZ.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
  Theorem Yg1K input ctxt s0 k body en fin w pl rows n bo arr idx buf(cell:word 64)pins(nib:word 64)lower b x u z val hp directory segments records zones floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_withdrawals)body ->reached(Yh guestFn_process_withdrawals)body YaY en ->withdrawal_tables en bo arr idx w ->FLOOKUP(globals en)Ybm=Some(ValWord buf) ->w2n arr+128<=w2n buf ->aligned 3 buf ->w2n buf+64<=w2n(w_ts w) ->w2n YG<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->w2n nib+64<=w2n cell ->map fst pins=[24;32;48] ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(YaY,en)=(None,fin) ->lower<=clock fin ->reached YaY en Ybb b ->reached Ybb b YbX x ->reached YbX x index_body u -> (forall aw,Ya x(strlit "aw")aw ->Yl x(w_ts w)16=Word aw) ->evaluate(index_body,u)=(Some(panSem.Return val),z) ->Ya6 u(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) ->Yvp u(w_ts w)pins ->Yrl u(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)buf segments records zones ->YcW u hp directory segments records zones ->Ymp u hp(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)segments records zones ->YcP segments records zones buf 64 ->YxE directory records zones floor ->w2n nib+64<=floor ->w2n YG<=floor ->w2n(w_bs w)<=w2n bo ->w2n bo+72<=w2n buf ->w2n bo+72<=w2n arr ->forall a,YD bo 72 a ->memory z a=memory u a.
Proof.
intros D start Root At W KB Arr Align Hi Floor Before Nib NL Off U P Merge Cut B It Visit Aw Run G Pin Index Dir Snap Owned HeapFloor NibFloor SpongeFloor BsBo BoBuf BoArr.
pose proof(reached_trans _ _ _ _ _ _ It Visit)as Site.
pose proof(reached_trans _ _ _ _ _ _ B Site)as Hit;pose proof(reached_trans _ _ _ _ _ _ At Hit)as Full.
assert(Cs:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YN _ _ Cs _ _ Root)as Ce;pose proof(YN _ _ Ce _ _ At)as Cm.
assert(Key:FLOOKUP(globals u)Ybm=Some(ValWord buf)).
{ rewrite(YeB7 body u _ Ce Full),<-(YeB7 body en _ Ce At);exact KB. }
assert(Ni:FLOOKUP(globals u)YaF=Some(ValWord nib)).
{ rewrite(proj2(Yaf _ _(proj1 nibble_key_checked)_ _ _ _ Cm(eq_refl:keeps_key YaF YsS YaY=true)Hit));exact Nib. }
destruct(Y2G en bo arr idx w W(YIt input ctxt s0 k body _ en D Root At))as(Id&First&Last).
destruct W as(frontier&aa&dd&ee&_&_&_&_&_&_&_&_&_&KeyEnd&LogEnd&OutEnd&_).
rewrite<-Id in First.
refine(Yg1J input ctxt s0 k u z(w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf nib cell pins lower val hp directory segments records zones floor D(reached_trans _ _ _ _ _ _ Root Full)Key Ni NL Floor Before ltac:(lia)Align Hi(Ye4t pins Off)G Pin Index Dir Snap Owned HeapFloor NibFloor SpongeFloor _ U P Run _ BsBo BoBuf BoArr).
- intros pre HH;pose proof G as(h&xs&ys&_&_&_&_&Fit&_).
assert(M:mapped start)by(split;[exact Cs|exact(YQ guestAst _ s0 D)]).
exact(YeBc start x u pre(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)buf M(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ B It)))Visit Aw Key eq_refl Hi ltac:(pose proof(w2n_lt h);lia)HH).
- pose proof(YaP _ _ _ _ Hit)as T;rewrite Merge,Run in T;cbn[snd]in T;lia.
Qed.
End QbPa.
Module QbPb.
Import Qef Qaz Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QbU QU Qcv.
Import Parameters.
Import QG QQ QY Qae.
Import SourceSemantics.
Import Qac Qah QaT QaL.
Import lemmas.
Import Qaw QZ Qan Qab Qat Qa0 Qau.
Import alignment.
Import QbE Qcx.
Import extra.
Import option.
Import Qe2 Qas.
Import asm.
Import list.
Import alist.
Import Qc1.
Import ffi.
Import QKL Qki QdO QeH QeX QcC QcF Qgq Qkv QED Qev QM4 QKI QU5 QUP QGx QeN QYq QTW Qfc QYj QBZ Qwv QKV QXQ QYr QTm QYs QOQ QiL QV6 QbPR QbPS QbPT QbPU QbPa.
Open Scope N_scope.
Local Opaque Yi guestAst.
Strategy opaque[Yo0 sys_allowed].
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Local Abbreviation Yid:=(Yh guestFn_merge_tx_into_block).
  Theorem Yg1L input ctxt s0 k body en fin w pl rows n bo arr idx buf cell pins nib lower directory floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_withdrawals)body ->reached(Yh guestFn_process_withdrawals)body YaY en ->withdrawal_tables en bo arr idx w ->FLOOKUP(globals en)Ybm=Some(ValWord buf) ->w2n arr+128<=w2n buf ->aligned 3 buf ->w2n buf+64<=w2n(w_ts w) ->w2n YG<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->w2n nib+64<=w2n cell ->map fst pins=[24;32;48] ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(YaY,en)=(None,fin) ->lower<=clock fin ->Ya6 en(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) ->Yvp en(w_ts w)pins ->Yg1A en(w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf cell directory floor ->w2n nib+64<=floor ->w2n YG<=floor ->Ya6 fin(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) /\ withdrawal_scan_catalog fin(w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf cell directory floor/\memory fin cell=memory en cell/\ (forall a,YD bo 72 a ->memory fin a=memory en a).
Proof.
intros D start Root At W KB Arr Align Hi Floor Before Nib NL Off U P Merge Cut Group Pin Catalog NibFloor SpongeFloor.
set(bs:=w_bs w)in*;set(tx:=w_ts w)in*;set(log:=w_log w)in*;set(builder:=BuilderKeyBuffer buf)in*.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Root At)as ToMerge.
pose proof(YN _ _(proj1 M)_ _ ToMerge)as C.
assert(Low:88<=w2n cell)by(change(w2n YG)with 2701132496 in Floor;lia).
destruct(YXM en fin C Merge)as(b&next&tail&z&val&B&Build&B0&E&E0&TailRun&Last&Clock).
pose proof(YN _ _ C _ _ B)as Cb.
destruct(YeAx b next Cb Build)as(first&mid&Here&Entry&Loop&Tail&Exit).
pose proof Group as(hp0&old&fresh&_&_&_&_&_&_&Ts&Bl&Tx&_&Gr&_).
destruct(Ybv en tx tx_rows fresh(Build_record_table 16 20 24 32)Tx(or_intror(or_introl eq_refl)))as(pre&item&post&Row&Slot&Width&_).
assert(Tb:FLOOKUP(globals b)(strlit "ts")=Some(ValWord tx))by(change(FLOOKUP(globals(Yj b))(strlit "ts")=Some(ValWord tx));rewrite B0;exact Ts).
assert(SlotB:Yan b tx 16(Yo item))by(change(Yan(Yj b)tx 16(Yo item));rewrite B0;exact Slot).
assert(Peer:YNF en bs pl rows n bo arr tx log builder item).
{ split;[exact(proj2 Slot)|exists hp0,old,fresh;split;[exact Bl|split;[exact Tx|split;[exact Gr|]]]].
rewrite Row;apply in_or_app;right;left;reflexivity. }
assert(FrameId:forall x:state 64 HostMemory.HostMemory,Yj(Yj x)=Yj x)by(intros[];reflexivity).
destruct(Y2G en bo arr idx w W(YIt input ctxt s0 k body _ en D Root At))as(KeyId&KeyLow&KeyEnd).
change(w2n bs+80<=w2n(YE bs))in KeyLow.
change(w2n(YE bs)+64<=w2n tx)in KeyEnd.
assert(KeyEarly:w2n(YE bs)+64<=w2n arr+128).
{ pose proof W as(_&_&_&_&_&_&_&_&_&_&_&_&_&Bound&Log&Out&_).
change(w_buf w=YE bs)in KeyId;rewrite<-KeyId;lia. }
assert(BoAfter:w2n(YE bs)+52<=w2n bo).
{ pose proof W as(_&_&_&_&_&_&_&_&_&_&_&_&_&BL0&LB0&_).
change(w_buf w=YE bs)in KeyId;rewrite<-KeyId;lia. }
assert(BoTx:w2n bo+88<=w2n tx).
{ pose proof W as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&BA0&AT0&_);lia. }
assert(BoFit:w2n bo+72<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(BsBo:w2n bs<=w2n bo)by lia.
assert(BoArr:w2n bo+72<=w2n arr).
{ pose proof W as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&BA1&_);lia. }
assert(BoBuf:w2n bo+72<=w2n buf)by lia.
set(Q:=fun y:state 64 HostMemory.HostMemory=>Ya6 y bs pl rows n bo arr tx log builder/\Yvp y tx pins/\ YNF y bs pl rows n bo arr tx log builder item/\memory y cell=memory en cell/\ Yg1A y bs pl rows n bo arr tx log buf cell directory floor/\(forall a,YD bo 72 a ->memory y a=memory en a)).
assert(Start:Q(Yj first)).
{ rewrite Entry,B0;split;[exact Group|split;[exact Pin|split;[exact Peer|split;[reflexivity|]]]].
split;[exact(Yg1C en(Yj en)bs pl rows n bo arr tx log buf cell directory floor(FrameId en)Catalog)|intros;reflexivity]. }
assert(Step:YHg Ybb b Q YbX).
{ intros x out r It Body Good Init.
pose proof Init as(Gx&_&Px&_&_).
assert(Aw:forall aw,Ya x(strlit "aw")aw ->Yl x tx 16=Word aw).
{ pose proof(YeBY b x tx(Yo item)Cb Tb SlotB It)as Saved.
intros aw Loc;unfold Ya in Loc,Saved;rewrite Saved in Loc;injection Loc as<-;exact(proj1 Px). }
pose proof(YN _ _ Cb _ _ It)as Cx.
refine(YNH YbX x Q Cx(fun _=>false)account_scan_writer(YeAy _ x Q Cx _)ltac:(intros q X;discriminate X)YbX ltac:(vm_compute;reflexivity)x out r(reached_root _ _)Body Good Init).
intros f vs cmd ls rt Check Lookup u result v Visit Run(Gu&Pu&Present&Cell&Current&OutU).
unfold Ysy in Check;apply existsb_exists in Check as(name&Inside&Id);apply bool_decide_spec in Id;subst name.
pose proof(reached_trans _ _ _ _ _ _ It Visit)as Under.
destruct(Yg1C(Yj u)u bs pl rows n bo arr tx log buf cell directory floor(eq_sym(FrameId u))Current)as(h&parts&records&zones&Dir&Snapshot&Iu&HeapFloor&FloorBound&Regions&ProtBo).
pose proof Regions as(BlockOwned&TxOwned&CellOwned&BufOwned&CodeOwned).
pose proof Gu as(h' &_&_&Ptr&_&_&_&FitTx&BsU&_).
unfold Yn in Ptr;rewrite(proj1 Dir)in Ptr;injection Ptr as<-.
assert(Change:exists top more rs zs,w2n h<=w2n top/\YpJ h parts records zones more rs zs/\ YcW result top directory more rs zs/\Ymp result top bs pl rows n bo arr tx log builder more rs zs/\ Ya6 result bs pl rows n bo arr tx log builder/\ Yrl result bs pl rows n bo arr tx log builder buf more rs zs/\ (forall a,YFf tx cell pins a ->memory result a=memory u a) /\YKN u result bs pl rows n bo arr tx log builder/\ (forall a,YD bo 72 a ->memory result a=memory u a)).
{ destruct(classical_dec(f=strlit "get_code"))as[->|NCode].
- lookup_merge_table_body Lookup(Yh guestFn_get_code).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ ToMerge B)Under))as Mu.
destruct(YIt input ctxt s0 k body _ u D Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ B Under)))as(bs' &Name&Key).
change(FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs))in BsU.
rewrite BsU in Name;injection Name as<-.
destruct(Yg17 u result h directory parts records zones bs pl rows n bo arr tx log builder buf v Mu Dir Gu Iu Snapshot Key KeyLow KeyEnd KeyEarly(proj1 CodeOwned)(proj2 CodeOwned)BoAfter BoFit Run)as(top&more&Grow&Progress&Final&Tables&GroupResult&Ix&Write&_&OutG).
pose proof(YeBl input ctxt s0 k body en bo arr idx w pl rows n builder cell pins b u result v buf D Root At W Low Before Off B Under Run Gu Pu(Y8O u bs pl rows n bo arr tx log builder buf parts records zones Iu))as(_&_&Keep).
exists top,more,records,zones;exact(conj Grow(conj Progress(conj Final(conj Tables(conj GroupResult(conj Ix(conj Keep(conj Write OutG)))))))).
- destruct(classical_dec(f=strlit "idx_start_account"))as[->|NIdx].
+lookup_merge_table_body Lookup(Yh guestFn_idx_start_account).
destruct(YeDS input ctxt s0 k body en fin w pl rows n bo arr idx buf cell pins nib lower b x u result v h directory parts records zones floor D Root At W KB Arr Align Hi Floor Before Nib NL Off U P Merge Cut B It Visit Aw Run Gu Pu Iu Dir Snapshot BufOwned HeapFloor NibFloor SpongeFloor)as(top&more&Grow&Progress&GroupResult&Ix&Final&Tables&Keep&Write).
exists top,more,records,zones;exact(conj Grow(conj Progress(conj Final(conj Tables(conj GroupResult(conj Ix(conj Keep(conj Write(Yg1K input ctxt s0 k body en fin w pl rows n bo arr idx buf cell pins nib lower b x u result v h directory parts records zones floor D Root At W KB Arr Align Hi Floor Before Nib NL Off U P Merge Cut B It Visit Aw Run Gu Pu Iu Dir Snapshot BufOwned HeapFloor NibFloor SpongeFloor BsBo BoBuf BoArr))))))))).
+assert(Names:List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]))by(cbn[YLL map List.In]in*;intuition congruence).
assert(Target:List.In(f,cmd)Yqi).
{ destruct Names as[<-|[<-|[<-|[<-|[]]]]];first[lookup_merge_table_body Lookup(Yh guestFn_add_balance_change)|lookup_merge_table_body Lookup(Yh guestFn_add_nonce_change)|lookup_merge_table_body Lookup(Yh guestFn_add_code_change)|lookup_merge_table_body Lookup(Yh guestFn_bal_remove_change)];cbn[Yqi List.In];tauto. }
assert(Operand:forall key,Ya u(strlit "addr")key ->w2n key+20<=dimword 64/\Yxz u bs pl rows n bo arr tx log builder key 20).
{ intros key Key.
refine(YeDj start x u f cmd key bs pl rows n bo arr tx log builder(proj1 M) (reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ ToMerge B)It)Target Visit Key Aw Gx _).
intros h0 xs ys q X Y All Member SlotQ WidthQ.
assert(EqAddr:Yo q=Yo item).
{ pose proof(proj1 Px)as SlotI;change(Yl x tx 16=Word(Yo item))in SlotI.
rewrite SlotQ in SlotI;injection SlotI;auto. }
assert(InI:List.In item ys)by(exact(YeAE x h0 bs pl rows n bo arr tx log builder xs ys item Px X Y All)).
pose proof(proj1(proj1 All q(in_or_app _ _ _(or_intror Member))))as Qready.
pose proof(proj1(proj1 All item(in_or_app _ _ _(or_intror InI))))as Iready.
pose proof(Yba x h0 h0 q item(YaQ x h0 q Qready) (YaQ x h0 item Iready)EqAddr)as ->.
exact(proj2 Present). }
destruct(YeDA start en b u result bs pl rows n bo arr tx log buf cell pins h directory parts records zones f vs cmd ls rt v M(Yaa _ _ _ D)ToMerge Floor Before Off Names Lookup B Under Run Gu Iu Pu Dir Snapshot BlockOwned TxOwned CellOwned Operand)as(top&more&rs&zs&V1&V2&V3&V4&V5&V6&V7&V8).
exists top,more,rs,zs;split;[exact V1|split;[exact V2|split;[exact V3|split;[exact V4|split;[exact V5|split;[exact V6|split;[exact V7|split;[exact V8|]]]]]]]].
intros a I;exact(Yg16 start en b u result bs pl rows n bo arr tx log buf h directory parts records zones f vs cmd ls rt v bo 88 M(Yaa _ _ _ D)ToMerge Names Lookup B Under Run Gu Dir Snapshot ProtBo Operand a ltac:(unfold YD in*;lia)). }
destruct Change as(top&more&rs&zs&Grow&Progress&Final&Tables&GroupResult&Ix&Keep&Write&OutK).
split;[exact GroupResult|split;[exact(Ye4q u result tx cell pins Pu(proj1(evaluate_invariants _ _ _ _ Run))Keep)|split]].
- exact(Write item Present).
- split;[change(memory result cell=memory en cell);rewrite(Keep _(or_introl eq_refl));exact Cell|].
split.
2:{ intros a I;change(memory result a=memory en a);rewrite(OutK a I);exact(OutU a I). }
apply(Yg1C result(Yj result)bs pl rows n bo arr tx log buf cell directory floor(FrameId result)).
exists top,more,rs,zs;split;[exact Final|split;[exact Tables|split;[exact Ix|split]]].
+exact(YeA1 h directory parts records zones more rs zs floor HeapFloor FloorBound Progress).
+split;[lia|split].
*exact(YeDk h parts records zones more rs zs bs tx buf cell Progress ltac:(lia)FitTx ltac:(lia)ltac:(lia)ltac:(lia)Regions).
*exact(Y1i h parts records zones more rs zs bo 88 ProtBo ltac:(lia)Progress). }
pose proof(Ybl8 Ybb b Q outer_guard YbX Step first mid None Here Loop Logic.I Start)as Out.
destruct Out as(Gm&Pins&_&Value& (Sm0&OutM)).
pose proof(Yg1B(Yj mid)bs pl rows n bo arr tx log buf cell directory floor Sm0)as Sm.
assert(Outer:List.In 32(map fst pins))by(rewrite Off;cbn[List.In];tauto).
apply in_map_iff in Outer as([off tab] &Eq&Inside);cbn in Eq;subst off.
destruct(Pins 32 tab Inside)as(Slot32&Zero).
assert(Empty:Ypx mid).
{ destruct Gm as(h&xs&ys&_&_&_&_&_&_&T&_);exists tx,tab;exact(conj T(Pins 32 tab Inside)). }
pose proof(eq_trans E0(Exit Empty))as EqTail.
assert(Gt:Ya6 tail bs pl rows n bo arr tx log builder)by(change(Ya6(Yj tail)bs pl rows n bo arr tx log builder);rewrite EqTail;exact Gm).
pose proof(withdrawal_scan_catalog_frame(Yj mid)tail bs pl rows n bo arr tx log buf cell directory floor ltac:(rewrite EqTail;exact(eq_sym(FrameId mid)))Sm)as St.
assert(Et:Ypx tail)by(change(Ypx(Yj tail));rewrite EqTail;exact Empty).
assert(Vt:memory tail cell=memory en cell)by(change(memory(Yj tail)cell=memory en cell);rewrite EqTail;exact Value).
destruct(Yg19 start tail z bs pl rows n bo arr tx log buf cell directory floor val M(reached_trans _ _ _ _ _ _ ToMerge E)Gt St Low Before TailRun)as(m2&_&Eval2&G2&S2&K2&EI&KO).
pose proof(Ye4g m2 z val(EI Et)Eval2)as Ez.
split;[|split;[|split]].
- change(Ya6(Yj fin)bs pl rows n bo arr tx log builder);rewrite Last.
change(Ya6(Yj z)bs pl rows n bo arr tx log builder);rewrite Ez;exact G2.
- apply(withdrawal_scan_catalog_frame m2 fin bs pl rows n bo arr tx log buf cell directory floor);[|exact S2].
rewrite<-Ez;change(Yj(Yj fin)=Yj z);rewrite Last;reflexivity.
- change(memory(Yj fin)cell=memory en cell);rewrite Last.
change(memory(Yj z)cell=memory en cell);rewrite Ez;change(memory m2 cell=memory en cell);rewrite K2;exact Vt.
- intros a I;change(memory(Yj fin)a=memory en a);rewrite Last.
change(memory(Yj z)a=memory en a);rewrite Ez;change(memory m2 a=memory en a);rewrite(KO a I).
change(memory(Yj tail)a=memory en a);rewrite EqTail;exact(OutM a I).
Qed.
End QbPb.
Module Q0M.
Import Qbg Qaz Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qag QU Qbz.
Import Parameters.
Import Qa6 Qbd QG QaA QQ QaY QY QaW Qdi.
Import SourceSemantics.
Import Qac Qah.
Import lemmas.
Import Qaw QZ Qan QaB QeP QcM Qab Qcd Qau.
Import alignment.
Import Qic.
Import extra.
Import option.
Import Qcb Qas Qt5.
Import asm.
Import list.
Import alist.
Import Qc1 Qjp.
Import ffi.
Import Qc4 QjP QKL QeA QI0 Qp1 Qkv QED QRR QW1 Qd0 QXL QXR QXC Qu4 QRu QYb QX5 QVj Qev QKd QX6 QM4 Qv0 QXU QXg QRA QU5 QUP QYm QXE QNq QYB QfA QYO QbPV QbPb.
Open Scope N_scope.
Local Opaque Yi guestAst.
Strategy opaque[Yo0 sys_allowed].
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
  Theorem Yg1M input ctxt s0 k u v lower bo arr pl rows n bs cell nibu:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yh8 u ->evaluate(Yh8,u)=(None,v) ->lower<=clock v ->Ya u(strlit "pl")pl ->w2n YG<=w2n cell ->w2n cell+8<=w2n bs ->FLOOKUP(globals u)YaF=Some(ValWord nibu) ->w2n nibu+64<=w2n cell ->w2n YG<=w2n pl ->w2n nibu+64<=w2n pl ->YbR u bo arr pl rows n bs(pl+n2w 48)%w ->YbR u bo arr pl rows n bs(pl+n2w 56)%w ->YbR u bo arr pl rows n bs cell ->YbR v bo arr pl rows n bs cell/\Yl v bo 64=Yl u bo 64/\memory v cell=memory u cell.
Proof.
intros D start U P AtCall Whole Cut Pl CSp CellBs Nu NibC Spl NibPl C48 C56 CatU.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(Yaa _ _ _ D).
pose proof(path_mapped _ _ _ _ M AtCall)as Mu.
destruct(YS9 YeYf Yh8 start u lower withdrawal_after_block_record M Base U P AtCall ltac:(pose proof(evaluate_clock _ _ _ _ Whole);lia))as(b0&out&_&Out&_&CallSite).
pose proof Whole as Run0.
destruct(YbP _ _ _ _ _ Run0 Logic.I)as(vs&pc&ls&sh&rv&t&Args&Look&Run&_& ->).
change(extra.OPT_MMAP(eval u)[Var Local(strlit "pl")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Pl;rewrite Pl in Args;injection Args as<-.
change(lower<=clock t)in Cut.
assert(Fn:FLOOKUP Yi(strlit "process_withdrawals")=Some([(strlit "pl",One)],(wb,One)))by(vm_compute;reflexivity).
pose proof Look as L;unfold lookup_code in L;rewrite(proj1 Mu),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(s:=st)in*end.
assert(AtBody:reached Yh8 u wb s).
{ eapply reached_child;[apply reached_root|apply called_run with(rt:=One);exists[ValWord pl];split;[cbn[extra.OPT_MMAP eval];rewrite Pl;reflexivity|split;[exact Look|exact(YkD _ _ _ _ Whole)]]]. }
pose proof(reached_trans _ _ _ _ _ _ CallSite AtBody)as Site.
pose proof(Yx6 u s bo arr pl rows n bs cell Mu eq_refl CatU)as CatS.
destruct CatS as((Bs&Low&Plend&Rlow&Rend&Rslot&Nslot) & (idx&O) &InputIndex&hp&directory&parts&records&zones&keybuf&floor&Dir&Views&HeapFloor&FloorRange&BufName&SkEnd&BRegion&CellRegion&BufRegion&SkRegion).
assert(Pls:Ya s(strlit "pl")pl)by reflexivity.
destruct(YaG Qc4.fresh_tx_call _ s t rv eq_refl Run)as(mid&New&Rest).
assert(Fresh:reached QG.entry_call start Qc4.fresh_tx_call s)by(eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Out Site)|apply seq_left_run]).
assert(Cut0:lower<=clock s)by(pose proof(evaluate_clock _ _ _ _ Run);lia).
destruct(Yg0n start s mid lower bo arr idx M Base Fresh U P Cut0 New O)as(w&suffix&stop&W&Passive).
destruct(Ys3 start s mid lower M Base Fresh U P Cut0 New)as(base&H&T&G&Dom&Byte&Older).
pose proof W as(mid_heap&a&d&e&Hm&Al&Hi&SkW&J&Cap&Bb&Ts&_&_&_&_&_&_&Bgap&Btend&Lr&Lw&Ls&End&_);rewrite G,Bs in Bb;injection Bb as Eq;rewrite T in Ts;injection Ts as Ts.
assert(Field:forall off,off<=56 ->Yl mid pl off=Yl s pl off).
assert(Bfit:w2n bs<=w2n base)by(rewrite Eq,Ts;lia).
{ intros off Bound;unfold Yl;apply Older;rewrite Yq by(pose proof(w2n_lt base);lia);lia. }
assert(Plm:Ya mid(strlit "pl")pl)by(unfold Ya;rewrite(Yil _ _ _ _ New);exact Pls).
assert(At:reached wb s(match wb with Seq _ q=>q|_=>panLang.Skip end)mid)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact New]).
  assert(Key:w_buf w=YE bs).
{ assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct system_tail_dominance_checked as(Closed&Init&_).
destruct withdrawal_key_checks as(BadW&Kw).
destruct(Yfu _ _ _ Closed _ _ _ _ C Init BadW AtCall)as(q&st&K&Reach&Sub).
pose proof(Yc7 Yeg _ _ _ _ C Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(initialized_block_key_address input ctxt s0 k st D Reach)as(bs' &Bs' &Sk').
pose proof(YN _ _ C _ _ Reach)as Cst.
destruct initialized_tail_checked as(_&_&_&_&Kst&Tall&_).
destruct sys_cut_checks as(_&Kt&Ball&_).
assert(Bu:FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs'))by(rewrite(proj2(Yaf _ _ Ball _ _ _ _ Cst Kt Sub));exact Bs').
assert(Su:FLOOKUP(globals u)sk_key=Some(ValWord(YE bs')))by(rewrite(proj2(Yaf _ _ Tall _ _ _ _ Cst Kst Sub));exact Sk').
change(FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs))in Bs;rewrite Bu in Bs;injection Bs as ->.
pose proof(reached_trans _ _ _ _ _ _ AtBody At)as Rum.
pose proof(proj2(Yaf _ _ Tall _ _ _ _(proj1 Mu)Kw Rum))as Km.
rewrite SkW,Su in Km;injection Km as E;exact E. }
destruct(returning_input_decl _ _ _ _ _ _ _ _ _ At Rest)as(cnt&z&ReadN&A1&E1& ->).
pose proof(withdrawal_field_read mid pl 56 n cnt Plm(eq_trans(Field 56 ltac:(lia))Nslot)ReadN)as ->.
destruct(returning_input_decl _ _ _ _ _ _ _ _ _ A1 E1)as(ptr&y&ReadP&A2&E2& ->).
lazymatch type of ReadP with eval ?st _=_=>pose proof(withdrawal_field_read st pl 48 rows ptr ltac:(apply Yat;[discriminate|exact Plm]) (eq_trans(Field 48 ltac:(lia))Rslot)ReadP)as ->end.
destruct(returning_input_decl _ _ _ _ _ _ _ _ _ A2 E2)as(i&x& [= <-] &A3&E3& ->).
lazymatch type of E3 with evaluate(_,?st)=_=>set(b:=st)in*end.
change(evaluate(Seq(While withdrawal_guard withdrawal_iteration)(Seq withdrawal_merge(panLang.Return(panLang.Const(n2w 0)))),b)=(Some(panSem.Return rv),x))in E3.
rewrite evaluate_eqn in E3;cbn[evaluate_body]in E3;rewrite fix_clock_evaluate in E3;destruct(evaluate(While withdrawal_guard withdrawal_iteration,b))as[[r|]en]eqn:Loop in E3.
{ pose proof(YfU(While withdrawal_guard withdrawal_iteration)eq_refl _ _ _ Loop)as Flow;injection E3 as -> <-;exact(False_rect _ Flow). }
rename E3 into Tail.
assert(BodyLoop:reached wb s(While withdrawal_guard withdrawal_iteration)b)by(eapply reached_child;[exact A3|apply seq_left_run]).
pose proof(reached_trans _ _ _ _ _ _ Site BodyLoop)as Here.
pose proof(YCq mid b _ _ _ _ eq_refl W)as Wb.
assert(Nlim:w2n n<=2^32)by(change(w2n mid_heap<=2952790016)in Hi;change(w2n n<=4294967296);rewrite Eq in Rend;lia).
assert(Nw:Ya b(strlit "nwd")(n2w(w2n n)))by(rewrite n2w_w2n;unfold b;repeat first[apply YaS|apply Yat;[discriminate|]]).
assert(Rw:Ya b(strlit "wd")rows)by(unfold b;apply Yat;[discriminate|apply YaS]).
destruct(YaG withdrawal_merge _ en x rv eq_refl Tail)as(fin&Merge&Done).
assert(Order:w2n(w_bs w)<=w2n bo)by(exact(Ye6w input ctxt s0 k out _ b bo arr idx w D Out Here Wb)).
assert(Src:sourceBase<=w2n bs)by(lia).
pose proof(reached_trans _ _ _ _ _ _ AtBody BodyLoop)as LocalLoop.
assert(Before:w2n cell+8<=w2n(w_bs w))by(rewrite<-Eq;exact CellBs).
assert(NibB:FLOOKUP(globals b)YaF=Some(ValWord nibu))by(rewrite(proj2(Yaf _ _(proj1 nibble_key_checked)Yh8 u _ _(proj1 Mu)ltac:(vm_compute;reflexivity)LocalLoop));exact Nu).
destruct(YeEF start s mid lower bs pl rows n bo arr hp directory parts records zones keybuf cell floor M Base Fresh U P Cut0 New Src Bs InputIndex Dir Views HeapFloor(proj2 FloorRange)BufName CellBs SkEnd BRegion CellRegion BufRegion SkRegion)as(tx&log&Start&J0&Align&ArrB&Fit&Group&Catalog).
pose proof Group as(h&old&fresh&_&_&_&_&_&_&Ts0&_).
pose proof W as(h0&aa&dd&ee&_&_&_&_&Jw&_&_&Tw&_).
rewrite Tw in Ts0;injection Ts0 as<-.
destruct journal_globals_fixed as[(_&Fixed)_].
assert(J1:FLOOKUP(globals mid)(strlit "journal")=Some(ValWord log))by(rewrite(Yao _ _ Fixed(_,s)(YN _ _(proj1 M)_ _ Fresh)(eq_refl:keeps_key(strlit "journal")YdE Qc4.fresh_tx_call=true)_ _ New);exact J0).
rewrite Jw in J1;injection J1 as<-.
rewrite Eq in Group,Catalog,SkEnd,Key.
assert(MidIndex:YF0 mid(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer keybuf)keybuf).
{ destruct Catalog as(top&more&rs&zs&_&_&I&_).
exact(Y8O mid(w_bs w)pl rows n bo arr(w_ts w) (w_log w) (BuilderKeyBuffer keybuf)keybuf more rs zs I). }
assert(Initial:Yg0a b bo arr idx w pl rows n keybuf cell directory floor).
{ apply(Y7a bo arr idx w pl rows n keybuf cell directory floor mid b eq_refl).
exact(conj(conj W(conj Group MidIndex))Catalog). }
pose proof W as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&LogEnd&OutEnd&ArrBeforeTx&_).
assert(LoopCut:lower<=clock en)by(change(lower<=clock x)in Cut;pose proof(evaluate_clock _ _ _ _ Tail);lia).
assert(Complete:Yg0a en bo arr idx w pl rows n keybuf cell directory floor).
{ exact(Yg0y bo arr idx w pl rows n keybuf cell directory floor ltac:(lia)Before Fit ltac:(lia)ltac:(lia)input ctxt s0 k out rows(w2n n)lower D Out Order Rlow ltac:(now rewrite<-Eq)Nlim U P b en 0 Here Initial Rw ltac:(unfold b;apply YaS)Nw ltac:(lia)Loop LoopCut). }
assert(MergeSite:reached wb s withdrawal_merge en)by(eapply reached_child;[eapply reached_child;[exact A3|apply seq_right_run;exact Loop]|apply seq_left_run]).
assert(ReturnSite:reached wb s(panLang.Return(panLang.Const(n2w 0)))fin)by(eapply reached_child;[eapply reached_child;[exact A3|apply seq_right_run;exact Loop]|apply seq_right_run;exact Merge]).
pose proof(reached_trans _ _ _ _ _ _ AtBody MergeSite)as CallerMerge.
assert(TimeFin:lower<=clock fin)by(change(lower<=clock x)in Cut;pose proof(evaluate_clock _ _ _ _ Done);lia).
assert(We:Yg0U suffix stop en bo arr idx w).
{ apply(Yg0l suffix stop input ctxt s0 k out bo arr idx w rows(w2n n)lower D Out Order Rlow ltac:(rewrite Eq in Rend;exact Rend)Nlim U P b en 0 Here(conj Wb Passive)Rw ltac:(unfold b;apply YaS)Nw ltac:(lia)Loop LoopCut). }
pose proof(proj2 We)as(_&_&_&Source&_).
destruct(Ye4r en w suffix stop Source)as(pins&Offsets&Pin).
assert(Nib0:FLOOKUP(globals en)YaF=Some(ValWord nibu))by(rewrite(proj2(Yaf _ _(proj1 nibble_key_checked)Yh8 u _ _(proj1 Mu)ltac:(vm_compute;reflexivity)CallerMerge));exact Nu).
pose proof CSp as Front0;pose proof Before as Before0;pose proof NibC as Nlo.
pose proof Complete as((Wen& (Gen&_)) &Cen).
assert(MergeKey:FLOOKUP(globals en)Ybm=Some(ValWord keybuf))by(rewrite(YeB7 s en _(YN _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Out Site))MergeSite);exact BufName).
pose proof Wen as(hpe&ae0&de0&ee0&He&Ale&Hie&SkE&JE&CapE&BsE&TsE&LoE&BLE&LBE&BAE&ATE&SpE&_&_&_&_&_&_&OutE&_&_&_&_&_&ApE&_).
assert(BoLo:88<=w2n bo)by lia.
assert(BoFl:w2n bo+88<=floor)by lia.
destruct(Yg1L input ctxt s0 k s en fin w pl rows n bo arr idx keybuf cell pins nibu lower directory floor D(reached_trans _ _ _ _ _ _ Out Site)MergeSite Wen MergeKey ArrB Align Fit Front0 Before0 Nib0 Nlo Offsets U P Merge TimeFin Gen Pin(Yg1F en(w_bs w)pl rows n bo arr(w_ts w)(w_log w)keybuf cell directory floor Cen BoLo BoFl)ltac:(lia)ltac:(lia))as(Gf&Cf&CellM&OutM).
assert(OutFm':forall a0,List.In a0[(bo+n2w 56)%w;(bo+n2w 64)%w] ->memory fin a0=memory en a0).
{ intros a0[<-|[<-|[]]];apply OutM;unfold YD;rewrite Yq by(pose proof(w2n_lt arr);lia);lia. }
destruct(Y2G en bo arr idx w Wen(YIt input ctxt s0 k s _ en D(reached_trans _ _ _ _ _ _ Out Site)MergeSite))as(KeyId&KeyLow&KeyEnd).
assert(Geo:system_builder_geometry en(w_bs w)(w_ts w)arr keybuf floor)by(constructor;[exact MergeKey|exact(conj KeyLow KeyEnd)|exact SkEnd|exact ArrB|exact Align|exact Fit|lia]).
assert(Journal:YE9 en bo arr idx).
{ rewrite KeyId in SkE,LoE,BLE,ApE.
destruct(YeFV en(w_bs w)pl rows n bo arr(w_ts w)(w_log w)keybuf hpe Gen He SpE ApE)as(tab&Rd).
exists hpe,(YE(w_bs w)),(w_log w),(w_bs w),tab.
exact(conj He(conj SkE(conj JE(conj CapE(conj LoE(conj BLE(conj LBE(conj BAE(conj OutE Rd))))))))). }
assert(Keys:forall key,List.In key[sk_key;strlit "journal";strlit "journal_cap";strlit "bal_key_buf"] ->FLOOKUP(globals fin)key=FLOOKUP(globals en)key).
{ intros key In;pose proof((proj1(forallb_forall _ _))merge_catalog_key_checks key ltac:(cbn[List.In]in*;tauto))as Ch.
apply Bool.andb_true_iff in Ch as[Closed Good];exact(Yao _ _ Closed(withdrawal_merge,en)(YN _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Out Site)MergeSite))Good _ _ Merge). }
assert(BoKey:FLOOKUP(globals fin)(strlit "bo")=FLOOKUP(globals en)(strlit "bo")).
{ pose proof((proj1(forallb_forall _ _))merge_catalog_key_checks(strlit "bo")ltac:(cbn[List.In];tauto))as Ch.
apply Bool.andb_true_iff in Ch as[Closed Good];exact(Yao _ _ Closed(withdrawal_merge,en)(YN _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Out Site)MergeSite))Good _ _ Merge). }
assert(OutF:YpS fin bo(w2n arr+128)[(56,arr);(64,idx)]).
{ pose proof Gf as(hpf&_&_&Hf&_&Limf&_&TxHf&_).
apply(Yg14 en fin bo arr idx OutE BoKey(proj1(evaluate_invariants _ _ _ _ Merge))OutFm').
exists hpf;split;[exact Hf|lia]. }
pose proof NibPl as NibU.
  assert(CellKeep:forall c,YbR u bo arr pl rows n bs c ->w2n YG<=w2n c ->w2n c+8<=w2n bs ->w2n nibu+64<=w2n c ->memory fin c=memory en c).
{ intros c Cc Sc Bc Nc.
pose proof(Yx6 u s bo arr pl rows n bs c Mu eq_refl Cc)as Cs.
destruct Cs as(_&_&Ix' &hp' &dir' &parts' &recs' &zones' &kb' &fl' &Dir' &Views' &HF' &FR' &BN' &SkE' &BR' &CR' &KR' &SR').
destruct(YeEF start s mid lower bs pl rows n bo arr hp' dir' parts' recs' zones' kb' c fl' M Base Fresh U P Cut0 New Src Bs Ix' Dir' Views' HF' (proj2 FR')BN' Bc SkE' BR' CR' KR' SR')as(tx' &log' &_&J0' &Al' &AB' &Fit' &Gr' &Cat').
pose proof Gr' as(h' &old' &fresh' &_&_&_&_&_&_&Ts0' &_).
rewrite Tw in Ts0';injection Ts0' as<-.
assert(J1':FLOOKUP(globals mid)(strlit "journal")=Some(ValWord log'))by(rewrite(Yao _ _ Fixed(_,s)(YN _ _(proj1 M)_ _ Fresh)(eq_refl:keeps_key(strlit "journal")YdE Qc4.fresh_tx_call=true)_ _ New);exact J0').
rewrite Jw in J1';injection J1' as<-.
rewrite Eq in Gr',Cat',SkE'.
assert(Bc':w2n c+8<=w2n(w_bs w))by(rewrite<-Eq;exact Bc).
assert(MI':YF0 mid(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer kb')kb').
{ destruct Cat' as(top&more&rs&zs&_&_&I&_).
exact(Y8O mid(w_bs w)pl rows n bo arr(w_ts w) (w_log w) (BuilderKeyBuffer kb')kb' more rs zs I). }
assert(In':Yg0a b bo arr idx w pl rows n kb' c dir' fl').
{ apply(Y7a bo arr idx w pl rows n kb' c dir' fl' mid b eq_refl).
exact(conj(conj W(conj Gr' MI'))Cat'). }
assert(Co':Yg0a en bo arr idx w pl rows n kb' c dir' fl').
{ exact(Yg0y bo arr idx w pl rows n kb' c dir' fl' ltac:(lia)Bc' Fit' ltac:(lia)ltac:(lia)input ctxt s0 k out rows(w2n n)lower D Out Order Rlow ltac:(now rewrite<-Eq)Nlim U P b en 0 Here In' Rw ltac:(unfold b;apply YaS)Nw ltac:(lia)Loop LoopCut). }
pose proof Co' as((Wen' & (Gen' &_)) &Cen').
assert(KB':FLOOKUP(globals en)Ybm=Some(ValWord kb'))by(rewrite(YeB7 s en _(YN _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Out Site))MergeSite);exact BN').
destruct(Yg12 input ctxt s0 k s en fin w pl rows n bo arr idx kb' c pins nibu lower dir' fl' D(reached_trans _ _ _ _ _ _ Out Site)MergeSite Wen' KB' AB' Al' Fit' Sc Bc' Nib0 Nc Offsets U P Merge TimeFin Gen' Pin Cen' ltac:(lia)ltac:(lia))as(_&_&Mc).
exact Mc. }
assert(Off48:w2n(pl+n2w 48)%w=w2n pl+48)by(apply Yq;pose proof(w2n_lt bs);lia).
assert(Off56:w2n(pl+n2w 56)%w=w2n pl+56)by(apply Yq;pose proof(w2n_lt bs);lia).
assert(EarlyM:forall a,Yf6 pl bo a ->memory fin a=memory en a).
{ intros a0[<-|[<-|[<-|[<-|[]]]]].
- apply CellKeep;[exact C48|rewrite Off48;lia|rewrite Off48;lia|rewrite Off48;lia].
- apply CellKeep;[exact C56|rewrite Off56;lia|rewrite Off56;lia|rewrite Off56;lia].
- apply OutFm';cbn[List.In];tauto.
- apply OutFm';cbn[List.In];tauto. }
assert(LoopW:forall c,c<=56 ->memory en(pl+n2w c)%w=memory b(pl+n2w c)%w).
{ intros c Hc.
assert(Off:w2n(pl+n2w c)%w=w2n pl+c)by(apply Yq;pose proof(w2n_lt bs);lia).
refine(Yg0m input ctxt s0 k out bo arr idx w rows(w2n n)lower(pl+n2w c)%w nibu D Out Order Rlow ltac:(rewrite Eq in Rend;exact Rend)Nlim U P ltac:(rewrite Off;lia)ltac:(rewrite Off,<-Eq;lia)ltac:(rewrite Off;rewrite KeyId in BLE;rewrite Eq in Plend;lia)ltac:(rewrite Off;lia)b en 0 Here Wb Rw ltac:(unfold b;apply YaS)Nw ltac:(lia)Loop LoopCut NibB). }
assert(BsKey:FLOOKUP(globals fin)(strlit "bs")=FLOOKUP(globals en)(strlit "bs")).
{ destruct merge_bs_check as[Closed Good];exact(Yao _ _ Closed(withdrawal_merge,en)(YN _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Out Site)MergeSite))Good _ _ Merge). }
assert(PayF:YeAg fin pl rows n(w_bs w)).
{ rewrite<-Eq;split;[rewrite BsKey,BsE,Eq;reflexivity|].
split;[exact Low|split;[exact Plend|split;[exact Rlow|split;[exact Rend|split]]]].
- unfold Yl;rewrite EarlyM by(unfold Yf6;cbn[List.In];tauto);rewrite LoopW by lia.
exact(eq_trans(Field 48 ltac:(lia))Rslot).
- unfold Yl;rewrite EarlyM by(unfold Yf6;cbn[List.In];tauto);rewrite LoopW by lia.
exact(eq_trans(Field 56 ltac:(lia))Nslot). }
pose proof(Yenf en fin(w_bs w)pl rows n bo arr(w_ts w)(w_log w)keybuf cell directory floor idx idx Geo Journal ltac:(rewrite SkE,KeyId;reflexivity)BsE JE Keys OutF PayF Gf Cf)as Pfin.
rewrite<-Eq in Pfin.
pose proof(YI _ _ _ _ Merge(YI _ _ _ _ Loop(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out Here))))as Mfin.
pose proof(Yx6 fin x bo arr pl rows n bs cell Mfin(Ykz _ _ _ _ Done)Pfin)as Px.
split;[apply(Yx6 x _ bo arr pl rows n bs cell(YI _ _ _ _ Done Mfin));[reflexivity|exact Px]|].
split.
2:{ change(memory(Yj x)cell=memory u cell);rewrite(Ykz _ _ _ _ Done).
change(memory fin cell=memory u cell);rewrite CellM.
assert(LoopCell:memory en cell=memory b cell).
{ apply(Yg0m input ctxt s0 k out bo arr idx w rows(w2n n)lower cell nibu D Out Order Rlow ltac:(rewrite Eq in Rend;exact Rend)Nlim U P CSp ltac:(now rewrite<-Eq)ltac:(rewrite KeyId in BLE;lia)NibC b en 0 Here Wb Rw ltac:(unfold b;apply YaS)Nw ltac:(lia)Loop LoopCut NibB). }
rewrite LoopCell;change(memory mid cell=memory s cell);apply Older;[assert(88<=w2n YG)by(vm_compute;discriminate)|assert(Bfit:w2n bs<=w2n base)by(rewrite Eq,Ts;lia)];lia. }
  assert(GE:Yl en bo 64=Word idx).
{ destruct OutE as(_&_&_&Fs);exact(proj2(proj2(Fs 64 idx(or_intror(or_introl eq_refl))))). }
assert(GU:Yl u bo 64=Word idx).
{ pose proof O as(_&_&_&_&_&_&_&_&_&_&_&_&_& (_&_&_&Fs) &_).
exact(proj2(proj2(Fs 64 idx(or_intror(or_introl eq_refl))))). }
assert(C64:YD bo 72(bo+n2w 64)%w)by(unfold YD;rewrite Yq by(pose proof(w2n_lt arr);lia);lia).
unfold Yl in GE,GU|-*.
change(memory(Yj x)(bo+n2w 64)%w=memory u(bo+n2w 64)%w).
rewrite(Ykz _ _ _ _ Done);change(memory fin(bo+n2w 64)%w=memory u(bo+n2w 64)%w).
rewrite(OutM _ C64),GE,GU;reflexivity.
Qed.
End Q0M.
Module QbPc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG Qai Qp1 Qcb QU1 QbP5 Q0M Qan Qc1 QaQ QJ QU QN QT.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Theorem Yg1N input ctxt s0 k u v lower bo arr pl rows n bs pivot nib assertion:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yh8 u ->evaluate(Yh8,u)=(None,v) ->lower<=clock v ->Ya u(strlit "pl")pl ->FLOOKUP(globals u)YaF=Some(ValWord nib) ->w2n YG<=w2n pl ->w2n nib+64<=w2n pl ->w2n bs<=w2n bo ->YbR u bo arr pl rows n bs pivot -> (forall cell,cells assertion cell ->w2n pl<=w2n cell) ->owned_below assertion bs ->holds assertion(memory u) ->holds assertion(memory v).
Proof.
intros D start U P At Run Cut Pl Nib Sponge Before End Cat Floor Limit H.
pose proof Cat as((_&_&PlBs&_) & (idx&h&key&log&hdr&tab&_&_&_&_&_&_&_&Gap&_) &_).
pose proof(Yg0E u bo arr pl rows n bs pivot ltac:(lia)Cat)as Slots.
apply(holds_local assertion(memory u) (memory v));[|exact H].
intros cell C;specialize(Floor cell C);specialize(Limit cell C).
assert(Word:YbR u bo arr pl rows n bs cell).
{ apply(YeZD u bo arr pl rows n bs pivot cell Cat); [assert(104<=w2n YG)by(vm_compute;discriminate);lia|lia]. }
exact(proj2(proj2(Yg1M input ctxt s0 k u v lower bo arr pl rows n bs cell nib D U P At Run Cut Pl ltac:(lia)Limit Nib ltac:(lia)Sponge Before(Slots _(or_intror(or_introl eq_refl))) (Slots _(or_intror(or_intror eq_refl)))Word))).
Qed.
Import QagF QV5 Qaa.
Theorem Yg1O input ctxt s0 k u v lower bo arr pl rows n bs pivot nib descriptors mark count:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yh8 u ->evaluate(Yh8,u)=(None,v) ->lower<=clock v ->Ya u(strlit "pl")pl ->FLOOKUP(globals u)YaF=Some(ValWord nib) ->w2n YG<=w2n pl ->w2n nib+64<=w2n pl ->w2n bs<=w2n bo ->YbR u bo arr pl rows n bs pivot -> (forall cell,cells(YdS7 descriptors mark count)cell ->memory v cell=memory u cell) ->holds(YdSA pl descriptors mark count)(memory u) ->holds(YdSA pl descriptors mark count)(memory v).
Proof.
intros D start U P At Run Cut Pl Nib Sponge Before End Cat Rows(Apart&Count&Values).
split;[exact Apart|split].
- apply(Yg1N input ctxt s0 k u v lower bo arr pl rows n bs pivot nib _ D U P At Run Cut Pl Nib Sponge Before End Cat);[| |exact Count].
all:intros a Eq;change(a=(pl+n2w 56)%w)in Eq;subst a;pose proof Cat as((_&_&PlBs&_) &_);rewrite Yq by(pose proof(w2n_lt bs);lia);lia.
- exact(holds_local(YdS7 descriptors mark count) (memory u) (memory v)Rows Values).
Qed.
End QbPc.
Module QbPd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qa6 Qbd QaW Qag QG QY QJ Qaf QN QT Qd4 QmA QnM Qc1 Qjp QkH.
Theorem Yg1P input ctxt s0 k sys p u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_withdrawals)sys ->reached(Yh guestFn_process_withdrawals)sys p u ->exists nib,FLOOKUP(globals u)YaF=Some(ValWord nib) /\FLOOKUP(globals(YcC start))YaF=Some(ValWord nib).
Proof.
intros D start Root Later;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct system_tail_dominance_checked as(Closed&Safe&_).
assert(Bad:YfA Yeg YcQm YP4(Yh guestFn_process_withdrawals)=false)by(vm_compute;reflexivity).
destruct(Yfu _ _ _ Closed _ _ _ _ C Safe Bad Root)as(q&st&K&Visit&From).
pose proof(Yc7 Yeg _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(Ycvj input ctxt s0 k st D Visit)as(bs&nib&B&P&Fit).
pose proof(reached_trans _ _ _ _ _ _ From Later)as Full;pose proof(YN _ _ C _ _ Visit)as Cs.
assert(Stable:keeps_key YaF YsS Yev=true)by(vm_compute;reflexivity).
exists nib;split;[rewrite(proj2(Yaf _ _(proj1 nibble_key_checked)_ _ _ _ Cs Stable Full));exact P|].
exact(eq_trans(eq_sym(Y3s input ctxt s0 k st D Visit))P).
Qed.
End QbPd.
Module QbPe.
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
Import QG QY QJ Qaf SiteTracker QaQ Qaq Qb8 Qak QN Qai Qp1 Qiv Qca QCJ QbPc QagF QV5 Qcb QT QeS Qyx QU QaI Qyo QbPd Qh0.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Lemma Yg1Q {F}(b s:state 64 F)site args:lreach YaM b site s ->YJ site(strlit "process_withdrawals")args ->site=Yh8.
Proof.
intros Path Call.
assert(Sites:List.filter(YNX(strlit "process_withdrawals"))(subs YaM)=[Yh8])by(vm_compute;reflexivity).
assert(In:List.In site(List.filter(YNX(strlit "process_withdrawals"))(subs YaM))).
{ apply filter_In;split;[exact(lreach_sub _ _ _ _ Path)|].
destruct site;cbn[YJ]in Call;try contradiction;destruct Call as[->_];apply bool_decide_spec;reflexivity. }
rewrite Sites in In;destruct In as[<-|[]];reflexivity.
Qed.
Lemma Yg1R {F}(s t:state 64 F)ret:evaluate(Yh guestFn_process_withdrawals,s)=(Some(panSem.Return ret),t) ->ret=ValWord(n2w 0).
Proof.
apply(YPp(fun e=>match e with panLang.Const w=>bool_decide(w=n2w 0)|_=>false end) (fun v=>v=ValWord(n2w 0))).
- intros e Check u v E;destruct e;try discriminate Check;apply bool_decide_spec in Check;subst;injection E;auto.
- vm_compute;reflexivity.
Qed.
Lemma Yg1S {F}(s t:state 64 F)args p ls rt rv:code s=Yi ->YJ Yh8(strlit "process_withdrawals")args ->QJ.entry_call s(strlit "process_withdrawals")args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return rv),t) ->evaluate(Yh8,s)=(None,set_locals(locals s)t).
Proof.
intros C[_ Args] (vs&A&L&T)E.
change([Var Local(strlit "pl")]=args)in Args;subst args.
assert(Fn:FLOOKUP Yi(strlit "process_withdrawals")=Some([(strlit "pl",One)],(Yh guestFn_process_withdrawals,One)))by(vm_compute;reflexivity).
pose proof L as S;unfold lookup_code in S;rewrite C,Fn in S;destruct(_&&_)%bool in S;[injection S as<- _<-|discriminate S].
pose proof(Yg1R _ _ _ E)as ->.
unfold Yh8;rewrite evaluate_eqn;cbn[evaluate_body];rewrite A,L.
apply N.eqb_neq in T;rewrite T,fix_clock_evaluate,E,bd_true by reflexivity;reflexivity.
Qed.
Theorem Yg1T input ctxt s0 k b site u args p ls rt ret v lower bo arr pl rows n bs pivot descriptors mark count:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YaM b ->lreach YaM b site u ->YJ site(strlit "process_withdrawals")args ->QJ.entry_call u(strlit "process_withdrawals")args p ls rt ->evaluate(p,set_locals ls(dec_clock u))=(Some(panSem.Return ret),v) ->lower<=clock v ->Ya b(strlit "pl")pl ->FLOOKUP(globals b)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals b)(strlit "bo")=Some(ValWord bo) ->YbR u bo arr pl rows n bs pivot -> (forall a,cells(YdS7 descriptors mark count)a ->memory v a=memory u a) ->holds(YdSA pl descriptors mark count)(memory u) ->holds(YdSA pl descriptors mark count)(memory v).
Proof.
intros D start U P At Path Here Entry Run Cut Pb Bs Bo Prior Writes Before.
assert(Pl:Ya u(strlit "pl")pl).
{ unfold Ya in*;rewrite(YjI(strlit "pl")YaM b site u ltac:(vm_compute;reflexivity)Path);exact Pb. }
pose proof(Yg1Q b u site args Path Here)as ->.
pose proof(reached_trans _ _ _ _ _ _ At(Y8 _ _ _ _ Path))as Visit.
pose proof(YN _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _ Visit)as C.
assert(BTime:lower<=clock b).
{ pose proof(Yas _ _ _ _(Y8 _ _ _ _ Path)).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock v<=clock u-1)in Le;lia. }
destruct(Ymg input ctxt s0 k b lower D U P BTime At)as(pl0&bs0&bo0&count0&Bs0&Order&Floor&Pl0&_&_&_&Bo0&End&_).
unfold Ya in Pl0,Pb;rewrite Pb in Pl0;injection Pl0 as<-.
rewrite Bs in Bs0;injection Bs0 as<-;rewrite Bo in Bo0;injection Bo0 as<-.
pose proof(YeF _ _ _ _ _ _ _ _ _ Visit Here Entry)as Inner.
pose proof Entry as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "process_withdrawals")=Some([(strlit "pl",One)],(Yh guestFn_process_withdrawals,One)))by(vm_compute;reflexivity).
pose proof(Yal u _ _ _ _ _ _ _ _ C Fn Look)as ->.
set(en:=set_locals ls(dec_clock u))in Inner.
destruct(Yg1P input ctxt s0 k en _ en D Inner(reached_root _ _))as(nib&Nu&Ns).
pose proof(Order nib Ns)as NibEnd.
exact(Yg1O input ctxt s0 k u(set_locals(locals u)v)lower bo arr pl rows n bs pivot nib descriptors mark count D U P Visit(Yg1S u v args _ ls rt ret C Here Entry Run)Cut Pl Nu Floor NibEnd End Prior Writes Before).
Qed.
Import QdG.
Theorem Yg1U input ctxt s0 k b bo bs pl descriptors mark count allow:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->reached QG.entry_call start YaM b ->Ya b(strlit "pl")pl ->FLOOKUP(globals b)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals b)(strlit "bo")=Some(ValWord bo) -> (forall u args p ls rt ret v,lreach YaM b Yh8 u ->YJ Yh8(strlit "process_withdrawals")args ->QJ.entry_call u(strlit "process_withdrawals")args p ls rt ->evaluate(p,set_locals ls(dec_clock u))=(Some(panSem.Return ret),v) ->exists arr rows n pivot,YbR u bo arr pl rows n bs pivot/\ (forall a,cells(YdS7 descriptors mark count)a ->memory v a=memory u a)) ->let P:=fun u=>holds(YdSA pl descriptors mark count)(memory u)in YlE YaM b P(fun f=>allow f&&negb(bool_decide(f=strlit "process_withdrawals"))) ->YlE YaM b P allow.
Proof.
intros D start U P At Pl Bs Bo Rows Inv Others site u f args p ls rt Path Here Allowed Entry v ret Run Held.
destruct(bool_decide(f=strlit "process_withdrawals"))eqn:Kind.
- apply bool_decide_spec in Kind;subst f.
pose proof(Yg1Q b u site args Path Here)as ->.
destruct(Rows _ _ _ _ _ _ _ Path Here Entry Run)as(arr&rows&n&pivot&Prior&Words).
exact(Yg1T input ctxt s0 k b Yh8 u args p ls rt ret v 0 bo arr pl rows n bs pivot descriptors mark count D U P At Path Here Entry Run(N.le_0_l _)Pl Bs Bo Prior Words Held).
- refine(Others site u f args p ls rt Path Here _ Entry v ret Run Held).
cbn beta. now rewrite Allowed,Kind.
Qed.
End QbPe.
Module QbPf.
Import SiteTracker.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qad Qae QN QT QQ Qac QG QJ.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import extra.
Import QbY QaX Qafr Qag0 QG Qb6 Qae Qaf Qg1 Qhp QY Qah Qaw Qep QaSC Qafq.
Import SourceSemantics.
Import Qag8 QagA Qag QaM QeA QaZI QaE QaX QeT QcA Qaj Qafe Qafy Qdb.
Lemma Yg1V input ctxt s0 k h:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yy7 h ->exists log hp,FLOOKUP(globals h)(strlit "journal")=Some(ValWord log) /\Yn h hp/\ w2n log+YP<=w2n hp<=w2n Yy.
Proof.
intros D start Site.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct header_scan_checked as(U&Check&Read).
destruct(YeX _ _ _ _ _ _ U(proj1 M)Site)as(st&Origin&Route).
pose proof(YN _ _(proj1 M)_ _ Origin)as C.
destruct(Yyj start st M(Yaa _ _ _ D)Origin)as(buf&log&hp& (Sk&J&Cap&H) &_&Fit).
destruct(YfS _ _ _ _ _(YtS _ _ _ _ _ _ _ U Check C Route))as(t&Run&Mg).
pose proof(YgH _(@Yh3 _)_ Read _ _ _ C Run)as Same.
assert(G:globals h=globals st)by(rewrite<-(f_equal snd Mg:globals t=globals h);exact(f_equal snd Same)).
exists log,hp;unfold Yn;rewrite G;auto.
Qed.
Theorem Yg1W input ctxt s0 k en fin ret rows descriptors:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YgG en ->evaluate(YgG,en)=(Some(panSem.Return ret),fin) ->reached YgG en YOs rows ->FLOOKUP(globals rows)Y0A=Some(ValWord descriptors) ->exists log,FLOOKUP(globals fin)(strlit "journal")=Some(ValWord log) /\w2n log+YP<=w2n descriptors.
Proof.
intros D start At Run Hit Array.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(YdQx start en(proj1 M)At)as(h&bindings&rt&To&Act&Eq);subst en.
destruct(Yg1V input ctxt s0 k h D To)as(log&hp&J&H&Fit).
destruct(YdRQ true _ fin rows hp ret(path_mapped _ _ _ _ M At)H(proj2 Fit)Run Hit)as(dst&arr&R&W&Hd&Up&_);change(FLOOKUP(globals rows)Y0A=Some(ValWord arr))in W.
rewrite Array in W;injection W as<-.
exists log;split;[|lia].
rewrite(Yao _ _(proj2(proj1 journal_globals_fixed))(YgG,_) (YN _ _(proj1 M)_ _ At)eq_refl _ _ Run);exact J.
Qed.
Theorem Yg1X input ctxt s0 k block site caller descriptors:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yhl start ->reached QG.entry_call start Yjs block ->lreach Yjs block site caller ->FLOOKUP(globals caller)Y0A=Some(ValWord descriptors) ->exists log,w2n log+YP<=w2n descriptors/\ forall p s,reached Yjs block p s ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log).
Proof.
intros D start Sites At Path Published.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(YdRw start block M At)as(before&A&Edge).
destruct(YdRq start before(proj1 M)A)as(h&en&ret&fin&H&En&Whole&Resume&To&_).
set(resumed:=set_var(strlit "hdr")ret(set_locals(locals h)fin))in*.
pose proof(reached_child _ _ _ _ _ _ To Edge)as Visit.
destruct(YdRU input ctxt s0 k en fin ret D Sites En Whole)as(rows&arr&n&hdr&mark&Hit&Addr&_).
pose proof(YdRG en rows caller h fin ret site(YN _ _(proj1 M)_ _ En)Hit Whole(reached_trans _ _ _ _ _ _ Visit(Y8 _ _ _ _ Path)))as Same.
rewrite Same,Addr in Published;injection Published as<-.
destruct(Yg1W input ctxt s0 k en fin ret rows arr D En Whole Hit Addr)as(log&Log&Bound).
exists log;split;[exact Bound|];intros p s Step.
rewrite(proj2(Yaf _ _(proj2(proj1 journal_globals_fixed))constructor_tail resumed p s(YN _ _(proj1 M)_ _ Resume)eq_refl(reached_trans _ _ _ _ _ _ Visit Step))).
exact Log.
Qed.
End QbPf.
Module QbPg.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qab Qat.
Open Scope N_scope.
Import Qa9 Qau.
  Definition Yg1Y(row:table_instance)(a:word 64):Prop:=exists b n,YV row b n/\YD b n a.
End QbPg.
Module QbPh.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaL Qab Qad QaJ QxQ Qat.
Open Scope N_scope.
Import Qao6 Qpl QcU Qae QZ QlN Qfu Qa9 QaoK Qgy QbPg.
Definition Yg1Z(ws:word 64) (hi:N) (bs a:word 64):Prop:=a=ws \/ (hi<=w2n a/\w2n a+8<=w2n ws) \/a=(bs+n2w 32)%w \/a=(bs+n2w 72)%w.
Theorem Yg1a {F}(start s t:state 64 F)old next ws lo hi bs storage after index:Yn t next ->w2n old<=w2n next<=w2n Yy ->Y65 start s old ws lo hi bs storage ->Ydsi s ->Yo after=Yo storage ->Ybl t next after ->Yaw after=20 ->Yan s bs 72(Yo index) ->YaT t next index ->Yaw index=20 ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") -> (forall a,Yg1Z ws hi bs a ->memory t a=memory s a) ->YjA start t.
Proof.
intros Hp(Grow&Max)Layout Order Addr Ready Size IndexSlot Index Width D Byte W B Keep.
destruct Layout as(_&Floor&Room&Hi&Fit&Ws&Registry&Bs&BsFit&_&S&_&_&Low).
assert(Equal:forall off,off=32 \/off=72 ->memory t(bs+n2w off)%w=memory s(bs+n2w off)%w).
{ intros off[->| ->];apply Keep;unfold Yg1Z;auto. }
assert(Field:forall off tab,off=32 \/off=72 ->Yan s bs off tab ->Yan t bs off tab).
{ intros off tab O(Dom&V);split;[now rewrite D|unfold Yl;now rewrite Equal]. }
split.
- exists next,ws,lo,hi,bs,after;split;[exact Hp|]. unfold Y65.
split;[exact Max|split;[exact Floor|split;[exact Room|split;[exact Hi|split;[lia|]]]]].
split;[now rewrite W|split;[apply(YGK start s t ws lo hi Registry D Byte);[apply Keep;left;reflexivity|intros a L U;apply Keep;right;left;auto]|]].
split;[now rewrite B|split;[lia|split]].
+exists next,index;exact(conj Hp(conj(Field 72 _(or_intror eq_refl)IndexSlot)(conj Index Width))).
+split;[rewrite Addr;exact(Field 32 _(or_introl eq_refl)S)|split;[exact Ready|split;[exact Size|now rewrite Addr]]].
- apply(Ydsm s t W B);[|exact Order].
intros base off tab K Off(Dom&V);rewrite Bs in K;injection K as<-.
split;[now rewrite<-D|unfold Yl in*;rewrite Equal in V by exact Off;exact V].
Qed.
Theorem Yg1b {F}(start s t:state 64 F)old next ws lo hi bs storage index:Yn t next ->w2n old<=w2n next<=w2n Yy ->Y65 start s old ws lo hi bs storage ->Ydsi s ->Yan s bs 72(Yo index) ->YaT s old index ->Yaw index=20 ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") -> (forall a,Yg1Z ws hi bs a \/Yg1Y storage a \/Yg1Y index a ->memory t a=memory s a) ->YjA start t.
Proof.
intros Hp Range Layout Order Slot Index Width D Byte W B Keep.
pose proof Layout as(_&_&_&_&_&_&_&_&_&_&_&Ready&Size&_).
apply(Yg1a start s t old next ws lo hi bs storage storage index Hp Range Layout Order eq_refl);try assumption.
- destruct Ready as(Base&Wd&Wide&Content);split;[exact Base|split;[exact Wd|split;[exact Wide|]]].
apply(Ymt s t old next _ _ _(table_lanes storage)_ Content(proj1 Range)Wd eq_refl D Byte).
intros b n a Seg Cell;apply Keep;right;left;exists b,n;auto.
- apply(YrR t old next index(proj1 Range));apply(Yfc s t old index Index D Byte).
intros b n a Seg Cell;apply Keep;right;right;exists b,n;auto.
- intros;apply Keep;auto.
Qed.
End QbPh.
Module QbPi.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaL Qab Qad QaJ Qgo Qat.
Open Scope N_scope.
Import Qao6 QZ Qa9 Qgy QaT QbPh Qbi Qbm Qcx Qae.
Definition Yg1c {F}(s:state 64 F)hp bs:=exists x,Yan s bs 32(Yo x) /\Yaw x=20/\Ybl s hp x.
Lemma Yg1d {F}(s:state 64 F)hp bs old:List.Forall2(YaU s bs)(block_rows++[YaL])old -> (forall x,List.In x old ->Ybl s hp x) ->Yg1c s hp bs.
Proof.
intros R Items.
assert(Pick:forall kinds xs,List.Forall2(YaU s bs)kinds xs ->List.In(Build_record_table 32 20 24 32)kinds ->exists x,List.In x xs/\Yan s bs 32(Yo x) /\Yaw x=20).
{ intros kinds xs Rep;induction Rep as[|r x rs ys Rep Rest IH];[contradiction|].
intros[Eq|In];[subst r;exists x;split;[now left|exact(conj(proj1 Rep)(proj1(proj2 Rep)))]|].
destruct(IH In)as(z&Zin&Row);exists z;split;[now right|exact Row]. }
destruct(Pick _ _ R ltac:(cbn[block_rows List.app List.In];tauto))as(x&In&Slot&Width).
exists x;exact(conj Slot(conj Width(Items _ In))).
Qed.
Theorem Yg1e {F}(t:state 64 F)next bs pl rows n bo arr tx log builder:Yn t next ->Ya6 t bs pl rows n bo arr tx log builder ->Yg1c t next bs.
Proof.
intros Hp(hp&oldrows&fresh&Ptr&Al&Lim&BsRange&TxRange&Bs&Tx&Reps&_&_&Group&_).
unfold Yn in Hp,Ptr;rewrite Hp in Ptr;injection Ptr as<-.
apply(Yg1d t next bs oldrows Reps);intros x H.
destruct(Y8M t next _ _ Group)as(Items&_);exact(proj1(Items x ltac:(apply in_or_app;now left))).
Qed.
Theorem Yg1f {F}(start s t:state 64 F)old next ws lo hi bs storage:Yn t next ->w2n old<=w2n next<=w2n Yy ->Y65 start s old ws lo hi bs storage ->Ydsi s ->Yg1c t next bs ->YcB t bs ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") -> (forall a,Yg1Z ws hi bs a ->memory t a=memory s a) ->YjA start t.
Proof.
intros Hp Grow Layout Order(x&Slot&Width&Ready) (ht&index&Ht&Idx&Link&IdxSize)D Byte W B Keep.
unfold Yn in Hp,Ht;rewrite Hp in Ht;injection Ht as<-.
assert(Back:forall off tab,(off=32 \/off=72) ->Yan t bs off tab ->Yan s bs off tab).
{ intros off tab O(Dom&V);split;[now rewrite<-D|unfold Yl in*;rewrite Keep in V;[exact V|unfold Yg1Z;destruct O as[->| ->];auto]]. }
pose proof Layout as(_&_&_&_&_&_&_&_&_&_& (_&Field) &_).
destruct(Back 32 _(or_introl eq_refl)Slot)as(_&New);rewrite Field in New;injection New as Eq.
exact(Yg1a start s t old next ws lo hi bs storage x index Hp Grow Layout Order(eq_sym Eq)Ready Width(Back 72 _(or_intror eq_refl)Idx)Link IdxSize D Byte W B Keep).
Qed.
End QbPi.
Module QbPj.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaL Qab QaJ Qat.
Open Scope N_scope.
Import Qpl Qfu Qa9 Qau Qaa Qgy QbPg QaT QbPh Qbm Qcq Qcx Qae.
Import alignment.
Import QT Qhl Qaa Qau Qa9.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qa0 QbO Qc2 QbE QcF Qaz Qbe.
Theorem Yg1g {F}(start s t:state 64 F)bs pl rows n bo arr tx log builder(buf:word 64) (size:N):YdP(YbE bs pl rows n log bo arr builder tx)tx buf 64 ->size<=64 ->Ya6 s bs pl rows n bo arr tx log builder ->w2n bs+80<=w2n buf ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->Yeh s t(w2n buf)size ->YjA start s ->YjA start t.
Proof.
intros Scratch Size(hp&old&fresh&H&Al&Limit&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Group&Bounds)Low Gl D Byte W((prev&ws&lo&hi&base&storage&Old&Layout) &Order).
pose proof Layout as(_&_&Floor&Hi&_&Ws&_&B&_& (top&index&Ptr&Ix&Link&IdxSize) &St&Ready&_).
rewrite Bs in B;injection B as<-. unfold Yn in Ptr,H,Old;rewrite H in Ptr,Old;injection Ptr as<-;injection Old as<-.
destruct(Order _ _ _ Ws Bs St)as(Early&_).
assert(OldMember:forall spec peer,List.In spec(block_rows++[YaL]) ->Yan s bs(record_offset spec)(Yo peer) ->Ybl s hp peer ->List.In peer old).
{ intros spec peer I(_&S)P;destruct(Ybv s bs _ _ spec Block I)as(before&p&after&E& ((_&S') &_)).
assert(InP:List.In p old)by(rewrite E;apply in_or_app;right;now left).
destruct(Y8M s hp _ _ Group)as(Items&_).
assert(Eq:peer=p)by(apply(Yba s hp hp peer p P(proj1(Items p ltac:(apply in_or_app;now left))));congruence).
now rewrite Eq. }
assert(StIn:List.In storage old)by(apply(OldMember(Build_record_table 32 20 24 32)storage);[cbn[block_rows List.app List.In];tauto|exact St|exact Ready]).
assert(IxIn:List.In index old)by(apply(OldMember YaL index);[apply in_or_app;right;now left|exact Ix|exact(proj1 Link)]).
assert(Next:Yn t hp)by(unfold Yn;now rewrite Gl).
apply(Yg1b start s t hp hp ws lo hi bs storage index Next ltac:(lia)Layout Order Ix Link IdxSize D Byte);try now rewrite Gl.
intros addr[Control|Rows].
- apply W;left;destruct Control as[->|[(L&U)|[->| ->]]];try rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- assert(Away:forall item,List.In item old ->Yg1Y item addr ->memory t addr=memory s addr).
{ intros item In(b&len&Seg&C);assert(All:List.In item(old++fresh))by(apply in_or_app;auto).
pose proof(proj2(proj1 Group item All)buf 64 b len Scratch Seg)as Apart.
unfold YU in Apart;unfold YD in C;apply W;lia. }
destruct Rows as[StWord|IxWord];[exact(Away storage StIn StWord)|exact(Away index IxIn IxWord)].
Qed.
End QbPj.
Module QbPk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qas QDG Qat Qa9 Qaa QbO Qa0 Qdq QaT Qbm Qcx QQ QJ Qab QU QT QpZ.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import alignment.
Import Qas8 Q3o ProtectedGlobal QM4 QaQ.
Import QbPj Qgy.
Theorem Yg1h {F}(start s t:state 64 F)p buf bs pl rows n bo arr tx log:YvZ p ->mapped s ->Ya s(strlit "kb")buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->Ya6 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->evaluate(p,s)=(None,t) ->YjA start s ->YjA start t.
Proof.
intros Piece M K Low Hi Group Run.
destruct(YKo s t buf p Piece(proj1 M)K ltac:(pose proof(w2n_lt tx);lia)Run)as(_&Around).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
apply(Yg1g start s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)buf 64);try assumption;try lia.
- left;unfold YbE;cbn[builder_base YqB];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia].
- apply fmap_ext;intro k;refine(ProtectedGlobal.globals_check_sound k _(Yuj k 5)p _ s t _(proj1 M)Run).
destruct Piece as[->|[->| ->]];reflexivity.
Qed.
End QbPk.
Module QbPl.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaL Qab Qan QaJ Qat.
Open Scope N_scope.
Import Qpl QZ QU Qfu Qa9 Qau Qaa Qgy QaT QbPh Qbm Qcq Qcx Qae.
Import alignment.
Import QT QQ Qhl Qaa QU Qau Qag Qo3 QgP Qa9.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QcH Qa0 QbO Qc2 QhP QbE QcF.
Theorem Yg1i {F}(start s t:state 64 F)bs pl rows n bo arr tx log builder row tab key value ret:let owns:=YdP(YbE bs pl rows n log bo arr builder tx)tx in Ya6 s bs pl rows n bo arr tx log builder ->List.In row tx_rows ->Yl s tx(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->w2n key+record_key_size row<=dimword 64 -> (forall a,YcI key(record_key_size row)a ->exists b len,owns b len/\YD b len a) ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->YjA start s ->YjA start t.
Proof.
intros owns(hp&old&fresh&H&Al&Limit&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Group&Bounds)Member Slot M T K V Fit Query Run((prev&ws&lo&hi&base&storage&Old&Layout) &Order).
pose proof Layout as(_&_&Floor&Hi&_&Ws&_&B&_& (top&index&Ptr&Ix&Link&IdxSize) &St&Ready&_).
rewrite Bs in B;injection B as<-. unfold Yn in Ptr,H,Old;rewrite H in Ptr,Old;injection Ptr as<-;injection Old as<-.
destruct(Order _ _ _ Ws Bs St)as(Early&_).
assert(OldMember:forall spec peer,List.In spec(block_rows++[YaL]) ->Yan s bs(record_offset spec)(Yo peer) ->Ybl s hp peer ->List.In peer old).
{ intros spec peer I(_&S)P;destruct(Ybv s bs _ _ spec Block I)as(before&p&after&E& ((_&S') &_)).
assert(InP:List.In p old)by(rewrite E;apply in_or_app;right;now left).
destruct(Y8M s hp _ _ Group)as(Items&_).
assert(Eq:peer=p)by(apply(Yba s hp hp peer p P(proj1(Items p ltac:(apply in_or_app;now left))));congruence).
now rewrite Eq. }
assert(StIn:List.In storage old)by(apply(OldMember(Build_record_table 32 20 24 32)storage);[cbn[block_rows List.app List.In];tauto|exact St|exact Ready]).
assert(IxIn:List.In index old)by(apply(OldMember YaL index);[apply in_or_app;right;now left|exact Ix|exact(proj1 Link)]).
destruct(Ybv s tx _ _ row Tx Member)as(pre&item&post& -> & ((_&Field) &Size&_)).
rewrite Slot in Field;injection Field as Addr.
rewrite app_assoc in Group,Unique.
destruct(Ycy7 s t hp owns(old++pre)item post key value ret Group Unique Bounds ltac:(rewrite Size;intros a Q;destruct(Query a Q)as(b&len&O&C);exists b,len;split;[left;exact O|exact C])ltac:(rewrite Size;exact Fit)H Al Limit M ltac:(rewrite<-Addr;exact T)K V Run)as(stop&a&P&Align&Span&Kept&Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
apply(Yg1b start s t hp stop ws lo hi bs storage index P Span Layout Order Ix Link IdxSize D Byte).
- exact(Yao _ _(proj1 decoder_keeps_ws) (setter,s)(proj1 M)eq_refl _ _ Run).
- exact(Yao _ _(proj1 block_pointer_after_init) (setter,s)(proj1 M)eq_refl _ _ Run).
- intros addr[Control|Rows].
+apply(Keep(n2w 88)(w2n bs+80-88)addr);[left;left;unfold YbE;right;right;right;right;right;auto|].
unfold YD;change(w2n(n2w 88:word 64))with 88;change(w2n YG)with 2701132496 in Floor.
destruct Control as[->|[(L&U)|[->| ->]]];try rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+destruct Rows as[(b&len&S&C)|(b&len&S&C)];apply(Keep b len addr);try exact C;right; [exists storage|exists index];split;try exact S;apply in_or_app;left;apply in_or_app;now left.
Qed.
End QbPl.
Module QbPm.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qab Qat.
Open Scope N_scope.
Import Qpl QZ QU Qfu Qa9 QaoK Qgy QaT Qbm Qcq Qcx.
Import alignment.
Import QT QQ Qhl QU Qa9.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qa0 QbE QeO QbPl.
Theorem Yg1j {F}(start s t:state 64 F)bs pl rows n bo arr tx log builder key:Ya6 s bs pl rows n bo arr tx log builder ->mapped s ->96<=w2n key ->w2n key+20<=w2n bs ->Ya s(strlit "addr")key ->evaluate(Yep 8 "addr",s)=(None,t) ->YjA start s ->YjA start t.
Proof.
intros Active M Low High Arg Run Own;pose proof Active as(hp&old&fresh&Ptr&Al&Lim&Room&_&_&Ts&_&Tx&_).
set(spec:=Build_record_table 8 20 24 32).
assert(Member:List.In spec tx_rows)by(left;reflexivity).
destruct(Ybv s tx _ _ spec Tx Member)as(pre&item&post&_& (Slot&_)).
destruct(Ymj s t 8 "addr" tx(Yo item)key(proj1 M)Ts Slot Arg Run)as(en&fin&ret&T&K&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Ge:Ya6 en bs pl rows n bo arr tx log builder)by(change(Ya6(Yj en)bs pl rows n bo arr tx log builder);rewrite Entry;exact Active).
assert(Se:Yl en tx(record_offset spec)=Word(Yo item))by(change(Yl(Yj en)tx(record_offset spec)=Word(Yo item));rewrite Entry;exact(proj2 Slot)).
assert(Bound:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
apply(Yu3 start fin t Exit).
exact(Yg1i start en fin bs pl rows n bo arr tx log builder spec(Yo item)key(n2w 1)ret Ge Member Se Me T K V ltac:(change(w2n key+20<=dimword 64);lia) (Yzg bs pl rows n log bo arr builder tx key 20 Low High Bound)Body(Yu3 start s en Entry Own)).
Qed.
End QbPm.
Module QbPn.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaL Qab Qad Qan Qgo Qat.
Open Scope N_scope.
Import Qpl QcU QZ QU QlN Qfu Qa9 Qau Qaa Qgy QaT QbPh Qbm Qcq Qae.
Import alignment.
Import QsA QlN QT QbPi Qy6 QadL QQ Qhl Qaa QU Qau Qag Qo3 QgP Qa9.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Theorem Yg1k {F}(start s t:state 64 F)bs hp item key value ret:FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->aligned 3 hp ->w2n hp<=w2n Yy -> (forall stop,Yn t stop ->Yg1c t stop bs) ->Yn s hp ->Yan s bs 72(Yo item) ->YaT s hp item ->Yaw item=20 ->YMH(Yo item)(array_order(table_arrays_at item))(Yde(table_arrays_at item))key hp(Yaw item) ->mapped s ->Ya s(strlit "t")(Yo item) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->YjA start s ->YjA start t.
Proof.
intros Bs Al Lim Storage H Slot R Size Rel M T K V Run((old&ws&lo&hi&base&storage&Old&Layout) &Order).
pose proof Layout as(_&_&Floor&Hi&_&Ws&_&B&BsFit&_&St&_).
rewrite Bs in B;injection B as<-.
unfold Yn in H,Old;rewrite H in Old;injection Old as<-.
destruct(Order _ _ _ Ws Bs St)as(Early&_&Above);specialize(Above _ Slot).
destruct(YqA s t hp ret M H Al Lim Run)as(_&stop&Ptr&_&Grow).
assert(After:exists target,Yo target=Yo item/\Yaw target=Yaw item/\YaT t stop target).
{ destruct(YdF1 s t hp item key(Word value)ret R H Al Lim Rel M T K V Run)as[Same|(ns&ord&ht&Ht&_&Moved)].
- exists item;split;[reflexivity|split;[reflexivity|exact(YrR t hp stop item(proj1 Grow)Same)]].
- unfold Yn in Ht,Ptr;rewrite Ptr in Ht;injection Ht as<-.
lazymatch type of Moved with YaT _ _ ?r=>exists r;exact(conj eq_refl(conj eq_refl Moved))end. }
destruct After as(target&Addr&Width&Done).
pose proof(proj1 R)as(_&_&_&_&_&_&_&End&pos&idx&live&slots&Lay&_).
destruct(YdF0 s _ hp _ _ _ pos _ key _ _ Lay End Al Lim Rel)as(Sep&Fit).
pose proof(YdBf s t hp item key value ret R H Lim Sep Fit M T K V Run)as Cells.
assert(Control:forall a,Yg1Z ws hi bs a ->memory t a=memory s a).
{ intros a A;apply(Cells(n2w 88)(w2n bs+80-88)a).
- right;change(w2n(n2w 88:word 64))with 88;change(w2n YG)with 2701132496 in Floor;lia.
- destruct Lay as((NL&NE&_) &KL&KE&_);unfold YoY,YU;change(w2n(n2w 88:word 64))with 88;repeat split;left;lia.
- unfold YD;change(w2n(n2w 88:word 64))with 88;change(w2n YG)with 2701132496 in Floor.
destruct A as[->|[(L&U)|[->| ->]]];try rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
assert(Linked:YcB t bs).
{ exists stop,target;split;[exact Ptr|split;[rewrite Addr;destruct Slot as(Dom&S);split;[now rewrite D|unfold Yl;rewrite Control;[exact S|unfold Yg1Z;auto]]|exact(conj Done(eq_trans Width Size))]]. }
apply(Yg1f start s t hp stop ws lo hi bs storage Ptr Grow Layout Order(Storage stop Ptr)Linked D Byte);[| |exact Control].
- exact(Yao _ _(proj1 decoder_keeps_ws) (setter,s)(proj1 M)eq_refl _ _ Run).
- exact(Yao _ _(proj1 block_pointer_after_init) (setter,s)(proj1 M)eq_refl _ _ Run).
Qed.
End QbPn.
Module QbPo.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaL Qab Qat.
Open Scope N_scope.
Import Qpl QcU QU Qfu Qa9 QaoK Qgy QaT Qbm Qcq Qcx Qae.
Import alignment.
Import QT QbPi QQ Qhl QU Qa9.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qwo Qrz QbPn Qpl.
Local Abbreviation mark:= (Yh guestFn_record_pre_state_read).
Theorem Yg1l {F}(start s t:state 64 F)bs pl rows n bo arr tx log builder key ret:Ya6 s bs pl rows n bo arr tx log builder ->mapped s ->96<=w2n key ->w2n key+20<=w2n bs ->Ya s(strlit "addr")key ->evaluate(mark,s)=(Some(panSem.Return ret),t) ->YjA start s ->YjA start t.
Proof.
intros Active M Low High Arg Run Own;pose proof Active as(hp&_&_&H&Al&Lim&_&_&Bs&_).
pose proof Own as((h&ws&lo&hi&base&storage&_&_&_&_&_&_&Ws&_&B&_& (top&item&Ptr&Slot&Row&Size) &St&_) &Order).
rewrite Bs in B;injection B as<-. unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
destruct(Order _ _ _ Ws Bs St)as(_&_&Before);specialize(Before _ Slot).
destruct(Yp7 s t bs(Yo item)ret(proj1 M)Bs Slot Run)as(en&fin&rv&k&Entry&Exit&Input&T&K&V&Body).
unfold Ya in Input,Arg;rewrite Arg in Input;injection Input as<-.
destruct(Yd40 s t bs pl rows n bo arr tx log builder key ret M Active Low High Arg Run)as(After&_).
apply(Yu3 start fin t Exit).
assert(Bg:FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs))by(change(FLOOKUP(globals(Yj en))(strlit "bs")=Some(ValWord bs));rewrite Entry;exact Bs).
assert(Pe:Yn en hp)by(change(Yn(Yj en)hp);rewrite Entry;exact H).
assert(Se:Yan en bs 72(Yo item))by(change(Yan(Yj en)bs 72(Yo item));rewrite Entry;exact Slot).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
apply(Yg1k start en fin bs hp item key(n2w 1)rv Bg Al Lim);try assumption.
- intros stop P;apply(Yg1e fin stop bs pl rows n bo arr tx log builder P).
change(Ya6(Yj fin)bs pl rows n bo arr tx log builder);rewrite<-Exit;exact After.
- exact(YiZ s en hp item Entry Row).
- left;left;rewrite Size;lia.
- exact(Yu3 start s en Entry Own).
Qed.
End QbPo.
Module QbPp.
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
Import QN QT QaQ QiF Qef.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qnj.
Import Qha QgV Qkl Qkb Qab.
Import alignment.
Import QiP.
Import QmI Qok.
Import Qpi Qpj.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QoC Qek Qp4 Qkk QZ4 QZI Q43.
Import Qnl Qde.
Import QpZ QeO.
Definition local_tail(p:prog 64):=match p with DecCall _ _ _ _ q=>q|_=>Skip end.
Import Qq9.
Local Abbreviation optional_tail:=(Yoe(Yh guestFn_get_account_optional)).
Local Abbreviation pre:=(Yh guestFn_get_pre_state_account_optional).
Definition block_lookup_tail:=Yoe pre.
Definition after_block_read:=match block_lookup_tail with DecCall _ _ _ _(Seq _(Seq _ tail))=>tail|_=>Skip end.
Local Abbreviation record_call:=(Call(Some(None,None))(strlit "record_pre_state_read")[Var Local(strlit "addr")]:prog 64).
Import Qc7 QaRV.
Local Abbreviation opttail:=(Yoe(Yh guestFn_get_account_optional)).
End QbPp.
Module QbPq.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qab Qat.
Open Scope N_scope.
Import Qpl QU Qfu Qa9 QaoK Qgy QaT Qbm Qcq Qcx.
Import alignment.
Import QT QQ Qhl QU Qa9.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qa0 QeO QbPl QaU QNt Qwo QbPm QbPo Qkt QHD Qc7 QbPp QaB QJ QaY.
Local Abbreviation opt:= (Yh guestFn_get_account_optional).
Theorem Yg1m {F}(start s t:state 64 F)bs pl rows n bo arr tx log builder addr rv:let group:=fun u=>Ya6 u bs pl rows n bo arr tx log builder in mapped s ->group s ->96<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr -> (forall before last v,reached opt s after_block_read before ->Ya before(strlit "addr")addr ->group before ->YjA start before ->evaluate(after_block_read,before)=(Some(panSem.Return v),last) ->clock t<=clock last ->YjA start last) ->evaluate(opt,s)=(Some(panSem.Return rv),t) ->YjA start s ->YjA start t.
Proof.
intros group M Active Lo Hi A Witness Run Own.
assert(GroupFrame:forall u z,Yj z=Yj u ->group u ->group z).
{ intros u z E G;change(group(Yj z));rewrite E;exact G. }
destruct(YaG(Yep 8 "addr")_ s t rv eq_refl Run)as(u&Mark&Tail).
pose proof(proj1(Yd6J s u bs pl rows n bo arr tx log builder addr M Active Lo Hi A Mark))as U.
pose proof(Yg1j start s u bs pl rows n bo arr tx log builder addr Active M Lo Hi A Mark Own)as Ru.
assert(Au:Ya u(strlit "addr")addr)by(unfold Ya;rewrite(Yil _ _ _ _ Mark);exact A).
assert(Here:reached opt s(Yoe opt)u)by(eapply reached_child;[constructor 1|apply seq_right_run;exact Mark]).
pose proof(YI _ _ _ _ Mark M)as Mu.
destruct(Yd3a _ _ _ _ addr rv Here(proj1 Mu)Au Tail)as[Frame|(m&z&fin&v&Frame&Key&Again&Block&Rest&Final)].
- exact(Yu3 start u t Frame Ru).
- assert(Mm:mapped m)by(change(mapped(Yj m));rewrite Frame;exact Mu).
pose proof(GroupFrame u m Frame U)as Gm.
pose proof(proj1(Yd6J m z bs pl rows n bo arr tx log builder addr Mm Gm Lo Hi Key Again))as Gz.
pose proof(Yg1j start m z bs pl rows n bo arr tx log builder addr Gm Mm Lo Hi Key Again(Yu3 start u m Frame Ru))as Rz.
assert(Az:Ya z(strlit "addr")addr)by(unfold Ya;rewrite(Yil _ _ _ _ Again);exact Key).
pose proof(YI _ _ _ _ Again Mm)as Mz.
destruct(YqK _ _ _ _ addr v Block(proj1 Mz)Az Rest)as[Same|(en&f&before&last&r&Site&Entry&Ae&Record&Exit&Ab&Visit&End&Last)].
+exact(Yu3 start z t(eq_trans Final Same)Rz).
+assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Mz).
pose proof(GroupFrame z en Entry Gz)as Ge.
pose proof(proj1(Yd40 en f bs pl rows n bo arr tx log builder addr r Me Ge Lo Hi Ae Record))as Gf.
pose proof(Yg1l start en f bs pl rows n bo arr tx log builder addr r Ge Me Lo Hi Ae Record(Yu3 start z en Entry Rz))as Rf.
pose proof(YaP _ _ _ _ Visit)as Time;rewrite Run,End in Time.
exact(Yu3 start last t(eq_trans Final Last)(Witness before last v Visit Ab(GroupFrame f before Exit Gf)(Yu3 start f before Exit Rf)End Time)).
Qed.
End QbPq.
Module QbPr.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qab QaJ Qat.
Open Scope N_scope.
Import Qpl Qbh Qfu Qa9 Qau Qaa Qgy QbPg QaT QbPh Qbm Qcq Qae.
Import alignment.
Import QN QT Qhl Qaa Qau Qag Qo3 QgP Qa9.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import SourceSemantics.
Import Qcw QG QJ Qaf Qh9 QhW Qc7 Qbh Qd4 Qc1 Qai.
Lemma Yg1n {F}(s:state 64 F)hp row a:Ybl s hp row ->Yg1Y row a ->w2n(Yo row)<=w2n a/\w2n a+8<=w2n hp.
Proof.
intros(Base&Width&Wide&Content)(b&len&Seg&Cell).
pose proof(YcE s hp _ _ _ _ Content Base Wide b len Seg)as(_&_&Top).
destruct Content as(_&_&_&_&_&pos&idx&live&slots& ((NL&NE&_) &KL&KE&_) &_).
unfold YD in Cell;destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
Qed.
Theorem Yg1o input ctxt s0 k en last nib rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start after_block_read en ->FLOOKUP(globals(YcC start))YaF=Some(ValWord nib) ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->YjA start en ->YjA start last.
Proof.
intros D start At Initial Nib Prior Saved Run((hp&ws&lo&hi&bs&storage&H&Layout) &Order).
pose proof Layout as(Lim&_&Floor&Hi&WsEnd&Ws&Registry&Bs&BsFit& (top&index&Ptr&Ix&Link&IdxSize) &St&Ready&_).
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
destruct(Order _ _ _ Ws Bs St)as(Early&StLow&ILow);specialize(ILow _ Ix).
pose proof Registry as(_&_&_&Nibble&_);specialize(Nibble nib Initial).
assert(Cs:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(C:code en=Yi)by exact(YN _ _ Cs _ _ At).
destruct(Yie after_block_read en last(w2n hp)rv C eq_refl eq_refl eq_refl(ex_intro _ hp(conj H(conj(N.le_refl _)Lim)))Run)as(next&P&Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(Yg1b start en last hp next ws lo hi bs storage index P Span Layout Order Ix Link IdxSize Dom Byte).
- exact(Yao _ _(proj1 decoder_keeps_ws) (after_block_read,en)C eq_refl _ _ Run).
- exact(Yao _ _(proj1 block_pointer_after_init) (after_block_read,en)C eq_refl _ _ Run).
- intros a Where;apply(YkW en last a rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib a 0 rv D At H Lim);try assumption;try apply N.le_0_l;destruct Where as[[->|[(L&U)|[->| ->]]]|[Storage|Index]];try rewrite Yq by(pose proof(w2n_lt hp);lia);try pose proof(Yg1n en hp storage a Ready Storage);try pose proof(Yg1n en hp index a(proj1 Link)Index);lia.
Qed.
End QbPr.
Module QbPs.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaL Qab QaJ Qat.
Open Scope N_scope.
Import Qpl QcU QZ Qfu Qa9 Qau QaT Qbm Qcq Qcx Qae.
Import alignment.
Import QT Qhl Qau Qa9.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qa0 QbE QcF QbV QpN QOw QgU QKI.
Theorem Yg1p {F}(s:state 64 F)bs pl rows n bo arr tx log builder hp row key:Ya6 s bs pl rows n bo arr tx log builder ->Yn s hp ->Yan s bs 72(Yo row) ->YaT s hp row ->Yaw row=20 ->Yxz s bs pl rows n bo arr tx log builder key 20 ->w2n key+20<=dimword 64 ->let a:=table_arrays_at row in YpU(Yo row)hp(array_keys a)(array_nodes a)(array_order a)(Yde a)(table_stride row)key 20.
Proof.
intros(top&old&fresh&Ptr&A&High&BF&TF&Bs&Ts&Bl&Tx&ND&Group&Bounds)H(_&Slot)R Width Query Fit a.
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
destruct(Ybv s bs _ _ YaL Bl ltac:(apply in_or_app;right;now left))as(pre&item&post&E& ((_&S) &_)).
change(Yl s bs 72=Word(Yo item))in S;rewrite Slot in S;injection S as Addr.
assert(I:List.In item old)by(rewrite E;apply in_elt).
destruct(Y8M s hp _ _ Group)as(IG&_).
assert(Eq:row=item)by(apply(Yba s hp hp row item(proj1 R)(proj1(IG item ltac:(apply in_or_app;now left))));congruence).
subst item.
specialize(Query hp old fresh Bl Tx Group).
assert(Away:forall q,List.In q fresh ->Yau(YV q)row).
{ intros q J;apply(proj2 Group);try(apply in_or_app;auto).
rewrite E,<-app_assoc,map_app in ND;cbn[map]in ND;intros Same.
apply(List.NoDup_remove_2(map Yo pre)(map Yo(post++fresh))(Yo row)ND).
rewrite<-map_app,Same;apply in_map;apply in_or_app;right;apply in_or_app;now right. }
pose proof(proj1 R)as(_&_&_&_&_&_&_&_&pos&nxt&live&slots&Lay&_).
pose proof Lay as(_&_&_&_&Size&_);rewrite Width in Size.
apply Ybmb;[lia|exact Size|exact Fit| |].
- intros x X;destruct(Query x X)as(q&b&len&J&Seg&Cell).
pose proof(Ydw s hp q b len(proj1(proj1 Group q ltac:(apply in_or_app;now right)))Seg);unfold YD in Cell;lia.
- intros x X;destruct(Query x X)as(q&b&len&J&Seg&Cell).
destruct(proj1(YfV _ _)(Away q J)b len Seg)as(Hd&Ks&Ns&Os).
unfold YbmZ;pose proof(contained_outside _ _ _ _ _ Cell Hd);pose proof(contained_outside _ _ _ _ _ Cell Ks);pose proof(contained_outside _ _ _ _ _ Cell Ns);pose proof(contained_outside _ _ _ _ _ Cell Os);tauto.
Qed.
End QbPs.
