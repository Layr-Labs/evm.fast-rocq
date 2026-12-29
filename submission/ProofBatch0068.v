From Candidate Require Import ProofBatch0039 ProofBatch0036 ProofBatch0012 ProofBatch0000 ProofBatch0007 ProofBatch0023 ProofBatch0013 ProofBatch0006 ProofBatch0034 ProofBatch0067 ProofBatch0040 ProofBatch0054 ProofBatch0003 ProofBatch0035 ProofBatch0046 ProofBatch0044 ProofBatch0002 ProofBatch0021 ProofBatch0055 ProofBatch0011 ProofBatch0051 ProofBatch0047 ProofBatch0028 ProofBatch0063 ProofBatch0053 ProofBatch0038 ProofBatch0049 ProofBatch0029 ProofBatch0032 ProofBatch0018 ProofBatch0037 ProofBatch0025 ProofBatch0024 ProofBatch0001 ProofBatch0042 ProofBatch0050 ProofBatch0043 ProofBatch0052 ProofBatch0022 ProofBatch0014 ProofBatch0020 ProofBatch0057 ProofBatch0060 ProofBatch0026 ProofBatch0059 ProofBatch0005 ProofBatch0010 ProofBatch0009 ProofBatch0056 ProofBatch0058 ProofBatch0041 ProofBatch0004 ProofBatch0045 ProofBatch0008 ProofBatch0030 ProofBatch0031 ProofBatch0033.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment byte.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.coretypes Require option.

Module QUi.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qjn QjD Qc5 QN QT QJ Qaf Qax QFJ QU Qaa QY Qbl.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_merge_tx_into_block).
Import asm.
Import Qaqf QWv QaH QDi Qak Qbx QarT QLL QfF QdT Qay Qbg Qdb.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QWw QarY QaQ QaW QDi Qaq QZ QaB Qay Qah.
Definition YMU off:=panLang.Call(Some(None,None))(strlit "htab_union_into")[Ye6F "bs" off;Ye6F "ts" off].
End QUi.

Module QMJ.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qjn QjD Qc5 QN QT QJ Qaf Qax QFJ QU Qaa QY Qbl.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_merge_tx_into_block).
Import asm.
Import Qaqf QWv QaH QDi Qak Qbx QarT QLL QfF QdT Qay Qbg Qdb.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QWw QarY QaQ QaW Qaq QZ QaB Qay Qah QUi QDi.
Definition Ywb {F}(s:state 64 F)(ts:word 64)(pins:list(N*word 64)):=
forall off tab,List.In(off,tab)pins ->Yan s ts off tab/\Yj s tab 24=Word(n2w 0).
Definition YER(ts cell:word 64)(pins:list(N*word 64))(a:word 64):=
a=cell \/a=(ts+n2w 16)%w \/exists off tab,List.In(off,tab)pins/\(a=(ts+n2w off)%w \/a=(tab+n2w 24)%w).
Lemma Ye6U {F}(s t:state 64 F)ts cell pins:
Ywb s ts pins ->memaddrs t=memaddrs s ->
(forall a,YER ts cell pins a ->memory t a=memory s a) ->Ywb t ts pins.
Proof.
intros Rows D Keep off tab In;destruct(Rows off tab In)as((Dom&Slot) &Zero).
assert(Ptr:YER ts cell pins(ts+n2w off)%w)by(right;right;exists off,tab;auto).
assert(Count:YER ts cell pins(tab+n2w 24)%w)by(right;right;exists off,tab;auto).
split;[split;[now rewrite D|unfold Yj in*;now rewrite Keep by exact Ptr]|unfold Yj in*;now rewrite Keep by exact Count].
Qed.
Definition Ye6V {F}(s:state 64 F)w suffix stop:
Ye6P s(w_ts w)suffix stop ->exists pins,map fst pins=[24;32;48] /\Ywb s(w_ts w)pins.
Proof.
intros Rows.
destruct(Rows(Build_record_table 24 52 56 32)ltac:(cbn[tx_rows List.tl List.In];tauto))as(x&A&_&_&B).
destruct(Rows(Build_record_table 32 20 24 8)ltac:(cbn[tx_rows List.tl List.In];tauto))as(y&C&_&_&D).
destruct(Rows(Build_record_table 48 32 32 8)ltac:(cbn[tx_rows List.tl List.In];tauto))as(z&E&_&_&G).
exists[(24,x);(32,y);(48,z)];split;[reflexivity|intros off tab[[= <- <-]|[[= <- <-]|[[= <- <-]|[]]]];auto].
Qed.
End QMJ.

Module QUr.
Import Qar.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import QDi Qgm Qcr QaC QgO Qb1 Qdc Qbt QcF Qbd QaW Qae Qad QZ Qbs Qcl Qaq QY QaH.
Open Scope N_scope.
Import QbA QaQ Qas QaO Qbb Qa5 QbQ Qbt.
Import lemmas.
Import Parameters.
Import QMJ.
Definition Y1x(pins:list(N*word 64)):=
forall off tab,List.In(off,tab)pins ->List.In off(map record_offset tx_rows).

Lemma Ye6W off:List.In off(map record_offset tx_rows) ->off+8<=72.
Proof.
cbn[tx_rows map record_offset List.In];intro H.
repeat(destruct H as[<-|H];[lia|]);contradiction.
Qed.

Lemma Ye6X pins:
map fst pins=[24;32;48] ->Y1x pins.
Proof.
intros Off off tab In.
assert(H:List.In off[24;32;48])by(rewrite<-Off;exact(in_map fst pins(off,tab)In)).
destruct H as[<-|[<-|[<-|[]]]];vm_compute;tauto.
Qed.

Lemma Ye6Y {F}(en:state 64 F)bs pl rows n bo arr tx log builder hp cell pins:
YaZ en bs pl rows n bo arr tx log builder ->Yo en hp ->
88<=w2n cell ->w2n cell+8<=w2n bs ->w2n bs<=w2n tx ->Y1x pins ->
(forall off tab,List.In(off,tab)pins ->Yj en tx off=Word tab) ->
forall a,YER tx cell pins a ->w2n cell<=w2n a/\w2n a+8<=w2n hp.
Proof.
intros(h&old&fresh&H&A&Hi&BsFit&TxFit&Bs&Ts&B&T&Unique&Gr&Bounds)
Ptr Low High Order Offsets Slots a Pin.
unfold Yo in H;rewrite Ptr in H;injection H as<-.
destruct Pin as[->|[->|(off&tab&Pin&Sel)]];[lia|rewrite Yq by(pose proof(w2n_lt hp);lia);lia|].
pose proof(Offsets off tab Pin)as Row.
pose proof(Ye6W off Row)as Off.
destruct Sel as[->| ->];[rewrite Yq by(pose proof(w2n_lt hp);lia);lia|].
apply in_map_iff in Row as(spec& <- &Member).
destruct(Ybl en tx _ _ spec T Member)as(pre&peer&post&Eq& (_&Field) &_).
rewrite(Slots _ _ Pin)in Field;injection Field as Addr.
assert(I:List.In peer(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Gr peer I)as(Ready&Apart).
assert(Head:YZ peer(Yx peer)88)by(left;auto).
pose proof(proj2(Yda en hp peer _ _ Ready Head))as Bound.
assert(Prefix:Ydi(Ybq bs pl rows n log bo arr builder tx)tx(n2w 88)(w2n bs+80-88))
by(left;unfold Ybq;right;right;right;right;right;auto).
specialize(Apart _ _ _ _ Prefix Head);unfold YU in Apart;change(w2n(n2w 88:word 64))with 88 in Apart.
pose proof(proj1 Ready)as Base;rewrite<-Addr in*;rewrite Yq by(pose proof(w2n_lt hp);lia).
assert(88<=sourceBase)by(vm_compute;discriminate);lia.
Qed.
End QUr.

Module QkX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QarS QMJ Qbt QbQ QaW Qbb Qas QbA Qa5 QZ Qaq Qyw QaQ QUr.
Open Scope N_scope.
Definition YL8(bs tx:word 64)(members:list table_instance)b len:=
(b=n2w 88/\len=w2n bs+80-88) \/(b=tx/\len=72) \/
exists peer,List.In peer members/\YZ peer b len.
Lemma Ye6Z {F}(s:state 64 F)bs tx cell pins old fresh hp owns:
88<=w2n cell ->w2n cell+8<=w2n bs ->w2n bs+80<=w2n tx ->w2n tx+72<=w2n hp ->
Y1x pins ->Ywb s tx pins ->
List.Forall2(YaR s tx)tx_rows fresh ->YdP s hp owns(old++fresh) ->
forall a,active_record_cells bs tx(old++fresh)a \/YER tx cell pins a ->
exists b len,YL8 bs tx(old++fresh)b len/\
88<=w2n b/\24<=len/\w2n b+len<=w2n hp/\YB b len a.
Proof.
intros Low Prior Before Fit Off Pins Rows Group.
assert(Prefix:forall a,88<=w2n a ->w2n a+8<=w2n bs+80 ->
exists b len,YL8 bs tx(old++fresh)b len/\88<=w2n b/\24<=len/\w2n b+len<=w2n hp/\YB b len a).
{ intros a L R;exists(n2w 88),(w2n bs+80-88);split;[left;auto|].
unfold YB;change(w2n(n2w 88:word 64))with 88;lia. }
assert(Tx:forall a,YB tx 72 a ->exists b len,YL8 bs tx(old++fresh)b len/\
88<=w2n b/\24<=len/\w2n b+len<=w2n hp/\YB b len a).
{ intros a W;exists tx,72;split;[right;left;auto|split;[lia|split;[lia|exact(conj Fit W)]]]. }
assert(Peer:forall r b len a,List.In r(old++fresh) ->YZ r b len ->YB b len a ->
exists base size,YL8 bs tx(old++fresh)base size/\88<=w2n base/\24<=size/\w2n base+size<=w2n hp/\YB base size a).
{ intros r b len a In Seg W;destruct(proj1(proj1 Group r In))as(Base&Width&Wide&Content).
destruct(Yha s hp _ _ _ _ Content Base Wide b len Seg)as(L&Size&End).
exists b,len;split;[right;right;exists r;auto|auto]. }
intros a[[B|[T|(r&b&len&R&Seg&Cell)]]|[->|[->|(off&tab&Pin&Sel)]]].
- apply Prefix;unfold YB in B;lia.
- exact(Tx a T).
- exact(Peer r b len a R Seg Cell).
- apply Prefix;lia.
- apply Tx;unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- pose proof(Off off tab Pin)as Row.
pose proof(Ye6W off Row)as Room.
destruct Sel as[->| ->].
+apply Tx;unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+apply in_map_iff in Row as(spec& <- &Inside).
destruct(Ybl s tx _ _ spec Rows Inside)as(xs&r&ys&Seq& (_&Field) &_).
rewrite(proj2(proj1(Pins _ _ Pin)))in Field;injection Field as Eq;subst tab.
assert(R:List.In r(old++fresh))by(apply in_or_app;right;rewrite Seq;apply in_elt).
assert(Seg:YZ r(Yx r)88)by(left;auto).
apply(Peer r(Yx r)88 _ R Seg);unfold YB.
pose proof(Yda s hp r _ _(proj1(proj1 Group r R))Seg);rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.




Lemma Ye6a {F}(s:state 64 F)bs tx cell pins old fresh hp owns h r:
88<=w2n cell ->w2n cell+8<=w2n bs ->w2n bs+80<=w2n tx ->w2n tx+72<=w2n hp ->
Y1x pins ->Ywb s tx pins ->
List.Forall2(YaR s tx)tx_rows fresh ->YdP s hp owns(old++fresh) ->
w2n hp<=w2n h ->Yav(YL8 bs tx(old++fresh))r ->
forall a,active_record_cells bs tx(old++fresh)a \/YER tx cell pins a ->YdhR h r a.
Proof.
intros Low Prior Before Fit Off Pins Rows Group Grow Frame a Owned.
destruct(Ye6Z s bs tx cell pins old fresh hp owns Low Prior Before Fit Off Pins Rows Group a Owned)
as(b&len&Region&L&Size&End&Cell).
exists b,len;split;[exact L|split;[exact Size|split;[lia|split;[exact(proj1(Yfg _ _)Frame b len Region)|exact Cell]]]].
Qed.
End QkX.

Module QarZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QarS QMJ Qbt QbQ QaW Qbb Qas QbA Qa5 QZ Qaq Qyw QaQ.
Open Scope N_scope.
Import Parameters.
Import Qar Qes QeR QaI QbR Qbs QkX Qfi QlS Qdz.
Theorem Ye6b {F}(s:state 64 F)bs pl rows n log bo arr builder hp buf members:
sourceBase<=w2n bs ->w2n bs+80<=w2n builder ->w2n buf+64<=w2n hp ->
initialized_builder_tables s builder buf YvL ->
YdP s hp(Ybq bs pl rows n log bo arr(BuilderArena builder)hp)members ->
exists r,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx r)) /\
Yau r=28/\w2n builder<=w2n(Yx r) /\YaB s hp r/\Yav(YL8 bs hp members)r/\
Yav(fun b len=>b=buf/\len=64)r.
Proof.
intros Low Before Fit Tables Group.
set(spec:=Build_builder_table(strlit "bal_idx_accts")28 32).
destruct(builder_table_at s builder buf YvL spec Tables ltac:(right;left;reflexivity))
as(tab&last&Name&Lo&Bounds&Empty).
destruct(YcnA s tab last(Build_record_table 0 28 32 32)ltac:(lia)
ltac:(split;[change(Yky 28);unfold Yky;tauto|split;[vm_compute;discriminate|reflexivity]])Empty)
as(r&Addr&Size&Stride&Ready).
pose proof Ready as(Base&Width&Wide&Content).
assert(Span:forall b len,YZ r b len ->w2n tab<=w2n b/\w2n b+len<=w2n last).
{ intros b len Seg;rewrite<-Addr;exact(Yda s last r b len Ready Seg). }
exists r;split;[rewrite Addr;exact Name|split;[exact Size|split;[rewrite Addr;lia|split]]].
- split;[exact Base|split;[exact Width|split;[exact Wide|]]].
refine(YfF s s last hp _ _ _(table_lanes r)_ Content
ltac:(lia)Width eq_refl eq_refl eq_refl _);reflexivity.
- assert(Slab:Ybq bs pl rows n log bo arr(BuilderArena builder)hp builder(w2n hp-w2n builder))
by(unfold Ybq;cbn[YpU Ypi];tauto).
split.
+intros b len c k Own Seg;destruct(Span c k Seg)as(L&H).
destruct Own as[(-> & ->)|[(-> & ->)|(peer&In&PeerSeg)]].
*left;change(w2n(n2w 88:word 64))with 88;unfold sourceBase in Low;lia.
*right;lia.
*destruct(proj1 Group peer In)as(_&Away).
pose proof(Away _ _ _ _ Slab PeerSeg);unfold YU in*;lia.
+intros b len c k(-> & ->)Seg;right;specialize(Span c k Seg);lia.
Qed.
End QarZ.

Module Qic.
Import QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC Qbs Qnl QarZ QkX QbA QbR.
Import alignment.
Definition YHd {F}(s:state 64 F)bs pl rows n bo arr:=
exists hp log buf items r,Yo s hp/\FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord buf) /\aligned 3 buf/\w2n arr+128<=w2n buf/\w2n buf+64<=w2n hp/\
List.Forall2(YaR s bs)(block_rows++[YaF])items/\
YdP s hp(YC2 bs pl rows n log bo arr buf)items/\List.NoDup(map Yx items) /\
(forall b len,YC2 bs pl rows n log bo arr buf b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) /\
FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx r)) /\Yau r=28/\w2n arr+128<=w2n(Yx r) /\
YaB s hp r/\Yav(YL8 bs hp items)r/\Yav(fun b len=>b=buf/\len=64)r.
Theorem Ye6c {F}(s:state 64 F)bs pl rows n bo arr:
sourceBase<=w2n bs ->w2n bs+80<=w2n arr ->YTc s(w2n arr+128) ->
YFt s bs pl rows n bo arr ->YHd s bs pl rows n bo arr.
Proof.
intros Low Before(lo&key&stop&_&_&Align&_&Name&_) (hp&log&builder&buf&items&H&J&Buf&Tables&Start&Fit&Bl&Gr&ND&Bounds).
rewrite Buf in Name;injection Name as<-.
destruct(Ye6b s bs pl rows n log bo arr builder hp buf items Low ltac:(lia)Fit Tables Gr)
as(r&Index&Width&Order&Ready&Apart&Scratch).
pose proof(YczB s YvL buf builder Tables)as B.
exists hp,log,buf,items,r;split;[exact H|split;[exact J|split;[exact Buf|split;[exact Align|split;[lia|split;[exact Fit|split;[exact Bl|]]]]]]].
split;[exact(Ye69 s bs pl rows n log bo arr builder hp buf items B Fit Gr)|split;[exact ND|split;[|exact(conj Index(conj Width(conj(N.le_trans _ _ _ Start Order)(conj Ready(conj Apart Scratch)))))]]].
intros b len Own;destruct(Ye68 bs pl rows n log bo arr builder hp buf B Fit b len Own)
as[(base&size&Cover&L&R&Min)|Same];[specialize(Bounds _ _ Cover);lia|exact(Bounds _ _ Same)].
Qed.
End Qic.

Module Qcj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QarS QMJ Qbt QbQ QaW Qbb Qas QbA Qa5 QZ Qaq Qyw QaQ.
Open Scope N_scope.
Import Parameters.
Import Qes QeR QaI QbR Qbs QkX Qfi QlS Qdz Qb9.
Lemma YaQ {F}(s:state 64 F)hp r:
YaB s hp r ->Ybe s hp r.
Proof.
intros(L&W&S&C);exact(conj L(conj W(conj S(YJg _ _ _ _ _ _ C)))).
Qed.
Lemma YuE {F}(s:state 64 F)hp top base specs xs ys:
List.Forall2(YaR s base)specs xs ->List.Forall2(YaR s base)specs ys ->
(forall r,List.In r xs ->YaB s hp r) ->(forall r,List.In r ys ->YaB s top r) ->xs=ys.
Proof.
intros X;revert ys;induction X as[|spec r rest xs Bound X IH];intros ys Y Rx Ry;inversion Y;subst;[reflexivity|].
match goal with Other:YaR s base spec ?peer|-_=>
assert(E:r=peer)by(apply(Ya7 s hp top r peer
(YaQ s hp r(Rx r(or_introl eq_refl)))
(YaQ s top peer(Ry peer(or_introl eq_refl))));
destruct Bound as((_&A) &_);destruct Other as((_&B) &_);congruence);subst peer end.
f_equal;apply IH;[assumption|intros q I;apply Rx;now right|intros q I;apply Ry;now right].
Qed.

Lemma YpQ {F}(s:state 64 F)hp top bs tx bspec tspec old fresh xs ys owns frame:
List.Forall2(YaR s bs)bspec old ->List.Forall2(YaR s tx)tspec fresh ->
YdP s hp owns(old++fresh) ->
List.Forall2(YaR s bs)bspec xs ->List.Forall2(YaR s tx)tspec ys ->
YdP s top frame(xs++ys) ->old=xs/\fresh=ys.
Proof.
intros B T G B' T' G';split.
- refine(YuE s hp top bs _ old xs B B' _ _);intros q In.
+exact(proj1(proj1 G q(in_or_app _ _ _(or_introl In)))).
+exact(proj1(proj1 G' q(in_or_app _ _ _(or_introl In)))).
- refine(YuE s hp top tx _ fresh ys T T' _ _);intros q In.
+exact(proj1(proj1 G q(in_or_app _ _ _(or_intror In)))).
+exact(proj1(proj1 G' q(in_or_app _ _ _(or_intror In)))).
Qed.
End Qcj.

Module Qara.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QaH QaI Qas Qaq Qa5.
Open Scope N_scope.

Definition Yoj {F}(s:state 64 F)cap bo out bs r:=
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\Yan s bs 72(Yx r) /\
88<=w2n bs/\w2n bs+80<=w2n cap/\88<=w2n bo/\Ybe s cap r/\Qas.table_stride r=24/\
(let ar:=table_arrays_at r in YnB bo 72(Yx r)(array_keys ar)(array_nodes ar)(array_order ar)(YcZ ar)(Qas.table_stride r)) /\
(bs+n2w 72)%w<>(out+n2w 40)%w/\
forall b n a,YZ r b n ->YB b n a ->a<>(out+n2w 40)%w.
End Qara.

Module Qarb.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qara QaI QZ Qas Qaq QaH QY Qa5 Qio Qad.
Open Scope N_scope.

Theorem Ye6d {F}(s t:state 64 F)cap hp bs bo out r q:
Yoj s cap bo out bs r ->Ybe t hp q ->
Yx q=Yx r ->table_stride q=table_stride r ->w2n cap<=w2n hp ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
Yan t bs 72(Yx r) ->w2n bo+72<=w2n cap ->w2n out+48<=w2n cap ->
(q=r \/w2n cap<=w2n(array_keys(table_arrays_at q))) ->Yoj t hp bo out bs q.
Proof.
intros(Bs&_&BL&BH&Lo&_&Stride&Outside&Miss&Sep)New Address Width Grow Name Slot Bo Out Placement.
split;[now rewrite Name|split;[now rewrite Address|split;[exact BL|split;[lia|split;[exact Lo|split;[exact New|split;[congruence|]]]]]]].
destruct Placement as[->|Keys];[auto|].
pose proof New as(_&_&_&_&_&_&_&End&pos&next&live&slots&Lay&_).
destruct Lay as((H&N&O) &Tk&Kn&_).
destruct Outside as(Header&_).
split.
- unfold YnB;split;[now rewrite Address|].
unfold YU;repeat split;left;lia.
- split;[exact Miss|].
intros b n a[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]]Cell.
+eapply(Sep(Yx r)88 a);[left;auto|now rewrite<-Address].
+unfold YB in Cell;intro E;subst a;rewrite Yq in Cell by(pose proof(w2n_lt cap);lia);lia.
+unfold YB in Cell;intro E;subst a;rewrite Yq in Cell by(pose proof(w2n_lt cap);lia);lia.
+unfold YB in Cell;intro E;subst a;rewrite Yq in Cell by(pose proof(w2n_lt cap);lia);lia.
Qed.
End Qarb.

Module Qarc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QT QN QJ Qaf QG QQ Qaa QbE QaT Qck Qax Qbv Qzs QxK Qsh Qaw Qad Qae QU QcG QbH Qbk QbO.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QCL QcU QcY Qdx Qeq QbO QagR QcS.
Definition Ye6e:list(exp 64):=[Var Local(strlit "key");Const(n2w 32);Var Local(strlit "h")].
Definition Ye6f:=Call(Some(None,None))(strlit "keccak256")Ye6e.
Definition Ye6g:=match find_binding(strlit "h")(Yh guestFn_ws_get_storage)with
|Some(DecCall _ _ _ _(Seq _ q))=>q|_=>Skip end.
Definition Ye6h(p:prog 64):=match p with Call(Some(None,None))f[Var Local k;Const n;Var Local h]=>
bool_decide(f=strlit "keccak256") &&bool_decide(k=strlit "key") &&bool_decide(n=n2w 32) &&bool_decide(h=strlit "h")|_=>false end.
Definition Ye6i:=Seq Ye6f Ye6g.
Definition Ye6j(p:prog 64):=match p with Seq a _=>Ye6h a|_=>false end.
Definition Ye6k(p:prog 64):=match p with DecCall _ _ _ _ b=>Ye6j b|_=>false end.
Example storage_hash_sources:YpH Ye6h Ye6i/\YpH Ye6j(YcwY(strlit "h")32 Ye6i) /\
forallb(YaG Ye6k QcG.writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example merge_heap_track:YCI Ybo=true.
Proof. vm_compute;reflexivity. Qed.
End Qarc.

Module Qard.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QN QQ QU QJ Qaf Qao Qcs QcY Qdx Ql3 Qax Qq2 Qft Qeq Qfh Qe0 Qbv QdN Qdu QzJ QDm QEd QDC QmA QbH Qai QG QY Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import string.
Import Ast.
Import QbO QcG QaM Qae Qaa QcU QlC QT QaD0 Qad Q64 QfW Qav Qcz Qiq QfM QaV Qay QgV QaO.
Definition Ye6l(p:prog 64):=match p with DecCall k _ f[]_=>bool_decide(k=strlit "mark") &&bool_decide(f=strlit "scratch_mark")|_=>false end.
End Qard.

Module Qare.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QN QQ QU QJ Qaf Qao Qcs QcY Qdx Ql3 Qax Qq2 Qft Qeq Qfh Qe0 Qbv QdN Qdu QzJ QDm QEd QDC QmA QbH Qai QG QY Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import string.
Import Ast.
Import QbO QcG QaM Qae Qaa QcU QlC QT QaD0 Qad Q64 QfW Qav Qcz Qiq QfM QaV Qay QgV QaO Qarc QaNL QZ.
Definition Ye6m(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=strlit "is_empty") &&bool_decide(f=strlit "memeq")|_=>false end.
Example witness_decoder_observed:forallb(YaG Ye6m QcG.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
End Qare.

Module Qarf.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QT QN QJ Qaf Qao QgN Qa9 QrV Qax Qck Qt1 Qvn Qh8 QcB Qad QG QZ Qaa QQ QdN Qbv QU Qbc QaO QgV.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QDs QOV QAV Qbv Qko Qjb Qah ProtectedGlobal QcY QcG Qdx Qe0 Qam.
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Local Abbreviation nib:=(Yh guestFn_key_to_nibbles).
Import QaeI Qeu QagS Qay QaB Qab.
Definition Ye6n:prog 64:=Call None(strlit "trie_walk")[Var Local(strlit "root");Var Global YaH;Const(n2w 64)].
Example walk_keeps_cells:checked_frame_control YdKP(frame_call(fun _=>false)8)Ye6n=true.
Proof. vm_compute;reflexivity. Qed.
End Qarf.

Module Qarg.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QN QQ QU QJ Qaf Qao Qcs QcY Qdx Ql3 Qax Qq2 Qft Qeq Qfh Qe0 Qbv QdN Qdu QzJ QDm QEd QDC QmA QbH Qai QG QY Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import string.
Import Ast.
Import QbO QcG QaM Qae Qaa QcU QlC QT QaD0 Qad Q64 QfW Qav Qcz Qiq QfM QaV Qay QgV QaO Qarc QaNL QZ Qare Q2b.
Example storage_suffix_tracks_floor:YCI Yco=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Ye6o {F}(start suffix en t:state 64 F)cap a lower rv:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yco suffix ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Yo suffix cap ->w2n cap<=w2n Yz ->w2n a+8<=w2n cap ->88<=w2n a ->
reached Yco suffix(Yh guestFn_decode_witness_to_mpt)en ->
evaluate(Yh guestFn_decode_witness_to_mpt,en)=(Some(panSem.Return rv),t) ->lower<=clock en ->
memory t a=memory en a.
Proof.
intros M B Root U P H Hi Old Low Here Run Time.
destruct(Yo9 Ye6m Yco suffix en _(w2n cap)
witness_decoder_observed(YP _ _(proj1 M)_ _ Root)storage_suffix_tracks_floor
(ex_intro _ cap(conj H(conj(N.le_refl _)Hi)))Here eq_refl)as(hp&Ptr&Grow&Top).
pose proof(Yn _ _ _ _ _ _ Root Here)as At.
assert(A:Y8 en).
{ eapply(YkR Ye6m start en(Yh guestFn_decode_witness_to_mpt)lower);try eassumption;try reflexivity;
try solve[intros;reflexivity|vm_compute;reflexivity]. }
destruct A as(h&frame&sp&Ps&Ord);pose proof(proj1 Ps)as L;rewrite Ptr in L;injection L as<-.
apply(YcQc en t hp frame sp rv a(path_mapped _ _ _ _ M At)Ps Ord Run);[lia|].
intro Eq;apply(f_equal w2n)in Eq;change(w2n a=24)in Eq;lia.
Qed.

Import Qard Qarf QagS QaP Qbf Qbc Qaw QaeI Qeu QaN Qbv QaO QEb.
Theorem Ye6p {F}(start en t:state 64 F)a lower rv:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_rlp_validate_items)en ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
w2n a+8<=w2n Yz ->lower<=clock en ->
evaluate(Yh guestFn_rlp_validate_items,en)=(Some(panSem.Return rv),t) ->memory t a=memory en a.
Proof.
intros M B At U P Low Cut Run.
assert(A:Y8 en).
{ eapply(YkR Ye6l start en(Yh guestFn_rlp_validate_items)lower);try eassumption;try reflexivity;
try solve[intros;reflexivity|vm_compute;reflexivity]. }
destruct A as(h&frame&sp&Ptr&Ord).
destruct(YaCw en t h frame sp rv(path_mapped _ _ _ _ M At)Ptr Ord Run)as(_& (_&_&Cells) &_).
apply Cells;change(w2n a+8<=scratchStart)in Low;destruct Ord as(_&_&Floor&_);lia.
Qed.
Import extra.
Import Qbg QcB QZ Qcb QaD Qt1 QaB.
Lemma Ye6q {F}(s t:state 64 F)buf a rv:
code s=Yi ->FLOOKUP(globals s)YOy=Some(ValWord buf) ->w2n buf+64<=w2n a ->
evaluate(Yh guestFn_trie_lookup,s)=(Some(panSem.Return rv),t) ->memory t a=memory s a.
Proof.
intros C K Low Run;pose proof(w2n_lt a)as Fit.
destruct(YaD(Call(Some(None,None))(strlit "key_to_nibbles")YboP)Ye6n s t rv eq_refl Run)as(u&Put&Walk).
pose proof(evaluate_code_invariant _ _ _ _ Put)as Cu.
assert(After:memory t a=memory u a).
{ exact(YdKS Ye6n u(YiB a(memory u a)) (fun _=>false)8 _(eq_trans Cu C)ltac:(intros f vs b ls rt Bad;discriminate Bad)walk_keeps_cells u t rv(reached_root _ _)Walk eq_refl). }
rewrite After.
destruct(YbC _ _ _ _ _ Put Logic.I)as(vs&b&ls&rt&val&z&Args&Look&Done&_& ->).
change(FLOOKUP(globals s)YOy=Some(ValWord buf))in K.
cbn[YboP extra.OPT_MMAP eval]in Args;rewrite K in Args;destruct(FLOOKUP(locals s)(strlit "key_hash32"))as[x|]in Args;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "key_to_nibbles")=Some([(strlit "key",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_key_to_nibbles,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Done with evaluate(_,?st)=_=>destruct(YaGP st z buf(n2w 32)val eq_refl eq_refl
ltac:(change(36<18446744073709551616);lia)ltac:(change(w2n buf+64<=dimword 64);lia)Done)as(_&Keep)end.
apply Keep;right;change(w2n buf+64<=w2n a);exact Low.
Qed.
End Qarg.

Module Qarh.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QT QN QJ Qaf Qao QgN Qa9 QrV Qax Qck Qt1 Qvn Qh8 QcB Qad QG QZ Qaa QQ QdN Qbv QU Qbc QaO QgV.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qae QC3 QbI QC8 QxK Qai QbH Qyp Qva Qu9 QDV Q2X Qwn QagR Qko Qch Qa7 Qav QAV QaN Qbr Qcz Qab Qdx QcY Qeq QaeK QcU QbO Qarc Qagd Qard QfW Qco Q64 Qarg Q2b QCL.
Theorem Ye6r {F}(start suffix u t:state 64 F)cap a lower rv:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yco suffix ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
(forall key,List.In key YzD ->YhL start key) ->
Yo suffix cap ->w2n cap<=w2n Yz ->w2n a+8<=w2n cap ->
reached Yco suffix decoder_body u ->evaluate(decoder_body,u)=(Some(panSem.Return rv),t) ->lower<=clock u ->
memory t a=memory u a.
Proof.
intros M B Root U P Constants Hp Hi Old At Run Cut.
pose proof(YP _ _(proj1 M)_ _ Root)as C.
assert(Floor:YjA(Yks(w2n cap))suffix)by(exists cap;split;[exact Hp|lia]).
destruct checked_decoder_header as(Decl&Parents&Mark).
destruct(Yf8 YdK9(fun _=>false)YdKA Decl Parents Yco suffix u decoder_body C eq_refl eq_refl At Mark)
as(site&v&Visit&_& [Bad|(fn&args&ls&rt&Name&Here&Enter& ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
pose proof(Yn _ _ _ _ _ _ Root Visit)as All.
assert(Mat:YG5 site=true)by(destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity).
pose proof(Y7D _ _ _ _ _ _(proj1 decode_sources)eq_refl(proj1 M)All Mat)as ->.
assert(Fresh:exists dst,Ya v(strlit "a")dst/\w2n cap<=w2n dst/\w2n dst+56<=w2n Yz).
{ apply(YdW3 Yco suffix v(w2n cap)YvO decode_tail(strlit "a")56 YG5 YcNh YcNi);
first[exact(proj1 decode_sources)|exact(proj2 decode_sources)|exact(proj2 decode_alloc_sources)|exact storage_suffix_tracks_floor|exact C|exact Floor|exact Visit|reflexivity|vm_compute;discriminate]. }
destruct Fresh as(dst&A&Low&End).
pose proof(YdWs v args _ ls rt dst(YP _ _ C _ _ Visit)A Here Enter)as Name.
pose proof Enter as(vs&Args&Look&Tick).
assert(Arenas:Y8 v).
{ refine(YkR YG5 start v YvO lower decoder_call_writers decoder_call_setup eq_refl eq_refl _ _ _ M B U P eq_refl All _).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
- change(lower<=clock v-1)in Cut;lia. }
destruct Arenas as(h&f&sc&Ps&O).
destruct(Yo9 YG5 Yco suffix v YvO _ decoder_call_allocations C storage_suffix_tracks_floor Floor Visit eq_refl)as(hp&Heap&Above&Top).
pose proof(proj1 Ps)as Ph;rewrite Heap in Ph;injection Ph as<-.
refine(Ycwm start v t YvO args decoder_body ls rt rv a dst M B All Here Enter Constants Name ltac:(lia)ltac:(pose proof(w2n_lt Yz);lia)_ Run).
exists hp,f,sc;split;[exact Ps|split;[exact O|lia]].
Qed.
End Qarh.

Module Qari.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QT QN QJ Qaf Qao Qax Qck Qzs Qvn Qae Qu9 QD4 QCL Qa1 QyZ Qex QfE Qcb Qan Qad QG QZ QgN Qaa QQ Qbv QU QaO QgV QaT QbE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QC5 QagR Qko Qj2 Qah QdN Qdx QcY QcG.
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qarc Qxb QdT QEb.
Definition Ye6s f:=existsb(fun k=>bool_decide(f=k))(map strlit["_decode_step";"_decode_witness_node_body";"_decode_witness_node_mpt";"_resolve_step";"compact_to_nibbles";"node_new_branch";"node_new_ext";"node_new_hashed";"node_new_leaf";"_decode_witness_node";"_rlp_validate_items_body";"alloc";"bswap64";"decode_account_from_leaf";"decode_witness_to_mpt";"get_pre_tx_account";"get_pre_tx_storage";"heap_mark";"heap_release";"htab_find_leaf";"htab_first_diff";"htab_get";"htab_grow";"htab_new_internal";"htab_new_leaf";"htab_new_node";"htab_set";"keccak256";"keccak_absorb_block";"keccak_f1600";"key_to_nibbles";"memcpy";"memeq";"memzero";"mpt_fail";"nodedb_lookup";"record_pre_state_read";"rlp_decode_fully";"rlp_fail";"rlp_item";"rlp_item_header";"rlp_item_total";"rlp_item_total_unchecked";"rlp_list_count";"rlp_list_to_slices";"rlp_read_length";"rlp_validate_items";"scratch_alloc";"scratch_mark";"scratch_release";"stor_lookup";"trap_with";"trie_lookup";"trie_walk";"u256_from_be";"ws_account_leaf";"ws_get_account_optional";"ws_get_storage";"ws_storage_root_of";"ws_storage_trie"]).
Definition Ye6t(p:prog 64):=match p with Call _ f _|DecCall _ _ f _ _=>
bool_decide(f=strlit "keccak256") &&negb(hash_site p||Ye6h p)|_=>false end.
Example reader_hash_entries:forallb(YaG Ye6t Ye6s)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.


Lemma Ye6u {F} root(en caller:state 64 F)site args:code en=Yi ->
excludes_site Ye6t Ye6s root=true ->reached root en site caller ->
YN site(strlit "keccak256")args ->hash_site site=true \/Ye6h site=true.
Proof.
intros C Check At Here;pose proof(YaT _ _ reader_hash_entries _ _ _ _ C Check At)as Good.
destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];
lazymatch type of Good with Ye6t ?p=false=>change(negb(hash_site p||Ye6h p)=false)in Good end;apply Bool.negb_false_iff in Good;apply Bool.orb_true_iff;exact Good.
Qed.
End Qari.

Module Qarj.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QT QN QJ Qaf Qao Qax Qck Qzs Qvn Qae Qu9 QD4 QCL Qa1 QyZ Qex QfE Qcb Qan Qad QG QZ QgN Qaa QQ Qbv QU QaO QgV QaT QbE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QC5 QagR Qko Qj2 Qah QdN Qdx QcY QcG.
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qarc QEb.
Definition Ye6v(key:mlstring)(n:N):list(exp 64):=[Var Local key;Const(n2w n);Var Local(strlit "h")].
End Qarj.

Module Qark.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QT QN QJ Qaf Qao Qax Qck Qzs Qvn Qae Qu9 QD4 QCL Qa1 QyZ Qex QfE Qcb Qan Qad QG QZ QgN Qaa QQ Qbv QU QaO QgV QaT QbE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QC5 QagR Qko Qj2 Qah QdN Qdx QcY QcG.
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qarc Qxb QdT QaM Qai QbH Qch Qa7 Qari Qarj QEb QbO Q64.
Lemma Ye6w p:Ye6h p=true ->p=Ye6f.
Proof.
destruct p;try discriminate 1;unfold Ye6h;repeat match goal with
| |- context[match ?x with _=>_ end]=>destruct x;try discriminate 1 end.
intro H;repeat rewrite Bool.andb_true_iff in H;destruct H as(((F&A) &N) &O);apply bool_decide_spec in F,A,N,O;subst;reflexivity.
Qed.
End Qark.

Module Qarl.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QT QN QJ Qaf Qao Qax Qck Qzs Qvn Qae Qu9 QD4 QCL Qa1 QyZ Qex QfE Qcb Qan Qad QG QZ QgN Qaa QQ Qbv QU QaO QgV QaT QbE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QC5 QagR Qko Qj2 Qah QdN Qdx QcY QcG.
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qarc QEb Qark Qari Qarj Q2b Qarg Qzs Qax Qbl Qj2 Qcb Qau Qg1 Qql QjX.
Example early_storage_hash_exclusion:forallb(YaG Ye6h YJe)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Ye6x {F} a b(s dest:state 64 F)p:
code s=Yi ->excludes_site Ye6h YJe a=true ->Ye6h p=true ->
reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Early Mark Visit;destruct(Ya2 _ _ _ _ Visit)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
- pose proof(YaT _ _ early_storage_hash_exclusion _ _ _ _ C Early Tail);congruence.
- eauto.
Qed.
Theorem Ye6y {F} (s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->
Ye6h p=true ->reached QG.entry_call s p u ->
Yb4 u Yc8 Yc7 YG.
Proof.
intros M Base Mark Path;destruct(Ya2 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yh guestFn_main)x p u)in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(C:code entry=Yi)by exact(proj1 M).
destruct(Ye6x YfX _ entry u p C eq_refl Mark Tail)as(a&Mem&T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem)as Ca;rewrite C in Ca.
destruct(Ye6x Yml _ a u p Ca eq_refl Mark T1)as(b&Sha&T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha)as Cb;rewrite Ca in Cb.
destruct(Ye6x YmS _ b u p Cb eq_refl Mark T2)as(c&Sponge&T3).
exact(Y7a entry a b c M Base Mem Sha Sponge p u T3).
Qed.

Lemma Ye6z {F}(caller t:state 64 F)key n dst a ls rt ret:
code caller=Yi ->n<2^64 ->Ya caller(strlit "h")dst ->w2n a+8<=w2n dst ->w2n dst+32<=w2n Yz ->
w2n YG<=w2n a ->Yb4 caller Yc8 Yc7 YG ->QJ.entry_call caller(strlit "keccak256")(Ye6v key n)Yur ls rt ->
evaluate(Yur,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),t) ->
memory t a=memory(set_locals ls(dec_clock caller))a.
Proof.
intros C Len Out Low End Floor(St&Pad&As_&Ap&Rs&Rp)(vs&A&L&Tick)Run.
cbn[Ye6v extra.OPT_MMAP eval]in A;unfold Ya in Out;rewrite Out in A.
destruct(FLOOKUP(locals caller)key)as[val|]in A;[injection A as<-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(Yur,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- _|discriminate L].
lazymatch type of Run with evaluate(_,?entry)=_=>apply(Ybml entry t Yc8 Yc7 dst n ret
C St Pad eq_refl eq_refl Len As_ Ap
ltac:(pose proof(w2n_lt YG);lia)ltac:(pose proof(w2n_lt YG);lia)
ltac:(pose proof(w2n_lt Yz);lia)Run(YiB a(memory entry a)))end.
- unfold YxW,Yij,Yny;cbn[YiB cells];repeat split;intros x Eq Over;subst x;lia.
- reflexivity.
Qed.
Theorem Ye70 {F}(start suffix u t:state 64 F)cap a rv:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yco suffix ->
Yo suffix cap ->w2n cap<=w2n Yz ->w2n a+8<=w2n cap ->w2n YG<=w2n a ->
reached Yco suffix Yur u ->evaluate(Yur,u)=(Some(panSem.Return rv),t) ->memory t a=memory u a.
Proof.
intros M B Root H Hi Old Low At Run;pose proof(YP _ _(proj1 M)_ _ Root)as C.
assert(Floor:YjA(Yks(w2n cap))suffix)by(exists cap;split;[exact H|lia]).
destruct sponge_entry_checks as(Decl&Parents&Mark).
destruct(Yf8 YdKC(fun _=>false)YdKD Decl Parents Yco suffix u Yur C eq_refl eq_refl At Mark)
as(site&caller&Visit&_& [Bad|(fn&args&ls&rt&Name&Here&Enter& ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
pose proof(Yn _ _ _ _ _ _ Root Visit)as All.
pose proof(YP _ _ C _ _ Visit)as Cc.
destruct(Ye6u Yco suffix caller site args C eq_refl Visit Here)as[Hsh|Hsh].
- apply YdW7 in Hsh;subst site;cbn[YN]in Here;destruct Here as[_<-].
assert(Fresh:exists dst,Ya caller(strlit "h")dst/\w2n cap<=w2n dst/\w2n dst+32<=w2n Yz).
{ apply(YdW3 Yco suffix caller(w2n cap)YJN hash_tail(strlit "h")32 hash_site YbpF YbpG);
first[exact(proj1 hash_sources)|exact(proj2 hash_sources)|exact(proj1 hash_alloc_sources)|exact storage_suffix_tracks_floor|exact C|exact Floor|exact Visit|reflexivity|vm_compute;discriminate]. }
destruct Fresh as(dst&D&New&Top).
exact(Ye6z caller t(strlit "addr")20 dst a ls rt rv Cc ltac:(vm_compute;reflexivity)D ltac:(lia)Top Low(YbpL start caller YJN M B eq_refl All)Enter Run).
- apply Ye6w in Hsh;subst site;cbn[YN]in Here;destruct Here as[_<-].
assert(Fresh:exists dst,Ya caller(strlit "h")dst/\w2n cap<=w2n dst/\w2n dst+32<=w2n Yz).
{ apply(YdW3 Yco suffix caller(w2n cap)Ye6f Ye6g(strlit "h")32 Ye6h Ye6j Ye6k);
first[exact(proj1 storage_hash_sources)|exact(proj1(proj2 storage_hash_sources))|exact(proj2(proj2 storage_hash_sources))|exact storage_suffix_tracks_floor|exact C|exact Floor|exact Visit|reflexivity|vm_compute;discriminate]. }
destruct Fresh as(dst&D&New&Top).
exact(Ye6z caller t(strlit "key")32 dst a ls rt rv Cc ltac:(vm_compute;reflexivity)D ltac:(lia)Top Low(Ye6y start caller Ye6f M B eq_refl All)Enter Run).
Qed.
End Qarl.

Module Qarm.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QU.
Open Scope N_scope.
Import Qvg QaP QbN.
Import asm.
Import Qpe Qdy QLa Qcv QK5 QG QpJ Qxp QLT QmA Qao Qph Qky QLN QaD QY Q8x QbD Qam Qcx Qak Qax QjD Q2b Qaqe QFJ Qaqf Qck QbE Qih QU Qaa Qbl.
Import extra.
Definition Ye71:=Eval vm_compute in grow_preparation 18[strlit "htab_get";strlit "decode_witness_to_mpt";strlit "htab_set"].
Definition Ye72 f:=existsb(fun k=>bool_decide(f=k))Ye71.
Definition Ye73(p:prog 64):=match p with panLang.Call _ f _|DecCall _ _ f _ _=>YIz f|_=>false end.
Definition cache_operand(args:list(exp 64)):=match args with Var Local k::_=>bool_decide(k=strlit "t")|_=>false end.
Definition Ye74(p:prog 64):=match p with panLang.Call _ f args|DecCall _ _ f args _=>YIz f&&negb(cache_operand args)|_=>false end.
Definition Ye75:=match Yh guestFn_ws_storage_trie with Dec _ _ _ q=>q|_=>panLang.Skip end.
Definition Ye76:=(panLang.Load One(Op Add[Var Global(strlit "ws");panLang.Const(n2w 32)]):exp 64).
Example cache_operands_checked:
forallb(YaG Ye73 Ye72)(functions guestAst)=true/\
forallb(YaG Ye74 Ye72)(functions guestAst)=true/\
excludes_site Ye74 Ye72 YvM=true/\local_path_check(strlit "t")Ye72 Ye75=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem Ye77 {F}(cache en:state 64 F):
code cache=Yi ->reached YvM cache(Yh guestFn_htab_set)en ->
exists tab key value,eval cache Ye76=Some(ValWord tab) /\
Ya en(strlit "t")tab/\Ya en(strlit "key")key/\Ya en(strlit "value")value.
Proof.
intros Code Path.
destruct setter_incoming_checked as[Decl Parent].
destruct(Yf8 YFF(fun _=>false)YIz Decl Parent YvM cache en(Yh guestFn_htab_set)
Code eq_refl eq_refl Path eq_refl)
as(site&caller&Site&_& [Bad|(fn&args&ls&rt&Name&Here& (vals&Args&Lookup&Tick) & ->)]);[discriminate|].
unfold YIz in Name;apply bool_decide_spec in Name;subst fn.
destruct cache_operands_checked as(NoWriter&Safe&Root&Locals).
pose proof(YaT _ _ Safe _ _ _ _ Code Root Site)as Ok.
assert(Mark:Ye73 site=true)by(destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity).
assert(Arg:cache_operand args=true).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];
cbn[Ye74 YIz]in Ok;apply Bool.negb_false_iff;exact Ok. }
rewrite(YP _ _ Code _ _ Site)in Lookup.
destruct(YZ7 _ _ _ Lookup)as(tab&key&value& -> &T&K&V).
assert(Bound:Ya caller(strlit "t")tab).
{ destruct args as[|e es];[discriminate Arg|];destruct e;try discriminate Arg;destruct v;try discriminate Arg.
cbn[cache_operand]in Arg;apply bool_decide_spec in Arg;subst.
cbn[extra.OPT_MMAP]in Args;destruct(eval caller _)eqn:E;[|discriminate Args];destruct(extra.OPT_MMAP _ _)in Args;[injection Args as ->_|discriminate Args];exact E. }
exists tab,key,value;split;[|auto].
destruct(Ya2 _ _ _ _ Site)as[(<- &_)|(part&st&Step&Rest)];[discriminate Mark|].
change(child_run(Dec(strlit "t")One Ye76 Ye75)cache part st)in Step;inversion Step;subst.
pose proof(YbkG Ye73 Ye72(strlit "t")Ye75(set_var(strlit "t")val cache)NoWriter Code Locals site caller Rest Mark)as Same.
unfold Ya in Bound;rewrite Same in Bound;cbn[set_var set_locals locals]in Bound;rewrite FLOOKUP_UPDATE in Bound;injection Bound as<-;assumption.
Qed.

Theorem Ye78 {F}(s t:state 64 F):
code s=Yi ->reached Yco s(Yh guestFn_htab_set)t ->
exists cache tab key value,reached Yco s YvM cache/\
eval cache Ye76=Some(ValWord tab) /\Ya t(strlit "t")tab/\Ya t(strlit "key")key/\Ya t(strlit "value")value.
Proof.
intros C At.
destruct(Ye1e s t C At)as(cache&EnterCache&Path).
destruct(Ye77 cache t(YP _ _ C _ _ EnterCache)Path)
as(tab&key&value&Read&T&K&V).
exists cache,tab,key,value;exact(conj EnterCache(conj Read(conj T(conj K V)))).
Qed.
End Qarm.

Module Qarn.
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
Import QN QT QU Qc5 Qgv QZ QaK QaZ QaB Qay QaG QqY Qbc QbL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q6F QcK QfU Qa0 Q5d Qac Qoe QdY QsC Qaqg Qak QY Qll Qsx QaO Qf0 QQ Qae Qaa Qad QaG Qaw Qbf Q4i Qfd Qam QJ Qaf Qdd Q65 QaP Qdt Qacn Qaqi QNZ Qbo Qab QaeI Qeu Qxb QdT Qqu Qbu.
Definition Ye79(f:funname):=existsb(fun k=>bool_decide(f=k))
(map strlit["htab_set";"decode_account_from_leaf";"trie_lookup";"keccak256";"decode_witness_to_mpt";"rlp_validate_items"]).
End Qarn.

Module Qaro.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qara QaO Qas Qaq QZ QlS QQ QaS QbO QaI ProtectedGlobal QaYG Qbj QaH QY QT Qah.
Import Ast.
Local Abbreviation YhM:=(Yh guestFn_merge_tx_into_block).
Open Scope N_scope.


Import QJ QU Qad.
Definition YET bs r b n:Prop:=(b=bs/\n=80) \/YZ r b n.
End Qaro.

Module Qarp.
Import Qbs Qaan QaA Qaq QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM Qkc QfQ Qao Qcs Qcv Qdy Qcq Qf7 Qgg QcB Qcw Qj0.
Import alignment.
Import QgK QcW Qbj QaI Qc8 Qara QeP Qcp QjI Qarb Qarh Qarg Qarl Q2b Qarm Qaqe Qarn Qaro QaeI Qeu QdT Qih QQ Qoh Qeq QcY Qdx QcU Qg1 QG Qac QbD QaO QlC QfW QbI Qva.
Local Abbreviation body:=Yco.
Local Abbreviation setter:=(Yh guestFn_htab_set).

Definition YEr {F}(suffix:state 64 F)regions:=
forall origin en tab,reached body suffix YvM origin ->eval origin Ye76=Some(ValWord tab) ->
reached body suffix setter en ->Ya en(strlit "t")tab ->
exists hp cache,Yo en hp/\Yx cache=tab/\Ybe en hp cache/\Yav regions cache.

Theorem storage_suffix_word input ctxt s0 k sys s t rv bs cap a lower regions:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys body s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Yo s cap ->w2n cap<=w2n Yz ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->
w2n YG<=w2n bs ->w2n bs<=w2n a ->
(exists b n,regions b n/\YB b n a/\88<=w2n b/\24<=n/\w2n b+n<=w2n cap) ->
YEr s regions ->evaluate(body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
memory t a=memory s a.
Proof.
intros D start Sys At U P H Hi Bs Floor Low(b&n&Region&Cell&BL&Size&Top)Sites Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as Base;pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
pose proof(YP _ _(proj1 M)_ _ Root)as C;pose proof Cell as[Lo End].
refine(YdKS body s(YiB a(memory s a))Ye79 14 body C _ ltac:(vm_compute;reflexivity)s t rv(reached_root _ _)Run eq_refl).
intros f args p ls rt Q Look en z val Here Done Earlier;change(memory z a=memory s a);change(memory en a=memory s a)in Earlier;rewrite<-Earlier.
pose proof(Yn _ _ _ _ _ _ Root Here)as All.
pose proof(Ywc _ _ _ _ Here)as Time;rewrite Run in Time;change(clock t<=clock en)in Time.
unfold Ye79 in Q;apply existsb_exists in Q;destruct Q as(fn&In&Same);apply bool_decide_spec in Same;subst fn.
destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
- lookup_merge_table_body Look(Yh guestFn_htab_set).
destruct(Ye78 s en C Here)as(cache&tab&key&value&Origin&Read&T&K&V).
destruct(Sites cache en tab Origin Read Here T)as(hp&row&Ptr& <- &Ready&Sep).
destruct(Yo9 YbjI body s en setter(w2n cap)setter_floor_checked C storage_suffix_tracks_floor
(ex_intro _ cap(conj H(conj(N.le_refl _)Hi)))Here eq_refl)as(h&Bound&Grow&Limit).
rewrite Ptr in Bound;injection Bound as<-.
exact(Ykj en z hp row key value val Ready Ptr Limit(path_mapped _ _ _ _ M All)T K V Done b n a BL Size ltac:(lia) (proj1(Yfg _ _)Sep b n Region)Cell).
- lookup_merge_table_body Look(Yh guestFn_decode_account_from_leaf).
exact(Ye6r start s en z cap a lower val M Base Root U P(YZg _ _ _ k D)H Hi ltac:(lia)Here Done ltac:(lia)).
- lookup_merge_table_body Look(Yh guestFn_trie_lookup).
destruct(Ycwx input ctxt s0 k sys _ en D Sys(Yn _ _ _ _ _ _ At Here))as(owner&nib&B&N&Order).
rewrite(proj2(Yak _ _(proj1 Qc8.block_pointer_after_init)body s _ en C eq_refl Here)),Bs in B;injection B as<-.
exact(Ye6q en z nib a val(YP _ _ C _ _ Here)N ltac:(lia)Done).
- lookup_merge_table_body Look(Yh guestFn_keccak256).
exact(Ye70 start s en z cap a val M Base Root H Hi ltac:(lia)ltac:(lia)Here Done).
- lookup_merge_table_body Look(Yh guestFn_decode_witness_to_mpt).
exact(Ye6o start s en z cap a lower val M Base Root U P H Hi ltac:(lia)ltac:(lia)Here Done ltac:(lia)).
- lookup_merge_table_body Look(Yh guestFn_rlp_validate_items).
exact(Ye6p start en z a lower val M Base All U P ltac:(lia)ltac:(lia)Done).
Qed.
End Qarp.

Module Qarq.
Import Qbs Qaan QaA Qaq QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM Qkc QfQ Qao Qcs Qcv Qdy Qcq Qf7 Qgg QcB Qcw Qj0.
Import alignment.
Import QgK QcW Qbj QaI Qc8 Qara QeP Qcp QjI Qarb Qarp Q2b Qaro.
Theorem Ye7A input ctxt s0 k sys en last lower bs bo out hp r rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Yco en ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Yoj en hp bo out bs r ->YaP en hp r ->
Yo en hp ->aligned 3 hp ->w2n hp<=w2n Yz ->
w2n YG<=w2n bs ->w2n bs+80<=w2n(Yx r) ->
YEr en(YET bs r) ->
evaluate(Yco,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
exists next,Yo last next/\aligned 3 next/\w2n hp<=w2n next<=w2n Yz/\
YaP last next r/\Yoj last next bo out bs r.
Proof.
intros D start Sys Here U P Row Link Hp Al Hi Floor Before Sites Run Time;pose proof(Yn _ _ _ _ _ _ Sys Here)as At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as Base;pose proof(YP _ _(proj1 M)_ _ At)as C.
pose proof Row as(Bs& (SlotD&SlotV) &BL&BH&Lo&Ready&Stride&Outside&Miss&Sep).
assert(Old:forall b n a,YET bs r b n ->YB b n a ->w2n bs<=w2n a ->memory last a=memory en a).
{ intros b n a Region Cell Low;apply(storage_suffix_word input ctxt s0 k sys en last rv bs hp a lower(YET bs r)D Sys Here U P Hp Hi Bs Floor Low);[|exact Sites|exact Run|exact Time].
exists b,n;split;[exact Region|split;[exact Cell|]];destruct Region as[(-> & ->)|Seg];[lia|].
destruct Ready as(L&Width&Wide&Content);exact(YcA en hp _ _ _ _ Content L Wide b n Seg). }
destruct(Yho Yco en last(w2n hp)rv C eq_refl eq_refl eq_refl(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Run)as(next&H&Span).
assert(Range:Ygd en).
{ exists hp;split;[exact Hp|unfold Ytn;change(w2n hp<=scratchStart)in Hi;assert(sourceBase<=w2n YG)by(vm_compute;discriminate);split;[lia|exact(conj Hi Al)]]. }
destruct(Yv5 QG.entry_call start 0(proj1 M)Base(Yvo start M Base)(Yco,en)At eq_refl _ _ Run Logic.I(N.le_0_l _)Range)as(other&Ptr&_&_&Align).
unfold Yo in H;rewrite H in Ptr;injection Ptr as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(New:YaP last next r).
{ apply(Yqr last hp next r(proj1 Span));apply(Yep en last hp r Link Dom Byte).
intros b n a Seg[Low End];destruct Ready as(L&Width&Wide&Content).
destruct(YcA en hp _ _ _ _ Content L Wide b n Seg)as(_&_&Fit).
apply(Old b n a(or_intror Seg)(conj Low End)). destruct Content as(_&_&_&_&_&pos&nx&live&slots& ((Header&Nodes&Order) &Keys&Ends&_) &_).
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia. }
exists next;split;[exact H|split;[exact Align|split;[exact Span|split;[exact New|]]]].
split;[rewrite(Yap _ _(proj1 Qc8.block_pointer_after_init) (Yco,en)C eq_refl _ _ Run);exact Bs|].
split;[split;[now rewrite Dom|unfold Yj in*;rewrite(Old bs 80 _(or_introl(conj eq_refl eq_refl)));[exact SlotV|unfold YB|];rewrite Yq by(pose proof(w2n_lt hp);lia);lia]|].
split;[exact BL|split;[lia|split;[exact Lo|split;[exact(proj1 New)|auto]]]].
Qed.
End Qarq.

Module Qarr.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QaH QaI Qas Qaq Qa5.
Open Scope N_scope.

Import Qara Qac QlS QY.
Lemma Y50 {F}(s t:state 64 F)cap bo out bs r:
Yl t=Yl s ->Yoj s cap bo out bs r ->Yoj t cap bo out bs r.
Proof.
intros Frame(Bs& (D&W) &BL&BH&Lo& (Base&Width&Wide&Content) &Stride&Outside&Miss&Sep).
pose proof(f_equal(@memory 64 F)Frame)as Mem;change(memory t=memory s)in Mem.
pose proof(f_equal(@globals 64 F)Frame)as Gl;change(globals t=globals s)in Gl.
pose proof(f_equal(@memaddrs 64 F)Frame)as Dom;change(memaddrs t=memaddrs s)in Dom.
pose proof(f_equal(@be 64 F)Frame)as Byte;change(be t=be s)in Byte.
split;[now rewrite Gl|split;[split;[now rewrite Dom|unfold Yj in*;now rewrite Mem]|]].
split;[exact BL|split;[exact BH|split;[exact Lo|split;[|auto]]]].
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Yly s t cap cap _ _ _(table_lanes r)_ Content(N.le_refl _)Width eq_refl Dom Byte).
intros;now rewrite Mem.
Qed.
End Qarr.

Module Qars.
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
Import QN QT QU Qc5 Qgv QZ QaK QaZ QaB Qay QaG QqY Qbc QbL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q6F QcK QfU Qa0 Q5d Qac Qoe QdY QsC Qaqg Qak QY Qll Qsx QaO Qf0 QQ Qae Qaa Qad QaG Qaw Qbf Q4i Qfd Qam QJ Qaf Qdd Q65 QaP Qdt Qbu Qacn Qaqi QNZ Qbo Qab Qaqj.
Lemma Ye7B {F} root(start:state 64 F)a buf rec p:
mapped start ->w2n buf+64<=dimword 64 ->(w2n a+8<=w2n buf \/w2n buf+64<=w2n a) ->
YBB p ->Ye2B root start a buf rec p.
Proof.
intros M Fit Away Piece s t At K R Run.
destruct(YLk s t buf p Piece(YP _ _(proj1 M)_ _ At)K Fit Run)as(_&Words).
apply Words;exact Away.
Qed.
Theorem Ye7C {F}(storage:bool)root(start:state 64 F)a buf rec:
mapped start ->w2n buf+64<=dimword 64 ->(w2n a+8<=w2n buf \/w2n buf+64<=w2n a) ->w2n a+8<=w2n rec ->w2n rec+Ye2N storage<=dimword 64 ->
(forall(vs:list(panSem.v 64))body ls rt en u val,
lookup_code Yi(strlit "htab_set")vs=Some(body,(ls,rt)) ->reached root start body en ->
evaluate(body,en)=(Some(panSem.Return val),u) ->memory u a=memory en a) ->
Ye2I root start a buf rec(Ye2M storage).
Proof.
intros M Buffer Key Old Fit Setter;destruct storage;cbn[Ye2N]in Fit;
cbn[Ye2M Ye2L Yh guestFn_idx_start_account guestFn_idx_start_storage body].
all:repeat first[apply Ye2J;[reflexivity|reflexivity|reflexivity| |]|apply Ye2G;[reflexivity|reflexivity| |]|
apply Ye2H|apply Ye2K|
solve[apply(Ye7B root start a buf rec _ M Buffer Key);unfold YBB;auto 6]|
solve[apply(Ye2F root start a buf rec M Setter)]|
solve[eapply(Ye2C root start a buf rec _ M Old Fit 0);lia]|
solve[eapply(Ye2C root start a buf rec _ M Old Fit 8);lia]|
solve[eapply(Ye2C root start a buf rec _ M Old Fit 16);lia]|
solve[eapply Ye2D;first[exact M|exact Old|exact Fit|lia];lia]|
solve[eapply Ye2E;first[exact M|exact Key|exact Old|exact Fit|lia]]].
all:intros st t At K R Run.
all:first[exact(Ye2A st t rec a(YP _ _(proj1 M)_ _ At)R Fit Old Run)|
eapply(Ye28 st t rec _ a(YP _ _(proj1 M)_ _ At)R Fit Old);exact Run].
Qed.
End Qars.

Module QLb.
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
Import QN QT QU Qc5 Qgv QZ QaK QaZ QaB Qay QaG QqY Qbc QbL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q6F QcK QfU Qa0 Q5d Qac Qoe QdY QsC Qaqg Qak QY Qll Qsx QaO Qf0 QQ Qae Qaa Qad QaG Qaw Qbf Q4i Qfd Qam QJ Qaf Qdd Q65 QaP Qdt Qbu Qacn Qaqi QNZ Qbo Qab Qaqj QeG QdT Q57.
Definition index_pre_reader f:=List.In f[strlit "htab_get";strlit "get_pre_tx_account";strlit "get_pre_tx_storage"].
Import Qars Qxb Qarr.
Definition Ye7D(storage:bool):=if storage then strlit "get_pre_tx_storage" else strlit "get_pre_tx_account".
Definition YRo(storage:bool):=Yh(if storage then guestFn_get_pre_tx_storage else guestFn_get_pre_tx_account).
Definition Yrq(storage:bool):=
DecCall(if storage then strlit "v" else strlit "pre")(if storage then Comb[One;One;One;One]else One)(Ye7D storage)
(if storage then[Var Local(strlit "addr");Var Local(strlit "key")]else[Var Local(strlit "addr")])(YhF storage).
Theorem Ye7E {F}(storage:bool)root(start s t:state 64 F)addr buf rv:
code start=Yi ->reached root start(Yrq storage)s ->
Ya s(strlit "addr")addr ->Ya s(strlit "kb")buf ->
evaluate(Yrq storage,s)=(Some(panSem.Return rv),t) ->
exists getter mid pre last val,reached root start(YRo storage)getter/\
Yl getter=Yl s/\Ya getter(strlit "addr")addr/\
evaluate(YRo storage,getter)=(Some(panSem.Return val),mid) /\
reached root start(YhF storage)pre/\Yl pre=Yl mid/\
Ya pre(strlit "kb")buf/\evaluate(YhF storage,pre)=(Some(panSem.Return rv),last) /\
Yl t=Yl last/\clock t=clock last/\clock last<=clock mid.
Proof.
intros C At Addr Buf Run;unfold Yrq in At,Run.
destruct(YeN _ _ _ _ _ _ _ _ _ _ At Run)as(vs&b&ls&rt&val&mid&last&Args&Look&Enter&Get&Post&Tail&Exit&Cl).
assert(Time:clock last<=clock mid)by(exact(evaluate_clock _ _ _ _ Tail)).
rewrite(YP _ _ C _ _ At)in Look.
destruct storage;cbn[Ye7D]in Look;cbn[extra.OPT_MMAP eval]in Args;rewrite Addr in Args.
- destruct(FLOOKUP(locals s)(strlit "key"))as[key|]in Args;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "get_pre_tx_storage")=Some([(strlit "addr",One);(strlit "key",One)],(YRo true,Comb[One;One;One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
do 5 eexists;split;[exact Enter|split;[reflexivity|split;[reflexivity|split;[exact Get|split;[exact Post|split;[reflexivity|split;[|exact(conj Tail(conj Exit(conj Cl Time)))]]]]]]].
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Buf.
- injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "get_pre_tx_account")=Some([(strlit "addr",One)],(YRo false,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
do 5 eexists;split;[exact Enter|split;[reflexivity|split;[reflexivity|split;[exact Get|split;[exact Post|split;[reflexivity|split;[|exact(conj Tail(conj Exit(conj Cl Time)))]]]]]]].
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Buf.
Qed.
End QLb.

Module Qart.
Import Qbs Qaan QaA Qaq QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM Qkc QfQ Qao Qcs Qcv Qdy Qcq Qf7 Qgg QcB Qcw Qj0.
Import alignment.
Import QgK QcW Qbj QaI Qc8 Qara QeP Qcp QjI Qarb QiL QfW Qarr QuD.
Local Lemma reached_return_clock {F} root(s:state 64 F)p u:
reached root s p u ->clock(snd(evaluate(root,s)))<=clock(snd(evaluate(p,u))).
Proof. intro Path;induction Path;[reflexivity|eapply N.le_trans;[exact IHPath|eapply YD2;eassumption]]. Qed.
End Qart.

Module Qaru.
Import Qbs Qaan QaA Qaq QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM Qkc QfQ Qao Qcs Qcv Qdy Qcq Qf7 Qgg QcB Qcw Qj0.
Import alignment.
Import QgK QcW Qbj QaI Qc8 Qara QeP Qcp QjI Qarb Qarq Qarp Qaro Q2b QiL QfW Qarr QuD.
Local Lemma reached_return_clock {F} root(s:state 64 F)p u:
reached root s p u ->clock(snd(evaluate(root,s)))<=clock(snd(evaluate(p,u))).
Proof. intro Path;induction Path;[reflexivity|eapply N.le_trans;[exact IHPath|eapply YD2;eassumption]]. Qed.
End Qaru.

Module Qarv.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qara Qarb QaI QZ Qas Qaq QaH QY Qa5 Qad Qoh QuD Qib Qah QaYG QjI QpK Qcp QT QQ QU Qae.
Open Scope N_scope.

Import QZe.
Import Q65 QaO ProtectedGlobal Qaro Qdd Qbj QeP.
Theorem Ye7F {F}(s t:state 64 F)p buf hp bs bo out r:
YBB p ->mapped s ->Ya s(strlit "kb")buf ->w2n buf+64<=dimword 64 ->
Yoj s hp bo out bs r ->YaP s hp r ->Yo s hp ->
(forall b n,YET bs r b n ->YU b n buf 64) ->
evaluate(p,s)=(None,t) ->
locals t=locals s/\Yo t hp/\YaP t hp r/\Yoj t hp bo out bs r.
Proof.
intros Piece M K Fit Row Link H Apart Run.
destruct(YLk s t buf p Piece(proj1 M)K Fit Run)as(Loc&Around).
assert(Same:forall k,FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intro k;refine(ProtectedGlobal.globals_check_sound k _(YvW k 5)p _ s t _(proj1 M)Run).
destruct Piece as[->|[->| ->]];reflexivity. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Keep:forall b n a,YET bs r b n ->YB b n a ->memory t a=memory s a).
{ intros b n a Region[Low End];specialize(Apart b n Region);unfold YU in Apart;apply Around;lia. }
assert(Linked:YaP t hp r).
{ apply(Yep s t hp r Link Dom Byte);intros b n a Seg Cell;exact(Keep b n a(or_intror Seg)Cell). }
split;[exact Loc|split;[unfold Yo;now rewrite Same|split;[exact Linked|]]].
destruct Row as(Bs& (D&Old) &BL&BH&Lo&Ready&Stride&Outside&Miss&Dis).
split;[now rewrite Same|split;[split;[now rewrite Dom|unfold Yj in*;rewrite(Keep bs 80 _(or_introl(conj eq_refl eq_refl)));[exact Old|unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia]]|]].
split;[exact BL|split;[exact BH|split;[exact Lo|split;[exact(proj1 Linked)|auto]]]].
Qed.
End Qarv.

Module Qarw.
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
Import QN QT QU Qc5 Qgv QZ QaK QaZ QaB Qay QaG QqY Qbc QbL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q6F QcK QfU Qa0 Q5d Qac Qoe QdY QsC Qaqg Qak QY Qll Qsx QaO Qf0 QQ Qae Qaa Qad QaG Qaw Qbf Q4i Qfd Qam QJ Qaf Qdd Q65 QaP Qdt Qbu Qacn Qaqi QNZ Qbo Qab Qaqj QeG QdT Q57.
Definition index_pre_reader f:=List.In f[strlit "htab_get";strlit "get_pre_tx_account";strlit "get_pre_tx_storage"].
Import Qars Qxb Qarv QLb Qara Qarr Qcp Qaro Quz QKg Qac Qaq QaN.
Lemma Ye7G {F} root(start s t:state 64 F)g e p ret:
reached root start(Seq(If g(panLang.Return e)Skip)p)s ->
evaluate(Seq(If g(panLang.Return e)Skip)p,s)=(Some(panSem.Return ret),t) ->
Yl t=Yl s \/(reached root start p s/\evaluate(p,s)=(Some(panSem.Return ret),t)).
Proof.
intros At Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(If g(panLang.Return e)Skip,s))as[[z|]u]eqn:E in Run.
- injection Run as -> ->;left;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[test]| | ]|]in E;try discriminate E;destruct(negb _)in E;
[pose proof(return_state _ _ _ _ E)as ->;reflexivity|rewrite(evaluate_eqn Skip)in E;discriminate E].
- assert(Eq:u=s).
{ rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s g)as[[[test]| | ]|]in E;try discriminate E.
destruct(negb _)in E;[rewrite(evaluate_eqn(panLang.Return _))in E;cbn[evaluate_body]in E;destruct(eval s e)in E;[destruct(_<=?_)in E|];discriminate E|rewrite(evaluate_eqn Skip)in E;now injection E]. }
subst u;right;split;[exact(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ E))|exact Run].
Qed.
Section Prefix.
Context {F:Type}(storage:bool)(root:prog 64)(start:state 64 F)(hp bs bo out:word 64)(r:Qas.table_instance)(buf addr:word 64).
Definition Ye7H(s:state 64 F):=Yo s hp/\YaP s hp r/\Yoj s hp bo out bs r.
Lemma Ye7I s t:Yl t=Yl s ->Ye7H s ->Ye7H t.
Proof.
intros Frame(H&L&R);split;[change(Yo(Yl t)hp);now rewrite Frame|split;[exact(Yh3 s t hp r Frame L)|exact(Y50 s t hp bo out bs r Frame R)]].
Qed.
Definition Ye7J(t:state 64 F)rv:=Ye7H t \/exists en last,
reached root start(Yrq storage)en/\Ye7H en/\Ya en(strlit "addr")addr/\Ya en(strlit "kb")buf/\
evaluate(Yrq storage,en)=(Some(panSem.Return rv),last) /\Yl t=Yl last/\clock t=clock last.


Definition prefix_ok p:=forall(s t:state 64 F)rv,reached root start p s ->Ye7H s ->
Ya s(strlit "addr")addr ->Ya s(strlit "kb")buf ->evaluate(p,s)=(Some(panSem.Return rv),t) ->Ye7J t rv.
Context(M:mapped start)(Fit:w2n buf+64<=dimword 64)(Apart:forall b n,YET bs r b n ->YU b n buf 64).




End Prefix.
End Qarw.

Module Qarx.
Import Qbs Qaan QaA Qaq QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM Qkc QfQ Qao Qcs Qcv Qdy Qcq Qf7 Qgg QcB Qcw Qj0.
Import alignment.
Import QgK QcW Qbj QaI Qc8 Qara QeP Qcp QjI Qarb Qarq Qarp Qaro Q2b QiL QfW Qarr QuD QLb Qart Qaru Qxb QbR Qarw QeG.
Definition builder_index_body(storage:bool):=Yh(if storage then guestFn_idx_start_storage else guestFn_idx_start_account).
End Qarx.

Module Qary.
Import Qbs Qaan QaA Qaq QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM Qkc QfQ Qao Qcs Qcv Qdy Qcq Qf7 Qgg QcB Qcw Qj0.
Import alignment.
Import QgK QcW Qbj QaI Qc8 Qara QeP Qcp QjI Qarb Qarq Qarp Qaro Q2b QiL Qarr QuD QLb Qart Qaru Qxb QbR Qarw QeG Qarx Qjw Qeu Qco QdT QaV QfW Qoe.
Definition Ye7K {F}(s:state 64 F)bs bo out tab:=
exists hp r,Yo s hp/\aligned 3 hp/\w2n hp<=w2n Yz/\Yx r=tab/\
YaP s hp r/\Yoj s hp bo out bs r/\w2n bo+72<=w2n hp/\w2n out+48<=w2n hp.


Definition Ye7L:=map strlit["get_code";"add_balance_change";"add_nonce_change";"add_code_change";"add_storage_write";"bal_remove_change";"remove_storage_write"].
End Qary.

Module Qarz.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import finite_map.
Import Ast.
Import QN QT QJ Qbu QbX QaO Qax QjD Qqu Qaf QdT Qjw QfF QwF.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qih Qck Qgj Qc6 Qao QU.
Local Abbreviation getcode:= (Yh guestFn_get_code).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Definition Ye7M(p:prog 64) :=
match p with Call _ f args|DecCall _ _ f args _=>
YIz f&&negb(Y9P transaction_code args)
|_=>false end.
Definition Ye7N:=Eval vm_compute in grow_preparation 14[strlit "get_code"].
Definition Ye7O f:=existsb(fun g=>bool_decide(f=g))Ye7N.
Example code_set_sites_checked:
forallb(YaG Ye7M Ye7O)(functions guestAst)=true/\
excludes_site Ye7M Ye7O getcode=true.
Proof. vm_compute;split;reflexivity. Qed.
End Qarz.

Module Qas0.
Import Qbs Qaan QaA Qaq QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM Qkc QfQ Qao Qcs Qcv Qdy Qcq Qf7 Qgg QcB Qcw Qj0.
Import alignment.
Import QgK QcW Qbj QaI Qara Qcp QjI Qarb Qarq Qarp Qaro Q2b QiL Qarr QuD QLb Qart Qaru Qxb QbR Qarw QeG Qarx Qjw Qeu Qco QdT QaV QfW Qoe Qary Qarz Qc6 Qgj QeP Qoh QcU QlC Qeq Qc8.
Local Abbreviation body:=(Yh guestFn_get_code).





Definition Ye7P:=List.tl Ye7L.
End Qas0.

Module Qas1.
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
Import Qck Qax QN QJ Qco QT Qaf QU.
Import alignment.
Import list.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition Ye7Q(p:prog 64):=match p with
|DecCall _ _ first _(DecCall _ _ second[_;Const width;_]_)=>
bool_decide(first=strlit "bal_ensure_account") &&bool_decide(second=strlit "lst_upsert_idx") &&(w2n width=?40)
|_=>false end.
Definition Ye7R(f:funname):=bool_decide(f=strlit "add_balance_change").
Example balance_change_entry_checked:
forallb(YqF Ye7Q Ye7R)(functions guestAst)=true/\
forallb(YaG(YhU Ye7Q(fun _=>false))(fun _=>true))(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Ye7S {F}(s en:state 64 F):
code s=Yi ->reached YbN s(Yh guestFn_add_balance_change)en ->
exists val,FLOOKUP(locals en)(strlit "post_balance")=Some val/\shape_of val=Comb[One;One;One;One].
Proof.
intros C At;destruct balance_change_entry_checked as(Decl&Parents).
destruct(Yf8 Ye7Q(fun _=>false)Ye7R Decl Parents YbN s en _ C eq_refl eq_refl At eq_refl)
as(site&caller&Visit&Edge& [Bad|(fn&args&ls&rt&Name&Here& (vals&A&Look&Tick) & ->)]);[discriminate|].
unfold Ye7R in Name;apply bool_decide_spec in Name;subst fn.
assert(Fn:FLOOKUP Yi(strlit "add_balance_change")=Some([(strlit "addr",One);(strlit "idx",One);(strlit "post_balance",Comb[One;One;One;One])],(Yh guestFn_add_balance_change,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YP _ _ C _ _ Visit),Fn in Look;destruct(_&&_)%bool eqn:Shape in Look;[injection Look as<- _|discriminate Look].
apply Bool.andb_true_iff in Shape as(_&Sh);apply bool_decide_spec in Sh;
repeat match goal with H:list.LIST_REL _(_::_)_|- _=>inversion H;subst;clear H end.
match goal with H:list.LIST_REL _[]_|- _=>inversion H;subst;clear H end.
repeat match goal with H:One=shape_of ?v|- _=>destruct v as[[?]| |];try discriminate H;clear H end.
cbn in*;repeat match goal with H:One=shape_of ?v|- _=>destruct v as[[?]| |];try discriminate H;clear H end.
eexists;split;[reflexivity|symmetry;assumption].
Qed.
End Qas1.

Module Qas2.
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
Import Qck Qax QN QJ Qco QT Qaf QU.
Import alignment.
Import list.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition Ye7T(p:prog 64):=match p with
|DecCall _ _ first _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq(While _ _) (DecCall _ _ second[_;Const width]_))))))=>
bool_decide(first=strlit "bal_ensure_account") &&bool_decide(second=strlit "lst_push") &&(w2n width=?16)
|_=>false end.
Definition Ye7U(f:funname):=bool_decide(f=strlit "add_nonce_change").
Example nonce_change_entry_checked:
forallb(YqF Ye7T Ye7U)(functions guestAst)=true/\
forallb(YaG(YhU Ye7T(fun _=>false))(fun _=>true))(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Ye7V {F}(s en:state 64 F):
code s=Yi ->reached YbN s(Yh guestFn_add_nonce_change)en ->
exists idx val,Ya en(strlit "idx")idx/\ Ya en(strlit "new_nonce")val.
Proof.
intros C At;destruct nonce_change_entry_checked as(Decl&Parents).
destruct(Yf8 Ye7T(fun _=>false)Ye7U Decl Parents YbN s en _ C eq_refl eq_refl At eq_refl)
as(site&caller&Visit&Edge& [Bad|(fn&args&ls&rt&Name&Here& (vals&A&Look&Tick) & ->)]);[discriminate|].
unfold Ye7U in Name;apply bool_decide_spec in Name;subst fn.
assert(Fn:FLOOKUP Yi(strlit "add_nonce_change")=Some([(strlit "addr",One);(strlit "idx",One);(strlit "new_nonce",One)],(Yh guestFn_add_nonce_change,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YP _ _ C _ _ Visit),Fn in Look;destruct(_&&_)%bool eqn:Shape in Look;[injection Look as<- _|discriminate Look].
apply Bool.andb_true_iff in Shape as(_&Sh);apply bool_decide_spec in Sh;
repeat match goal with H:list.LIST_REL _(_::_)_|- _=>inversion H;subst;clear H end.
match goal with H:list.LIST_REL _[]_|- _=>inversion H;subst;clear H end.
repeat match goal with H:One=shape_of ?v|- _=>destruct v as[[?]| |];try discriminate H;clear H end.
cbn in*;repeat match goal with H:One=shape_of ?v|- _=>destruct v as[[?]| |];try discriminate H;clear H end.
do 2 eexists;split;reflexivity.
Qed.
End Qas2.

Module Qas3.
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
Import Qck Qax QN QJ Qco QT QU Qaf.
Import alignment.
Import list.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition Ye7W(p:prog 64):=match p with
|DecCall _ _ first _(DecCall _ _ second[_;Const width;_]_)=>
bool_decide(first=strlit "bal_ensure_account") &&bool_decide(second=strlit "lst_upsert_idx") &&(w2n width=?24)
|_=>false end.
Definition Ye7X(f:funname):=bool_decide(f=strlit "add_code_change").
Example code_change_entry_checked:
forallb(YqF Ye7W Ye7X)(functions guestAst)=true/\
forallb(YaG(YhU Ye7W(fun _=>false))(fun _=>true))(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Ye7Y {F}(s en:state 64 F):
code s=Yi ->reached YbN s(Yh guestFn_add_code_change)en ->
exists c n,Ya en(strlit "code")c/\Ya en(strlit "code_len")n.
Proof.
intros C At;destruct code_change_entry_checked as(Decl&Parents).
destruct(Yf8 Ye7W(fun _=>false)Ye7X Decl Parents YbN s en _ C eq_refl eq_refl At eq_refl)
as(site&caller&Visit&Edge& [Bad|(fn&args&ls&rt&Name&Here& (vals&A&Look&Tick) & ->)]);[discriminate|].
unfold Ye7X in Name;apply bool_decide_spec in Name;subst fn.
assert(Fn:FLOOKUP Yi(strlit "add_code_change")=Some([(strlit "addr",One);(strlit "idx",One);(strlit "code",One);(strlit "code_len",One)],(Yh guestFn_add_code_change,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YP _ _ C _ _ Visit),Fn in Look;destruct(_&&_)%bool eqn:Shape in Look;[injection Look as<- _|discriminate Look].
apply Bool.andb_true_iff in Shape as(_&Sh);apply bool_decide_spec in Sh;
repeat match goal with H:list.LIST_REL _(_::_)_|- _=>inversion H;subst;clear H end.
match goal with H:list.LIST_REL _[]_|- _=>inversion H;subst;clear H end.
repeat match goal with H:One=shape_of ?v|- _=>destruct v as[[?]| |];try discriminate H;clear H end.
cbn in*;repeat match goal with H:One=shape_of ?v|- _=>destruct v as[[?]| |];try discriminate H;clear H end.
do 2 eexists;split;reflexivity.
Qed.
End Qas3.

Module Qas4.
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
Import Qck Qax QN QJ Qco QT Qaf QU.
Import alignment.
Import list.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition Ye7Z(p:prog 64):=match p with
|DecCall _ _ first _(Dec _ _ _(DecCall _ _ second _(Dec _ _ _(Seq _(DecCall _ _ third[_;Const width;_]_)))))=>
bool_decide(first=strlit "bal_ensure_account") &&bool_decide(second=strlit "htab_get") &&bool_decide(third=strlit "lst_upsert_idx") &&(w2n width=?40)
|_=>false end.
End Qas4.

Module Qas5.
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
Import QN QT QU Qc5 Qgv QZ QaK QaZ QaB Qay QaG QqY Qbc QbL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q6F QcK QfU Qa0 Q5d QaP Qac Qoe QdY QsC Qaqg Qak QY Qll Qsx QaO Qf0 QQ Qae Qbo Qaa Qad QaG Qaw Q4i Qfd Qam QJ Qaf.
Import list.
Import QarL QdL Qaag QarM Qbf.
Definition Ye7a:prog 64:=Seq(Store(increment(strlit "e")(n2w 8))(loc "new_value"))(panLang.Return(Const(n2w 0))).
Definition storage_upsert:=DecCall(strlit "e")One(strlit "lst_upsert_idx")[loc "l";Const(n2w 40);loc "idx"]Ye7a.
End Qas5.

Module Qas6.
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
Import QN QT QU Qc5 Qgv QZ QaK QaZ QaB Qay QaG QqY Qbc QbL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q6F QcK QfU Qa0 Q5d QaP Qac Qoe QdY QsC Qaqg Qak QY Qll Qsx QaO Qf0 QQ Qae Qbo Qaa Qad QaG Qaw Q4i Qfd Qam QJ Qaf.
Import list.
Import QarL QdL Qaag QarM Qas5 QdT Qbo QNZ Q57 Qqu Qbu.
Section Storage.
Context {F:Type}(root:prog 64)(start:state 64 F)(frame:heap_assertion)(payload:panSem.v 64).
Hypothesis Code:code start=Yi.
Hypothesis Shape:shape_of payload=Comb[One;One;One;One].
Definition Ye7b f:=List.In f[strlit "bal_ensure_account";strlit "htab_get";strlit "lst_new";strlit "htab_set"].
Hypothesis Writers:forall f(vs:list(panSem.v 64))b ls rt en u val,Ye7b f ->lookup_code Yi f vs=Some(b,(ls,rt)) ->
reached root start b en ->evaluate(b,en)=(Some(panSem.Return val),u) ->forall a,cells frame a ->memory u a=memory en a.
Hypothesis Push:forall u v rv l idx,reached root start(Yh guestFn_lst_upsert_idx)u ->Ya u(strlit "l")l ->Ya u(strlit "idx")idx ->Ya u(strlit "esz")(n2w 40) ->
evaluate(Yh guestFn_lst_upsert_idx,u)=(Some(panSem.Return rv),v) ->Ye5Z u v 40 frame rv.
Definition Ye7c p:=forall(s t:state 64 F)ret,reached root start p s ->
FLOOKUP(locals s)(strlit "new_value")=Some payload ->evaluate(p,s)=(Some(panSem.Return ret),t) ->
forall a,cells frame a ->memory t a=memory s a.




Definition Ye7d p:=forall(s t:state 64 F),reached root start p s ->evaluate(p,s)=(None,t) ->
forall a,cells frame a ->memory t a=memory s a.
Lemma storage_call dst f args:Ye7b f ->Ye7d(Call(Some(local_destination dst,None))f args).
Proof.
intros Member s t At Run a O;destruct(Yc1 s t dst f args Run)as(b&ls&rt&val&u&Entry&E&End&Loc).
assert(Enter:reached root start b(set_locals ls(dec_clock s)))by(eapply reached_child;[exact At|eapply called_run;exact Entry]).
destruct Entry as(vs&Args&Look&Tick);rewrite(YP _ _ Code _ _ At)in Look.
exact(eq_trans(f_equal(fun x=>memory x a)End)(Writers _ _ _ _ _ _ _ _ Member Look Enter E a O)).
Qed.
Lemma storage_seq p q:Ye7d p ->Ye7d q ->Ye7d(Seq p q).
Proof.
intros P Q s t At Run a O;destruct(Ya4 _ _ _ _ Run)as(u&L&R).
rewrite(Q u t(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ L))R a O).
exact(P s u(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))L a O).
Qed.


Lemma storage_before p q:falls_through p=true ->framed(strlit "new_value")p=true ->Ye7d p ->Ye7c q ->Ye7c(Seq p q).
Proof.
intros Fall Fr P Q s t ret At V Run a O;destruct(YaD _ _ _ _ _ Fall Run)as(u&One&Two).
rewrite(Q u t ret(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ One)) (eq_trans(Ybk _ _ Fr _ _ _ One Logic.I)V)Two a O).
exact(P s u(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))One a O).
Qed.


End Storage.
End Qas6.

Module Qas7.
Import Qbs Qaan QaA Qaq QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM Qkc QfQ Qao Qcs Qcv Qdy Qcq Qf7 Qgg QcB Qcw Qj0.
Import alignment.
Import QgK QcW Qbj QaI Qara Qcp QjI Qarb Qarq Qarp Qaro Q2b QiL Qarr QuD QLb Qart Qaru Qxb QbR Qarw QeG Qarx Qjw Qeu Qco QdT QaV QfW Qoe Qary Qarz Qc6 Qgj QeP Qoh QcU QlC Qeq Qc8 Qas0 Qft QfO QbN QarL QarM QarP Qas1 Qas2 Qas3 Qas4 Qas6 Q5H QvF QaO.
Local Abbreviation root:=YbN.





Definition Ye7e(bs:word 64)(r:table_instance) (old:Yyy):heap_assertion.
Proof.
set(read:=fun a=>exists base n,YET bs r base n/\YB base n a).
refine {|cells:=read;holds:=fun m=>forall a,read a ->m a=old a|}.
intros m m' Same H a R;exact(eq_trans(Same a R)(H a R)).
Defined.
End Qas7.

Module Qas8.
Import Base.
Import words.
Import lemmas.
Import asm.
Import panLang.
Import panSem.
Import Qc2 QU Qdl QdY QtG Qa0I Qa0t QbW QQ QbS QaE Qat Qnn.
Open Scope N_scope.

Import QJ QkJ.
Import finite_map.
Definition Ye7f i upper:exp 64:=Cmp Less(Var Local i) (Var Local upper).
Lemma Ye7g {F} (s:state 64 F)i upper x limit v:
Ya s i x ->Ya s upper limit ->eval s(Ye7f i upper)=Some(ValWord v) ->v<>n2w 0 ->
Ye5 x<Ye5 limit.
Proof.
intros X U;unfold Ye7f;cbn[eval];unfold Ya in X,U;rewrite X,U;cbn[ValWord word_cmp].
rewrite word_lt_Zs;destruct(Z.ltb_spec(Zs x) (Zs limit));intros[= <-]NZ;[|congruence].
pose proof(signed_index_Z x);pose proof(signed_index_Z limit);lia.
Qed.
Lemma Ye7h limit:
Ye5 limit-Ye5(n2w 0)<=w2n limit.
Proof.
pose proof(signed_index_Z limit)as L;change(Ye5(n2w 0))with(INT_MIN 64).
unfold Zs in L;destruct(N.leb_spec(INT_MIN 64) (w2n limit));lia.
Qed.
Section Scan.
Context {F:Type}.
Variable root:prog 64.
Variable start:state 64 F.
Variable i upper:panLang.varname.
Variable body:prog 64.
Let g:=Ye7f i upper.
Let loop:=While g body.
Variable price:N.
Variable ready:state 64 F->Prop.
Hypothesis tick_ready:forall st,ready st ->ready(dec_clock st).
Hypothesis repeat_ready:forall st u,mapped st ->ready st ->evaluate(body,dec_clock st)=(None,u) ->ready u.
Hypothesis advance:nested_stride i body=Some 1.
Hypothesis preserve:nested_stride upper body=Some 0.
Lemma Ye7i(s t:state 64 F)x bound r k:
reached root start loop s ->mapped s ->ready s ->Ya s i x ->Ya s upper bound ->
(forall st v,reached root start body st ->mapped st ->ready st ->Ya st i v ->Ya st upper bound ->
Ye5 v<Ye5 bound ->forall result finish j,evaluate(body,st)=(result,finish) ->
result<>Some TimeOut ->source_work YI body st=Some j ->j<=price) ->
evaluate(loop,s)=(r,t) ->r<>Some TimeOut ->source_work YI loop s=Some k ->
k<=YI loop+(YI loop+price)*(Ye5 bound-Ye5 x).
Proof.
intros Reach M Initial Index Upper Pay E Good W.
set(inv:=fun st:state 64 F=>fun n:N=>exists v,Ya st i v/\ Ya st upper bound/\
reached root start loop st/\ mapped st/\ ready st/\ n=Ye5 bound-Ye5 v).
eapply(Ynt YI g body inv price);[|exists x;exact(conj Index(conj Upper(conj Reach(conj M(conj Initial eq_refl)))))|exact E|exact Good|exact W].
intros st n v res u(idx&Idx&Up&Here&Map&Ready& ->)Test NZ Fuel Run OK.
pose proof(Ye7g _ _ _ _ _ _ Idx Up Test NZ)as Lt.
pose proof(YhS _ _ _ advance(dec_clock st)idx Idx)as Next.
pose proof(YhS _ _ _ preserve(dec_clock st)bound Up)as Held.
rewrite Run in Next,Held;rewrite(proj1 WORD_ADD_0)in Held.
assert(Step:Ye5(idx+n2w 1)%w=Ye5 idx+1).
{ apply(YQ7 _ 1(Ye5 bound));[exact Lt|].
assert(Ye5 bound<dimword 64)by(apply N.mod_lt;discriminate);lia. }
split.
- intros j J;exact(Pay(dec_clock st)idx(reached_child _ _ _ _ _ _ Here(while_body_run _ _ _ _ Test NZ ltac:(lia)))Map(tick_ready _ Ready)Idx Up Lt res u j Run OK J).
- destruct res as[res|];[destruct res|];try solve[lia|contradiction].
all:exists(Ye5 bound-Ye5(idx+n2w 1)%w);split;[rewrite Step;lia|].
all:exists(idx+n2w 1)%w;split;[exact Next|];split;[exact Held|];split;
[eapply reached_child;[exact Here|eapply while_next_run;[exact Test|exact NZ|lia|exact Run|auto]]|
split;[exact(YQ _ _ _ _ Run Map)|split;[exact(repeat_ready _ _ Map Ready Run)|reflexivity]]].
Qed.
End Scan.
End Qas8.

Module QnM.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QaE Qc7 Qat Qc2 QT QN QQ QbW Qnn.
Open Scope N_scope.

Import Qav Qc9 QbS QBr.
Import Ast.
Import QxH QbK QoW QcV QBB Qa0Y QpD.
Local Opaque Yi.
Import Qa3I QAq Qa3L QCf QuO Qa5j Qas8 Qa5f Qa5i Qa5h QkJ QdY QaN QU Qc5 Qdj QaH QaG QaZ QY.
Fixpoint declarations_for key(p:prog 64) :list(prog 64) :=
match p with Dec k _ _ b=>if decide(k=key)then p::declarations_for key b else declarations_for key b
|DecCall _ _ _ _ b|While _ b|Call(Some(_,Some(_,(_,b))))_ _=>declarations_for key b
|Seq a b|If _ a b=>declarations_for key a++declarations_for key b
|_=>[]end.
Definition YgL:=List.hd Skip(declarations_for(strlit "icap") (Yh guestFn_update_builder_from_tx)).
Definition Yi5:=match YgL with Dec _ _ _(Dec _ _ _(While _ b))=>b|_=>Skip end.
Definition Ye7j:=Ye7f(strlit "j") (strlit "icap").
Definition Ye7k:=While Ye7j Yi5.
Example storage_scan_shape:YgL=
Dec(strlit "icap")One(panLang.Load One(increment(strlit "inner") (n2w 24)))
(Dec(strlit "j")One(panLang.Const(n2w 0))Ye7k).
Proof. reflexivity. Qed.
Definition Ye7l:=Ymv YatI 0 Yi5.
Import Qa5b QJ.
Example storage_scan_checks:
(nested_stride(strlit "j")Yi5,nested_stride(strlit "icap")Yi5,
arena_check YS8 Yi5)=(Some 1,Some 0,true).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi YaX builder_table YS8 Yi5.




Definition Ye7m n count:=
YI YgL+2+(YI Ye7k+(YI Ye7k+n)*count).
Lemma YOJ {F} (s:state 64 F)name tab pos v:
Ya s name tab ->Yan s tab 24 pos ->
eval s(panLang.Load One(increment name(n2w 24)))=Some v ->v=ValWord pos.
Proof.
intros Tab[_ Cell]E;cbn[eval]in E;rewrite(Ybd _ _ _(n2w 24)Tab)in E.
cbn[ValWord mem_load mem_load_f]in E;destruct(is_wf_shape _ _)in E;try discriminate E.
destruct(classical_dec _)in E;try discriminate E;unfold Yj in Cell;rewrite Cell in E;injection E;auto.
Qed.
Definition Ye7n {F} (s:state 64 F)key limit:=
exists tab pos,Ya s key tab/\ Yan s tab 24 pos/\ w2n pos<=limit.
End QnM.

Module QhV.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QaE Qc7 Qat Qc2 QT QN QQ QbW Qnn.
Open Scope N_scope.

Import Qav Qc9 QbS QBr.
Import Ast.
Import QxH QbK QoW QcV QBB Qa0Y QpD.
Local Opaque Yi.
Import Qa3I QAq Qa3L QCf QuO Qa5j Qas8 Qa5f Qa5i Qa5h QkJ QdY QaN QU Qc5 Qdj QaH QaG QaZ QnM Qvx QJ Qa5b Qa5g.
Definition Ye7o:=39574808182400116173612634423837770635795690903279918597762178438791.
Definition Ye7p:=Ye7m Ye7o(YDJ 32).
Definition Ye7q(p:prog 64) :=match p with
|Dec key _ _ _=>if decide(key=strlit "icap")then Some Ye7p else None
|_=>None end.
Definition YVw:=List.hd Skip(declarations_for(strlit "cap") (Yh guestFn_update_builder_from_tx)).
Definition YdC:=match YVw with Dec _ _ _(Dec _ _ _(Seq(While _ b)_))=>b|_=>Skip end.
Definition Yb3:=match YVw with Dec _ _ _(Dec _ _ _(Seq _ q))=>q|_=>Skip end.
Definition Ys2:=match Yb3 with Dec _ _ _ p=>p|_=>Skip end.
Definition YCX:=match Ys2 with Seq _(Seq _(Seq(While _ b)_))=>b|_=>Skip end.
Definition outer_guard:=Ye7f(strlit "i") (strlit "cap").
Definition Ye7r:=region_quote Ye7q(fun _ _=>None)YatI.
Definition Ye7s b:= (nested_stride(strlit "i")b,nested_stride(strlit "cap")b,arena_check YS8 b).
Example builder_outer_controls: (Ye7s YdC,Ye7s YCX) =
((Some 1,Some 0,true),(Some 1,Some 0,true)).
Proof. vm_compute;reflexivity. Qed.
Definition Ye7t {F} (s:state 64 F)key size stride:=
exists tab keys nodes order pos cap,Ya s key tab/\ YdE s tab keys nodes order pos size stride cap.
Definition Ye7u {F} root(start:state 64 F)p key size stride:=
forall st,reached root start p st ->mapped st ->Y8 st ->Ye7t st key size stride.
Record builder_tables {F} root(start:state 64 F) :Prop:= {
account_rows_layout:Ye7u root start YVw(strlit "aw")20 24;
outer_rows_layout:Ye7u root start Ys2(strlit "outer")20 24;
inner_rows_layout:Ye7u root start YgL(strlit "inner")32 32 }.

Definition count_at_site {F} root(start:state 64 F)p key limit:=
forall st,reached root start p st ->mapped st ->Y8 st ->Ye7n st key limit.
Record builder_counts {F} root(start:state 64 F) :Prop:= {
account_count_bound:count_at_site root start YVw(strlit "aw") (YDJ 24);
outer_count_bound:count_at_site root start Ys2(strlit "outer") (YDJ 24);
inner_count_bound:count_at_site root start YgL(strlit "inner") (YDJ 32) }.









Local Opaque YdC YCX region_quote Ye7q Ye7p.







Definition account_row_work:=4971464577897956904444706464591755261817862782776706785066877.
Definition Ye7v:=138323887874342188455935734082553391652535524425380038758746851950376662625.
End QhV.

Module QI5.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QaE Qc7 Qat Qc2 QT QN QQ QbW Qnn.
Open Scope N_scope.

Import Qav Qc9 QbS QBr.
Import Ast.
Import QxH QbK QoW QcV QBB Qa0Y QpD.
Local Opaque Yi.
Import Qa3I QAq Qa3L QCf QuO Qa5j Qas8 Qa5f Qa5i Qa5h QkJ QdY QaN QU Qc5 Qdj QaH QaG QaZ QnM Qvx QJ Qa5b Qa5g QhV QGz.
Definition Ye7w row limit b:=YI(While outer_guard b)+(YI(While outer_guard b)+row)*limit.
Lemma Ye7x {F} root(start s:state 64 F)b q pos row last limit:
Ye7s b=(Some 1,Some 0,true) ->
YDx(YQT root start)b row ->YDx(YQT root start)q last ->
reached root start(Seq(While outer_guard b)q)s ->mapped s ->Y8 s ->
Ya s(strlit "i") (n2w 0) ->Ya s(strlit "cap")pos ->w2n pos<=limit ->
YbL s(Seq(While outer_guard b)q) (1+(Ye7w row limit b+last)).
Proof.
intros Check Body Tail R M A Zero Upper Fit.
set(loop:=While outer_guard b).
assert(S:arena_check YS8 b=true)by exact(f_equal snd Check).
pose proof(YvZ _(@Yatk F)b S)as Effect.
apply Yzh.
- intros r t k Run Good W;unfold Ye7w.
eapply N.le_trans;[|apply N.add_le_mono_l,N.mul_le_mono_l;exact(N.le_trans _ _ _(Ye7h pos)Fit)].
eapply(@Ye7i F root start(strlit "i") (strlit "cap")b row(@Y8 F)).
+intros;assumption.
+intros st u Map Ordered B;exact(Effect(dec_clock st)u None Map Ordered B I).
+exact(f_equal(fun x=>fst(fst x))Check).
+exact(f_equal(fun x=>snd(fst x))Check).
+exact(reached_child _ _ _ _ _ _ R(seq_left_run _ _ _)).
+exact M.
+exact A.
+exact Zero.
+exact Upper.
+intros st v Rc Map Ordered _ _ _ r' t' j;exact(Body st r' t' j(conj Rc Ordered)Map).
+exact Run.
+exact Good.
+exact W.
- intros u Run r t k;apply(Tail u r t k);[split|exact(YQ _ _ _ _ Run M)].
+exact(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ Run)).
+exact(YaD8 _ _ Effect s u None M A Run I).
Qed.
Definition Ye7y:prog 64:=panLang.Return(panLang.Const(n2w 0)).
Definition Ye7z key:exp 64:=panLang.Load One(increment key(n2w 24)).
Definition Ye80:prog 64:=Assign Local(strlit "cap") (Ye7z(strlit "outer")).
Definition Ye81:prog 64:=Assign Local(strlit "i") (panLang.Const(n2w 0)).
Definition Ye82:=Seq(While outer_guard YCX)Ye7y.
Example prep_shape:Ys2=Seq Ye80(Seq Ye81 Ye82).
Proof. reflexivity. Qed.
Definition Ye83:=1+(YI Ye80+
(1+(YI Ye81+(1+(Ye7w Ye7v(YDJ 24)YCX+YI Ye7y))))).
Local Opaque Yi YS8 YCX YdC.
Local Opaque Ye7l Ye7r Ye7o Ye7v account_row_work.
Lemma Ye84 {F} root(start:state 64 F):
YDx(YQT root start)Ye7y(YI Ye7y).
Proof. intros s r t k _ _ _ _ W;rewrite Ybb in W;cbn[Ye7y work_layer]in W;injection W as<-;reflexivity. Qed.
End QI5.

Module Qas9.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QaE Qc7 Qat Qc2 QT QN QQ QbW Qnn.
Open Scope N_scope.

Import Qav Qc9 QbS QBr.
Import Ast.
Import QxH QbK QoW QcV QBB Qa0Y QpD.
Local Opaque Yi.
Import Qa3I QAq Qa3L QCf QuO Qa5j Qas8 Qa5f Qa5i Qa5h QkJ QdY QaN QU Qc5 Qdj QaH QaG QaZ QnM Qvx QJ Qa5b Qa5g QhV QGz QI5 QWk.
Definition Ye85:exp 64:=panLang.Load One(Op asm.Add[Var Global(strlit "ts");panLang.Const(n2w 32)]).
Example storage_tail_shape:Yb3=Dec(strlit "outer")One Ye85 Ys2.
Proof. reflexivity. Qed.
Definition Ye86:=YI Yb3+Ye83.


Definition Ye87:=Dec(strlit "i")One(panLang.Const(n2w 0)) (Seq(While outer_guard YdC)Yb3).
Example account_scan_shape:YVw=Dec(strlit "cap")One(Ye7z(strlit "aw"))Ye87.
Proof. reflexivity. Qed.


Local Opaque Ye7r YdC account_row_work region_quote Ye86.


Definition Ye88:exp 64:=panLang.Load One(Op asm.Add[Var Global(strlit "ts");panLang.Const(n2w 16)]).
Definition Ye89:=Dec(strlit "aw")One Ye88 YVw.
Definition YpV:=Yh guestFn_update_builder_from_tx.
Example builder_entry_shape:YpV=Dec(strlit "idx")One(Var Global(strlit "bal_index"))Ye89.
Proof. reflexivity. Qed.
End Qas9.

Module QZY.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qjn QjD Qc5 QN QT QJ Qaf Qax QFJ QU Qaa QY Qbl.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_merge_tx_into_block).
Import asm.
Import Qaqf QWv QaH QDi Qak Qbx QarT QLL QfF QdT Qay Qbg Qdb.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QWw QarY QaQ QaW QDi Qaq QZ QaB Qay Qah QhV QI5 Qas9 QaZ QaN Qhm QnM Qjw QFJ Qac.
Lemma Ye8A {F}(s t:state 64 F)tx tab rv:
FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->Yan s tx 32 tab ->
Yj s tab 24=Word(n2w 0) ->evaluate(Yb3,s)=(Some(panSem.Return rv),t) ->
Yl t=Yl s.
Proof.
intros Ts Slot Count Run;rewrite storage_tail_shape in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&u&Read&Prep& ->).
change(eval s(Ye6F "ts" 32)=Some v)in Read;rewrite(Ye6G s "ts" tx 32 tab Ts Slot)in Read;injection Read as<-.
rewrite prep_shape in Prep.
destruct(YaD Ye80 _ _ _ _ eq_refl Prep)as(mid&AssignCap&Tail).
rewrite evaluate_eqn in AssignCap;cbn[Ye80 evaluate_body]in AssignCap.
lazymatch type of AssignCap with context[eval ?st ?exp]=>destruct(eval st exp)as[c|]eqn:LoadedValue;[|discriminate AssignCap];
assert(O:Ya st(strlit "outer")tab)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity)end.
unfold Ye7z in LoadedValue;cbn[eval]in LoadedValue;rewrite(Ybd _ _ _(n2w 24)O)in LoadedValue.
change(mem_load One(tab+n2w 24)%w(memaddrs s)(memory s)(structs s)=Some c)in LoadedValue.
cbn[mem_load mem_load_f]in LoadedValue;destruct(classical_dec _)in LoadedValue;[|discriminate LoadedValue].
unfold Yj in Count;cbn[set_var set_locals memory]in LoadedValue;rewrite Count in LoadedValue;injection LoadedValue as<-.
destruct(is_valid_value _ _ _ _)in AssignCap;[injection AssignCap as<-|discriminate AssignCap].
destruct(YaD Ye81 _ _ _ _ eq_refl Tail)as(last&Reset&Finish).
rewrite evaluate_eqn in Reset;cbn[Ye81 evaluate_body eval]in Reset;destruct(is_valid_value _ _ _ _)in Reset;[injection Reset as<-|discriminate Reset].
unfold Ye82 in Finish;rewrite evaluate_eqn in Finish;cbn[evaluate_body]in Finish;rewrite fix_clock_evaluate in Finish.
rewrite(evaluate_eqn(While _ _))in Finish;cbn[evaluate_body outer_guard Qas8.Ye7f eval set_var set_locals locals]in Finish;rewrite !FLOOKUP_UPDATE in Finish;cbn[negb]in Finish.
rewrite evaluate_eqn in Finish;injection Finish as _<-;reflexivity.
Qed.
End QZY.

Module QasA.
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
Import QeK Qaq Qek Qno Qgb Ql2 Qan QcE Q7D Q8B QHj QfL Q73 QkZ Q4K Q8C QaYE Q2G QMB Q4U QjY Qc1 QaM Qai Qa9 Qby Qaf QG Qau Qq4 Qou QaZH Qd6 Qg9 QZ Qcr QeE QaC QaZK QaZL QdS QaQ QbQ QaW QaO QaZM QbA QaZN Qa5 Qas QDi Qdc Qf3 QqZ Qah Qgm Qb2 QgO Qaad Qaae QiX Qab Qaai Qaak Qay Qak QY QAa Qbo Qa1 QRg QVj Qaaj Qbg Qag QbL QgB QCU QiL Qcw QaV Qaa Qn4.
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Local Abbreviation keyexp:=(Var Local(strlit "addr"):exp 64).
Local Abbreviation one:=(Const(n2w 1):exp 64).
Lemma Ye8B {F}(s t:state 64 F)bo arr idx w addr rv:mapped s ->withdrawal_tables s bo arr idx w ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->
evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return rv),t) ->withdrawal_tables t bo arr idx w.
Proof.
intros M W Lo Hi A Run;destruct(YaD(YDV BlockRead keyexp one)_ s t rv eq_refl Run)as(u&SetIt&End).
apply(YAs u t _ _ _ _(YjD _ _ _ _ End));exact(Yd4i s u bo arr idx w BlockRead keyexp one addr(n2w 1)M W Lo Hi A eq_refl SetIt).
Qed.
Theorem Ye8C {F}(s t:state 64 F)bo arr idx w addr rv:
mapped s ->withdrawal_tables s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->
(forall en last v,reached opt s after_block_read en ->withdrawal_tables en bo arr idx w ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->withdrawal_tables last bo arr idx w) ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->withdrawal_tables t bo arr idx w.
Proof.
intros M W Lo Hi A Witness Run.
destruct(YaD(YdX 8 "addr")_ s t rv eq_refl Run)as(u&Mark&Tail).
pose proof(Yd4i s u bo arr idx w TransactionRead keyexp one addr(n2w 1)M W Lo Hi A eq_refl Mark)as U.
assert(Au:Ya u(strlit "addr")addr)by(unfold Ya;rewrite(YhE _ _ _ _ Mark);exact A).
assert(Here:reached opt s(YmO opt)u)by(eapply reached_child;[constructor 1|apply seq_right_run;exact Mark]).
pose proof(YQ _ _ _ _ Mark M)as Mu.
destruct(Yd4n _ _ _ _ addr rv Here(proj1 Mu)Au Tail)as[Frame|(m&z&fin&v&Frame&Key&Again&Block&Rest&Final)].
- exact(YAs u t _ _ _ _ Frame U).
- assert(Mm:mapped m)by(change(mapped(Yl m));rewrite Frame;exact Mu).
pose proof(Yd4i m z bo arr idx w TransactionRead keyexp one addr(n2w 1)Mm(YAs u m _ _ _ _ Frame U)Lo Hi Key eq_refl Again)as Zt.
assert(Az:Ya z(strlit "addr")addr)by(unfold Ya;rewrite(YhE _ _ _ _ Again);exact Key).
pose proof(YQ _ _ _ _ Again Mm)as Mz.
destruct(Yph _ _ _ _ addr v Block(proj1 Mz)Az Rest)as[Same|(en&f&before&last&r&Site&Entry&Ae&Record&Exit&Ab&Visit&End&Last)].
+exact(YAs z t _ _ _ _(eq_trans Final Same)Zt).
+assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Mz).
pose proof(Ye8B en f bo arr idx w addr r Me(YAs z en _ _ _ _ Entry Zt)Lo Hi Ae Record)as Ft.
pose proof(YaO _ _ _ _ Visit)as Time;rewrite Run,End in Time.
exact(YAs last t _ _ _ _(eq_trans Final Last)(Witness before last v Visit(YAs f before _ _ _ _ Exit Ft)End Time)).
Qed.
End QasA.

Module Quw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qan Qc8 QcE Qx8 Qjp QdJ Qdm QaT QeL QbE QaB Qxt QwX QpM QqF Qq2 Qfs Qbk Qnd.
Local Opaque functions keeps_key Qah.entry_ok YDY forallb.
Import QQl QcB Qjb Qh8 Qj0 QAx Qg9 QbV.
Theorem YEf input ctxt s0 k out p u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out p u ->Ycvd u YaH 64.
Proof.
intros D start At Later;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct output_init_after_tail as(Closed&Good&Bad).
destruct(Yfm _ _ _ Closed _ _ _ _ C Good Bad At)as(q&st&K&Reach&Sub).
pose proof(Yc5 Yd3 _ _ _ _ C Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(Ycww input ctxt s0 k st D Reach)as(bs&ptr&B&P&Fit).
pose proof(Yn _ _ _ _ _ _ Sub Later)as Full;pose proof(YP _ _ C _ _ Reach)as Cs.
assert(Stable:keeps_key YaH YsP Yem=true)by(vm_compute;reflexivity).
exists bs,ptr;split;[rewrite(proj2(Yak _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)Full));exact B|split;[rewrite(proj2(Yak _ _(proj1 nibble_key_checked)_ _ _ _ Cs Stable Full));exact P|exact Fit]].
Qed.
End Quw.

Module QasB.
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
Import QeK Qaq Qek Qno Qgb Ql2 Qan QcE Q7D Q8B QHj QfL Q73 QkZ Q4K Q8C QaYE Q2G QMB Q4U QjY Qc1 QaM Qai Qa9 Qby Qaf QG Qau Qq4 Qou QaZH Qd6 Qg9 QZ Qcr QeE QaC QaZK QaZL QdS QaQ QbQ QaW QaO QaZM QbA QaZN Qa5 Qas QDi Qdc Qf3 QqZ Qah Qgm Qb2 QgO Qaad Qaae QiX Qab Qaai Qaak Qay Qak QY QAa Qbo Qa1 QRg QVj Qaaj Qbg Qag QbL QgB QCU QiL Qcw QaV Qaa Qn4 QfQ Qao Qcs Qcv Qdy Qcq Qf7 Qgg QaZD.
Import SourceSemantics.
Import QcB Qkc QasA Quw QbV Qaj.
Local Opaque guestAst Yi.
Theorem Ye8D input ctxt s0 k out s t bo arr idx w addr lower rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out(Yh guestFn_get_account_optional)s ->
withdrawal_tables s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->withdrawal_tables t bo arr idx w.
Proof.
intros D start Out Site St Order Lo Hi A U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
apply(Ye8C s t bo arr idx w addr rv(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out Site))St Lo Hi A);[|exact Run].
intros en last v Here W End Ct;pose proof(Yn _ _ _ _ _ _ Site Here)as Visit.
destruct(YEf input ctxt s0 k out _ en D Out Visit)as(bs&nib&B&Nib&Above).
pose proof W as(hp&a&d&e&H&Al&Top&Sk&J&Cap&Bs&_);rewrite Bs in B;injection B as<-.
exact(Yd4o input ctxt s0 k en last bo arr idx w nib lower v D(Yn _ _ _ _ _ _ Out Visit)W Order Nib Above U P End ltac:(lia)).
Qed.
End QasB.

Module QDG.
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
Import QeK Qaq Qek Qno Qgb Ql2 Qan QcE Q7D Q8B QHj QfL Q73 QkZ Q4K Q8C QaYE Q2G QMB Q4U QjY Qc1 QaM Qai Qa9 Qby Qaf QG Qau Qq4 Qou QaZH Qd6 Qg9 QZ Qcr QeE QaC QaZK QaZL QdS QaQ QbQ QaW QaO QaZM QbA QaZN Qa5 Qas QDi Qdc Qf3 QqZ Qah Qgm Qb2 QgO Qaad Qaae QiX Qab Qaai Qaak Qay Qak QY QAa Qbo Qa1 QRg QVj Qaaj Qbg Qag QbL QgB QCU QiL Qcw QaV Qaa Qn4 QfQ Qao Qcs Qcv Qdy Qcq Qf7 Qgg QaZD.
Import SourceSemantics.
Import QcB Qqd QzF.
Definition empty_account_family(f:mlstring):=existsb(fun g=>bool_decide(f=strlit g))["acct_empty";"acct_new";"alloc";"trap_with"].
Example empty_withdrawal_globals:forallb(fun k=>forallb(Qah.entry_ok k empty_account_family)(functions guestAst)&&keeps_key k empty_account_family Ygf)YwA=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Ye8E {F}(start s t:state 64 F)bo arr idx w:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ygf s ->
withdrawal_tables s bo arr idx w ->evaluate(Ygf,s)=(None,t) ->withdrawal_tables t bo arr idx w.
Proof.
intros M Base Site St Run;pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof St as(hp&a&d&e&Hp&Al&Hi&Sk&J&Cap&Bs&Ts&Low&Key&Past&Gap&Fit&Floor&Bgap&Btend&Lr&Lw&Ls&End&_).
assert(Range:Ygd s).
{ exists hp;split;[exact Hp|unfold Ytn;change(w2n hp<=scratchStart)in Hi;assert(sourceBase<=w2n YG)by(vm_compute;discriminate);split;[lia|exact(conj Hi Al)]]. }
destruct(Yv5 QG.entry_call start 0(proj1 M)Base(Yvo start M Base)(Ygf,s)Site eq_refl _ _ Run Logic.I(N.le_0_l _)Range)as(next&Pt&_&Top&Align).
destruct(Yc1 s t(Some(strlit "a"))(strlit "acct_empty")[]Run)as(pc&ls&rt&rv&z& (vs&Args&Look&Nz) &Body&Frame&L).
rewrite(proj1 Ms)in Look;destruct(YbVj(w2n hp)(strlit "acct_empty")eq_refl vs pc ls rt Look(dec_clock s)z _ Ms ltac:(exists hp;split;[exact Hp|lia])Body)as(other&Pn&Size&Bound).
assert(Pt':Yo t other)by(change(Yo(Yl t)other);rewrite Frame;exact Pn).
unfold Yo in Pt';rewrite Pt in Pt';injection Pt' as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(Yd4N s t bo arr idx w hp next St Hp Pt Align(conj Size Bound));try assumption.
- intros key In;pose proof empty_withdrawal_globals as All;rewrite forallb_forall in All;specialize(All key In);apply andb_true_iff in All as(OK&Check);exact(Yap _ _ OK(_,s)(proj1 Ms)Check _ _ Run).
- intros x Old _;apply(YcaS s t hp Ms Hp Hi Run);lia.
Qed.
End QDG.

Module QH8.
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
Import Qak Qaa QN QT QU QaB QQ Qbc QV0 QV1 Q2n Qfo QFu Qaw Qnu QZ Qc5 QbL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QLF QaNy QaO1 Qae Qad QaD Qa0 QaZ7 QaS2 QaB QZ Qq4 Q4K QMB QU Qam QaZ8 QaH QaZB QaYa QaYd QaNR QaYN QkZ Q2G QaYE QG QJ Qaf Qay Qdb Qab QaZE Qf3 Qou Qd6 QaNj.
Lemma Ye8F {F}(s t:state 64 F)bo arr idx:
memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
YIH s bo arr idx ->YIH t bo arr idx.
Proof.
intros W G D B(hp&buf&bs&tab&H&Sk&Lo&Gap&Fields&Rows).
exists hp,buf,bs,tab;split;[unfold Yo;rewrite G;exact H|split;[rewrite G;exact Sk|split;[exact Lo|split;[exact Gap|split]]]].
- exact(YcxH s t bo _ _ G W D Fields).
- apply(YcTS s t hp bs tab _ Rows);try assumption;intros;now rewrite ?G,?W.
Qed.


Lemma Ye8G {F}(s t:state 64 F)bo arr idx rv:
mapped s ->YIH s bo arr idx ->w2n idx<8 ->
evaluate(Yh guestFn_requests_append,s)=(Some(panSem.Return rv),t) ->
YIH t bo arr(idx+n2w 1)%w.
Proof.
intros M(hp&buf&bs&tab&H&Sk&Lo&Gap& (B&BoEnd& (old&Ptr&Fit&Hi) &Fields) &Rows)Count Run.
unfold Yo in H;rewrite H in Ptr;injection Ptr as<-.
destruct(Fields 56 arr(or_introl eq_refl))as(_&A).
destruct(Fields 64 idx(or_intror(or_introl eq_refl)))as(_&I).
destruct(Ycyy s t rv Run)as(len&Len).
destruct(Ycyt s t hp bo arr idx bs tab(YKd buf bo arr)len rv M H Hi Len B A I ltac:(lia)Fit Count
(or_intror(or_introl(conj eq_refl eq_refl))) (or_intror(or_intror(conj eq_refl eq_refl)))Rows Run)as(next&Hp&Size&G&Inc&Addr&Kept).
exists next,buf,bs,tab;split;[exact Hp|split;[rewrite G,FLOOKUP_UPDATE;exact Sk|split;[exact Lo|split;[exact Gap|split;[|exact Kept]]]]].
split;[rewrite G,FLOOKUP_UPDATE;exact B|split;[exact BoEnd|split;[exists next;split;[exact Hp|lia]|]]].
intros j v[E|[E|[]]];inversion E;subst;split;first[lia|assumption].
Qed.
End QH8.

Module QasC.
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
Import QT QU QaK QaZ QN QbL Qbc Qt6 QqA Qdl Qa0 QZ Qay.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qo0 Qbc Qat QaE Qy7 Qc9 Qyo Qn8 QgM Qec Qak QY Qgv Qbo QaN QaB QQ Qag Qah.
Definition Ye8H k(off:N):exp 64:=if off=?0 then Var Local(strlit k)else Op Add[Var Local(strlit k);Const(n2w off)].
Definition Ye8I:list(N*N*N):=[(0,192,48);(48,288,32);(80,352,8);(88,416,96);(184,544,8)].
Definition Ye8J(chunk:N*N*N):prog 64:=let '(dst,src,len):=chunk in
copy_call(Ye8H "out" dst)(Ye8H "data" src)(Const(n2w len)).
Definition Ye8K chunks:prog 64:=List.fold_right(fun c q=>Seq(Ye8J c)q)(panLang.Return(Const(n2w 0)))chunks.
Lemma Ye8L {F}(s:state 64 F)k off base:
Ya s(strlit k)base ->eval s(Ye8H k off)=Some(ValWord(base+n2w off)%w).
Proof.
intros V;unfold Ye8H;destruct(off=?0)eqn:E.
- apply N.eqb_eq in E;subst;rewrite(proj1 WORD_ADD_0);exact V.
- cbn[eval extra.OPT_MMAP];unfold Ya in V;rewrite V;change(Some(ValWord(base+(n2w off+n2w 0))%w)=Some(ValWord(base+n2w off)%w));rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Theorem Ye8M {F} chunks(s t:state 64 F)out rv:
Forall(fun c:N*N*N=>fst(fst c)<192/\fst(fst c)+snd c<=192)chunks ->
code s=Yi ->Ya s(strlit "out")out ->w2n out+192<=dimword 64 ->
evaluate(Ye8K chunks,s)=(Some(panSem.Return rv),t) ->YdH s t(w2n out)192.
Proof.
intros Valid;revert s;induction Valid as[|[[dst src]len]more Fits All IH];intros s C Out Room Run.
- change(evaluate(panLang.Return(Const(n2w 0)),s)=(Some(panSem.Return rv),t))in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;injection Run as _<-;unfold YdH;intros;reflexivity.
- cbn[fst snd]in Fits.
destruct(YaD(Ye8J(dst,src,len))(Ye8K more)s t rv eq_refl Run)as(u&Copy&Tail).
assert(Off:w2n(out+n2w dst)%w=w2n out+dst).
{ apply Yq;lia. }
destruct(Qgv.copy_call_range s u(Ye8H "out" dst)(Ye8H "data" src)(Const(n2w len))_ len C(Ye8L s "out" dst out Out)eq_refl
ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(rewrite Off;lia)Copy)as(L&Write).
pose proof(IH u(eq_trans(evaluate_code_invariant _ _ _ _ Copy)C)ltac:(unfold Ya;rewrite L;exact Out)Room Tail)as Rest.
intros a Away;rewrite Rest by exact Away;apply Write;rewrite Off;destruct Away;[left|right];lia.
Qed.
End QasC.

Module QasD.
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
Import QT QU QaK QaZ QN QbL Qbc Qt6 QqA Qdl Qa0 QZ Qay.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qo0 Qbc Qat QaE Qy7 Qc9 Qyo Qn8 QgM Qec QY QasC QdI QiZ Qbg Qag QaP Qak QKg QJ Qaf QgB Qaw Qbf Qad Qae QaB Qac.
Definition deposit_effect {F}(s t:state 64 F)(out:word 64):=globals t=globals s/\YdH s t(w2n out)192.
Definition Ye8N(p:prog 64):=forall F(s t:state 64 F)hp out rv,code s=Yi ->Yo s hp ->
Ya s(strlit "mark")hp ->Ya s(strlit "out")out ->w2n out+192<=dimword 64 ->
evaluate(p,s)=(Some(panSem.Return rv),t) ->deposit_effect s t out.
Lemma Ye8O {F}(s t u z:state 64 F)out:
Yy u=Yy s ->Yy t=Yy z ->deposit_effect u z out ->deposit_effect s t out.
Proof. intros A B(G&W);injection A as Mu Gu;injection B as Mt Gt;split;[congruence|intros a L;rewrite Mt,<-Mu;exact(W a L)]. Qed.
Lemma Ye8P p q:arithmetic_read_only(arithmetic_reader 8)p=true ->
framed(strlit "mark")p=true ->framed(strlit "out")p=true ->Ye8N q ->Ye8N(Seq p q).
Proof.
intros Read Mark Output Tail F s t hp out rv C H K O Room Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(p,s))as[[r|]u]eqn:Left;pose proof(Ydk _(YbQ 8)p Read s u _ C Left)as Data.
- injection Run as -> <-;injection Data as Mu Gu;split;[exact Gu|intros a _;rewrite Mu;reflexivity].
- apply(Ye8O s t u t out Data eq_refl);apply(Tail F u t hp out rv(eq_trans(evaluate_code_invariant _ _ _ _ Left)C)).
+unfold Yo;rewrite(f_equal snd Data:globals u=globals s);exact H.
+unfold Ya;rewrite(Ybk _ _ Mark _ _ _ Left Logic.I);exact K.
+unfold Ya;rewrite(Ybk _ _ Output _ _ _ Left Logic.I);exact O.
+exact Room.
+exact Run.
Qed.
Lemma Ye8Q key sh e q:key<>strlit "mark" ->key<>strlit "out" ->Ye8N q ->Ye8N(Dec key sh e q).
Proof.
intros X Y Tail F s t hp out rv C H K O Room Run.
destruct(Yd48 _ _ _ _ _ _ _ _ _(reached_root _ _)Run)as(v&last&At&Body&Close).
apply(Ye8O s t(set_var key v s)last out eq_refl(f_equal(@Yy F)Close)).
apply(Tail F(set_var key v s)last hp out rv C H);try assumption;unfold Ya,set_var;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Lemma Ye8R key sh f args q:key<>strlit "mark" ->key<>strlit "out" ->arithmetic_reader 8 f=true ->
Ye8N q ->Ye8N(DecCall key sh f args q).
Proof.
intros X Y Allowed Tail F s t hp out rv C H K O Room Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&v&z&last&Args&Look&Call&Body& ->).
rewrite C in Look;pose proof(YbQ 8 f Allowed vs pc ls rt Look(set_locals ls(dec_clock s))z _ C Call)as Data.
set(mid:=set_var key v(set_locals(locals s)z))in*.
assert(M:Yy mid=Yy s)by exact Data.
apply(Ye8O s _ mid last out M eq_refl).
apply(Tail F mid last hp out rv(eq_trans(evaluate_code_invariant _ _ _ _ Call)C)).
- unfold Yo;rewrite(f_equal snd M:globals mid=globals s);exact H.
- unfold mid,Ya,set_var;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- unfold mid,Ya,set_var;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- exact Room.
- exact Body.
Qed.
End QasD.

Module QasE.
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
Import Qak Qaa QN QT QU QaB QQ Qbc QV0 QV1 Q2n Qfo QFu Qaw Qnu QZ Qc5 QbL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QaNy QaO1 Qae Qad Qa0 QaZ7 QaS2 Qq4 Q4K QU Qam QaZ8 QaH QaZB QaYa QaYd QaNR QaYN QkZ Q2G QaYE QG QJ Qaf Qay Qdb Qab QaZE Qf3 Qou QaNj QaZJ QZ QY Qd6 QMB Qaaf QLF Qgv Qbf QaD QaB QiZ Qo0 Qbo.

Import QasD Qxd QaP QgB QLF QaD Qaaf Qbf Qaf Qaa Qac QG Qds Qay QaV Qbw Qbg Qag QH8 Qou.
Section ReturningOutput.
Context {F}(start:state 64 F) (lower:N)(bo arr idx:word 64).
Local Abbreviation root:=QG.entry_call.
Local Abbreviation output s:=(YIH s bo arr idx).














End ReturningOutput.
End QasE.

Module QasF.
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
Import QeK Qaq Qek Qno Qgb Ql2 Qan QcE Q7D Q8B QHj QfL Q73 QkZ Q4K Q8C QaYE Q2G QMB Q4U QjY Qc1 QaM Qai Qa9 Qby Qaf QG Qau Qq4 Qou QaZH Qd6 Qg9 QZ Qcr QeE QaC QaZK QaZL QdS QaQ QbQ QaW QaO QaZM QbA QaZN Qa5 Qas QDi Qdc Qf3 QqZ Qah Qgm Qb2 QgO Qaad Qaae QiX Qab Qaai Qaak Qay Qak QY QAa Qbo Qa1 QRg QVj Qaaj Qbg Qag QbL QgB QCU QiL Qcw QaV Qaa Qn4 QfQ Qao Qcs Qcv Qdy Qcq Qf7 Qgg QaZD.
Import SourceSemantics.
Import QcB Qkc QasA Quw QbV Qaj.
Local Opaque guestAst Yi.
Import QasB QDG Qqd Qfd.
Theorem Ye8S input ctxt s0 k out s t bo arr idx w addr lower rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out(Yh guestFn_get_account)s ->
withdrawal_tables s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->withdrawal_tables t bo arr idx w.
Proof.
intros D start Out Site W Order Lo Hi A U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out Site))as Ms.
rewrite YvS in Run,Site.
destruct(YeN _ _ _ _ _ _ _ _ _ _ Site Run)as(vs&pc&ls&rt&v&z&fin&Args&L&Here&Get&Next&Rest&Exit&Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in A;rewrite A in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Z:withdrawal_tables z bo arr idx w).
{ apply(Ye8D input ctxt s0 k out en z bo arr idx w addr lower v D Out Here(YAs s en _ _ _ _ eq_refl W)Order Lo Hi eq_refl U P Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock fin<=clock z)in Le;lia. }
pose proof(YAs z b _ _ _ _ eq_refl Z)as B.
destruct(YaD(If Yqn Ygf Skip)_ b fin rv eq_refl Rest)as(mid&Test&End).
apply(YAs mid t _ _ _ _(eq_trans Exit(YjD _ _ _ _ End))).
destruct(Yqd _ _ _ _ Test)as[(flag&G&Nonzero&Call)| ->];[|exact B].
assert(E:reached Yas out Ygf b).
{ eapply reached_child;[eapply reached_child;[exact Next|apply seq_left_run]|].
pose proof(branch_run _ Ygf Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
exact(Ye8E start b mid bo arr idx w M(Yae _ _ _ D)(Yn _ _ _ _ _ _ Out E)B Call).
Qed.
End QasF.

Module QasG.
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
Import QeK Qaq Qek Qno Qgb Ql2 Qan QcE Q7D Q8B QHj QfL Q73 QkZ Q4K Q8C QaYE Q2G QMB Q4U QjY Qc1 QaM Qai Qa9 Qby Qaf QG Qau Qq4 Qou QaZH Qd6 Qg9 QZ Qcr QeE QaC QaZK QaZL QdS QaQ QbQ QaW QaO QaZM QbA QaZN Qa5 Qas QDi Qdc Qf3 QqZ Qah Qgm Qb2 QgO Qaad Qaae QiX Qab Qaai Qaak Qay Qak QY QAa Qbo Qa1 QRg QVj Qaaj Qbg Qag QbL QgB.
Lemma Ye8T {F}(s t:state 64 F)bo arr idx w ret:mapped s ->withdrawal_tables s bo arr idx w ->
evaluate(Yh guestFn_destroy_storage,s)=(Some(panSem.Return ret),t) ->withdrawal_tables t bo arr idx w.
Proof.
intros M S Run;pose proof(YO9 s t ret M(Yd4d _ _ _ _ _ S)Run)as Data;injection Data as Mem Gl.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_);exact(Yd4f bo arr idx w s t Mem Gl D B S).
Qed.
Lemma Ye8U {F}(s t:state 64 F)bo arr idx w addr ret:mapped s ->withdrawal_tables s bo arr idx w ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->
evaluate(Yh guestFn_destroy_account,s)=(Some(panSem.Return ret),t) ->withdrawal_tables t bo arr idx w.
Proof.
intros M S Lo Hi A Run.
destruct(YaD(Yzk(strlit "destroy_storage")[Var Local(strlit "addr")])_ s t ret eq_refl Run)as(u&Clear&Rest).
destruct(Yd4j s u(strlit "destroy_storage") (Var Local(strlit "addr")) (strlit "addr")(Yh guestFn_destroy_storage)addr(proj1 M)ltac:(vm_compute;reflexivity)A Clear)as(en&fin&v&E&Key&Entry&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
pose proof(YAs fin u _ _ _ _ Exit(Ye8T en fin bo arr idx w v Me(YAs s en _ _ _ _ Entry S)E))as U.
assert(Ku:Ya u(strlit "addr")addr)by(unfold Ya;rewrite(YhE _ _ _ _ Clear);exact A).
destruct(YaD(Yzk(strlit "set_account")[Var Local(strlit "addr");Const(n2w 1)])_ u t ret eq_refl Rest)as(z&SetIt&End).
apply(YAs z t _ _ _ _(YjD _ _ _ _ End));exact(Yd4m u z bo arr idx w addr(n2w 1)(Var Local(strlit "addr"))(Const(n2w 1)) (YQ _ _ _ _ Clear M)U Lo Hi Ku eq_refl SetIt).
Qed.
Theorem Ye8V {F}(s t:state 64 F)bo arr idx w addr val ret:mapped s ->withdrawal_tables s bo arr idx w ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->Ya s(strlit "a")val ->
evaluate(Yh guestFn_modify_state_commit,s)=(Some(panSem.Return ret),t) ->withdrawal_tables t bo arr idx w.
Proof.
intros M S Lo Hi A V Run;destruct(YaD(Yzk(strlit "set_account")[Var Local(strlit "addr");Var Local(strlit "a")])_ s t ret eq_refl Run)as(u&Write&Rest).
pose proof(Yd4m s u bo arr idx w addr val(Var Local(strlit "addr"))(Var Local(strlit "a"))M S Lo Hi A V Write)as U.
pose proof(YQ _ _ _ _ Write M)as Mu.
assert(Au:Ya u(strlit "addr")addr)by(unfold Ya;rewrite(YhE _ _ _ _ Write);exact A).
destruct(Ya8 _ _ _ _ _ _ _ _ Rest)as(vs&pc&ls&sh&v&mid&last&Args&L&Call&Tail& ->).
rewrite(proj1 Mu)in L;lazymatch type of Call with evaluate(_,?en)=_=>pose proof(YbQ 8(strlit "acct_is_empty")ltac:(vm_compute;reflexivity)vs pc ls sh L en mid _(proj1 Mu)Call)as Data end.
injection Data as Mem G;destruct(evaluate_invariants _ _ _ _ Call)as(D&_&B&_).
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Up:withdrawal_tables b bo arr idx w)by(exact(Yd4f bo arr idx w u b Mem G D B U)).
assert(Ab:Ya b(strlit "addr")addr)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Au).
assert(Mb:mapped b)by(exact(YQ _ _ _ _ Call Mu)).
lazymatch type of Tail with evaluate(Seq ?p ?q,_)=_=>destruct(YaD p q b last ret eq_refl Tail)as(z&Test&End)end.
change(withdrawal_tables last bo arr idx w);apply(YAs z last _ _ _ _(YjD _ _ _ _ End)).
destruct(Yqd _ _ _ _ Test)as[(bit&_&_&Destroy)| ->];[|exact Up].
destruct(Yd4j b z(strlit "destroy_account") (Var Local(strlit "addr")) (strlit "addr")(Yh guestFn_destroy_account)addr(proj1 Mb)ltac:(vm_compute;reflexivity)Ab Destroy)as(en&fin&v0&E&Addr&Entry&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Mb).
exact(YAs fin z _ _ _ _ Exit(Ye8U en fin bo arr idx w addr v0 Me(YAs b en _ _ _ _ Entry Up)Lo Hi Addr E)).
Qed.
End QasG.

Module QasH.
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
Import Qak QN QT QU QaB QQ Qaw QZ Qad Qae QaD Qab Qaaf Qbo QagM Qfd Qac Qbg Qaag Qou QH8 QasE QJ Qaf QG Qam.
Import Parameters.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import QagN.
Lemma Ye8W {F}(s t:state 64 F)hp:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->evaluate(YYx,s)=(None,t) ->
Ya t(strlit "a")hp/\w2n hp+56<=w2n(Yab hp(n2w 56))<=w2n Yz/\Yd4R s t hp(Yab hp(n2w 56)).
Proof. exact(YdVn s t hp). Qed.
End QasH.

Module QasI.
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
Import QeK Qaq Qek Qno Qgb Ql2 Qan QcE Q7D Q8B QHj QfL Q73 QkZ Q4K Q8C QaYE Q2G QMB Q4U QjY Qc1 QaM Qai Qa9 Qby Qaf QG Qau Qq4 Qou QaZH Qd6 Qg9 QZ Qcr QeE QaC QaZK QaZL QdS QaQ QbQ QaW QaO QaZM QbA QaZN Qa5 Qas QDi Qdc Qf3 QqZ Qah Qgm Qb2 QgO Qaad Qaae QiX Qab Qaai Qaak Qay Qak QY QAa Qbo Qa1 QRg QVj Qaaj Qbg Qag QbL QgB QCU QiL Qcw QaV Qaa Qn4 QfQ Qao Qcs Qcv Qdy Qcq Qf7 Qgg QaZD.
Import SourceSemantics.
Import QcB Qkc QasA Quw QbV Qaj.
Local Opaque guestAst Yi.
Import QasB QDG Qqd Qfd Qaaf QLF Qgv Qbf QaD QaB QdI QiZ Qo0 Qbo.

Import QaB Qgv Qae QagM QgB Qfd Qac Qbg Qaag Qou QH8 QasE Qaw QJ QaY Qd6.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import QasF QasG QasH QaK.
Theorem Ye8X input ctxt s0 k out s t bo arr idx w addr lower rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out credit_body s ->
withdrawal_tables s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(credit_body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->withdrawal_tables t bo arr idx w.
Proof.
intros D start Out Site Input Order Lo HiKey Akey U P Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo;pose proof(path_mapped _ _ _ _ Mo Site)as Ms.
destruct(YeN _ _ _ _ _ _ _ _ _ _ Site Run)as(vs&pc&ls&rt&ret&z&fin&A&L&Enter&Look&Next&Rest&End&Cfin).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in A;cbn[extra.OPT_MMAP eval]in A;unfold Ya in Akey;rewrite Akey in A;injection A as<-.
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
change(evaluate(Yd4W,b)=(Some(panSem.Return rv),fin))in Rest.
change(reached Yas out Yd4W b)in Next.

assert(Zs:withdrawal_tables z bo arr idx w).
{ apply(Ye8S input ctxt s0 k out _ z bo arr idx w addr lower ret D Out Enter(YAs s _ _ _ _ _ eq_refl Input)Order Lo HiKey eq_refl U P Look).
pose proof(evaluate_clock _ _ _ _ Rest)as Cl;change(clock fin<=clock z)in Cl;lia. }
pose proof(YAs z b _ _ _ _ eq_refl Zs)as State.
pose proof State as(hp&Ye8Y&read_arrays&write_arrays&H&Al&Hi&_).
destruct(YaD YYx YVy b fin rv eq_refl Rest)as(u&Copy&Add).
pose proof(path_mapped _ _ _ _ Mo Next)as Mb.
destruct(Ye8W b u hp Mb H Hi Copy)as(Ac&Range&Fr).
assert(AtU:reached Yas out YVy u)by(eapply reached_child;[exact Next|apply seq_right_run;exact Copy]).
destruct(YeN _ _ _ _ _ _ _ _ _ _ AtU Add)as(args&add&l&sh&nb&sum&post&Args&Lk&SumAt&Plus&St&Rem&Finish&Cpost).
pose proof(YSh _ _ _ _ _ u fin rv args add l sh nb sum Add Args Lk Plus)as Shape.
pose proof(path_mapped _ _ _ _ Mo AtU)as Mu;rewrite(proj1 Mu)in Lk.
lazymatch type of Plus with evaluate(_,?en)=_=>pose proof(YbQ 8(strlit "u256_add")ltac:(vm_compute;reflexivity)args add l sh Lk en sum _(proj1 Mu)Plus)as Data end.
lazymatch type of Rem with evaluate(_,?en)=_=>set(st:=en)in*end.
assert(Word:Ya st(strlit "a")hp)by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ac).
assert(Nb:FLOOKUP(locals st)(strlit "nb")=Some nb)by(unfold st;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YaD(Store(Op asm.Add[Var Local(strlit "a");Const(n2w 8)])(Var Local(strlit "nb")))YwG st post rv eq_refl Rem)as(mid&StoreRun&After).
assert(AtMid:reached Yas out YwG mid)by(eapply reached_child;[exact St|apply seq_right_run;exact StoreRun]).
destruct(Yd4Y st mid hp nb Word Nb Shape ltac:(pose proof(w2n_lt(Yab hp(n2w 56)));lia)StoreRun)as(Gm&Keep).
assert(Fm:Yd4R b mid hp(Yab hp(n2w 56))).
{ destruct Fr as(G&W);injection Data as Md Gd;split;[rewrite Gm;change(globals sum=globals b|+(strlit "heap_ptr",ValWord(Yab hp(n2w 56))));rewrite Gd;exact G|intros a Old;rewrite Keep by exact Old;change(memory sum a=memory b a);rewrite Md;exact(W a Old)]. }
destruct(evaluate_invariants _ _ _ _ Copy)as(Du&_&Bu&_);destruct(evaluate_invariants _ _ _ _ Plus)as(Ds&_&Bs&_);destruct(evaluate_invariants _ _ _ _ StoreRun)as(Dm&_&Bm&_).
assert(Sm:withdrawal_tables mid bo arr idx w).
{ destruct Fm as(G&Old);apply(Yd4N b mid bo arr idx w hp(Yab hp(n2w 56))State H).
- unfold Yo;rewrite G,FLOOKUP_UPDATE;reflexivity.
- unfold Yab;apply aligned_align.
- lia.
- intros key In;rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[Eq|Ne];[subst key;cbv[YwA List.map List.In]in In;intuition discriminate|reflexivity].
- rewrite Dm;change(memaddrs sum=memaddrs b);rewrite Ds;exact Du.
- rewrite Bm;change(be sum=be b);rewrite Bs;exact Bu.
- intros x Before _;exact(Old x Before). }
assert(Kb:Ya b(strlit "addr")addr)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Akey).
destruct(Yc1 b u(Some(strlit "a"))(strlit "acct_copy")_ Copy)as(pc0&ls0&rt0&val0&f0&_&_&_&Loc).
assert(Ku:Ya u(strlit "addr")addr)by(unfold Ya;rewrite Loc;cbn[YDN];rewrite FLOOKUP_UPDATE;exact Kb).
assert(Ks:Ya st(strlit "addr")addr)by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ku).
pose proof(proj1(Ybj _ _ _ _ StoreRun))as Lmid.
destruct(YaD(Yzk(strlit "modify_state_commit")[Var Local(strlit "addr");Var Local(strlit "a")])_ mid post rv eq_refl After)as(n&Commit&R).
pose proof(path_mapped _ _ _ _ Mo AtMid)as Mm.
destruct(Yd4k mid n(strlit "modify_state_commit")(Var Local(strlit "addr"))(Var Local(strlit "a"))commit_body addr hp(proj1 Mm)ltac:(vm_compute;reflexivity)ltac:(cbn[eval];rewrite Lmid;exact Ks)ltac:(cbn[eval];rewrite Lmid;exact Word)Commit)as(en&f&v&Ev&K&Val&Entry&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Mm).
exact(YAs f t _ _ _ _(eq_trans End(eq_trans Finish(eq_trans(YjD _ _ _ _ R)Exit)))(Ye8V en f bo arr idx w addr hp v Me(YAs mid en _ _ _ _ Entry Sm)Lo HiKey K Val Ev)).
Qed.
End QasI.

Module QasJ.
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
Import QeK Qaq Qek Qno Qgb Ql2 Qan QcE Q7D Q8B QHj QfL Q73 QkZ Q4K Q8C QaYE Q2G QMB Q4U QjY Qc1 QaM Qai Qa9 Qby Qaf QG Qau Qq4 Qou QaZH Qd6 Qg9 QZ Qcr QeE QaC QaZK QaZL QdS QaQ QbQ QaW QaO QaZM QbA QaZN Qa5 Qas QDi Qdc Qf3 QqZ Qah Qgm Qb2 QgO Qaad Qaae QiX Qab Qaai Qaak Qay Qak QY QAa Qbo Qa1 QRg QVj Qaaj Qbg Qag QbL QgB QaKt QiQ Qa0.
Lemma Ye8Z {F}(s t:state 64 F)bo arr idx w:
withdrawal_tables s bo arr idx w ->evaluate(Assign Global(strlit "journal_n")(Const(n2w 0)),s)=(None,t) ->withdrawal_tables t bo arr idx w.
Proof.
intros S Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(is_valid_value _ _ _ _)in Run;[injection Run as<-|discriminate Run].
pose proof S as(hp&a&d&e&H&Al&Hi&_).
apply(Yd4N s _ bo arr idx w hp hp S H);try solve[exact Al|lia|reflexivity|intros;reflexivity].
- unfold Yo;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;exact H.
- intros k In;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|Ne];[subst k;cbv[YwA List.map List.In]in In;intuition discriminate|reflexivity].
- intros x Old Away;reflexivity.
Qed.
Lemma Ye8a {F} root(start s t:state 64 F)key sh f args q:
code s=Yi ->arithmetic_reader 8 f=true ->reached root start(DecCall key sh f args q)s ->
evaluate(DecCall key sh f args q,s)=(None,t) ->exists v en last,reached root start q en/\locals en=locals(set_var key v s) /\
evaluate(q,en)=(None,last) /\memory en=memory s/\globals en=globals s/\memaddrs en=memaddrs s/\be en=be s/\Yl t=Yl last/\clock t=clock last.
Proof.
intros C Read Site Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate Run];destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:L;[|discriminate Run].
destruct(clock s=?0)eqn:Nz;[discriminate Run|apply N.eqb_neq in Nz];rewrite fix_clock_evaluate in Run.
destruct(evaluate(pc,set_locals ls(dec_clock s)))as[[r|]mid]eqn:Get;[destruct r|];try discriminate Run.
destruct(_&&_)%bool eqn:Sh;[apply andb_true_iff in Sh as[Sh Rt];apply bool_decide_spec in Sh,Rt|discriminate Run].
set(en:=set_var key v(set_locals(locals s)mid))in*;destruct(evaluate(q,en))as[r last]eqn:Tail;injection Run as -> <-.
exists v,en,last;split;[eapply reached_child;[exact Site|eapply continuation_run;[exists vs;exact(conj A(conj L Nz))|exact Get|exact Sh|exact Rt]]|].
split;[reflexivity|split;[exact Tail|]].
rewrite C in L;pose proof(YbQ 8 f Read vs pc ls rt L(set_locals ls(dec_clock s))mid _ C Get)as Data.
destruct(evaluate_invariants _ _ _ _ Get)as(D&_&B&_).
injection Data as Mem G;exact(conj Mem(conj G(conj D(conj B(conj eq_refl eq_refl))))).
Qed.
End QasJ.

Module QasK.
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
Import QeK Qaq Qek Qno Qgb Ql2 Qan QcE Q7D Q8B QHj QfL Q73 QkZ Q4K Q8C QaYE Q2G QMB Q4U QjY Qc1 QaM Qai Qa9 Qby Qaf QG Qau Qq4 Qou QaZH Qd6 Qg9 QZ Qcr QeE QaC QaZK QaZL QdS QaQ QbQ QaW QaO QaZM QbA QaZN Qa5 Qas QDi Qdc Qf3 QqZ Qah Qgm Qb2 QgO Qaad Qaae QiX Qab Qaai Qaak Qay Qak QY QAa Qbo Qa1 QRg QVj Qaaj Qbg Qag QbL QgB QCU QiL Qcw QaV Qaa Qn4 QfQ Qao Qcs Qcv Qdy Qcq Qf7 Qgg QaZD.
Import SourceSemantics.
Import QcB Qkc QasA Quw QbV Qaj.
Local Opaque guestAst Yi.
Import QasB QDG Qqd Qfd Qaaf QLF Qgv Qbf QaD QaB QdI QiZ Qo0 Qbo.

Import QaB Qgv Qae QagM QgB Qfd Qac Qbg Qaag Qou QH8 QasE Qaw QJ QaY Qd6.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import QasF QasG QasH QaK Qdb QasI Qhm QaIk Qak QaN.
Import alist.
Definition withdrawal_row_address rows j:=(Ygp rows(n2w j)44+n2w 16)%w.
Lemma withdrawal_row_in_input(rows bs:word 64)j count:
sourceBase<=w2n rows ->w2n rows+44*count<=w2n bs ->j<count ->
sourceBase<=w2n(withdrawal_row_address rows j) /\w2n(withdrawal_row_address rows j)+27<=w2n bs.
Proof.
intros Start Span Active;pose proof(w2n_lt bs)as Max.
assert(J:w2n(n2w j:word 64)=j)by(rewrite w2n_n2w,N.mod_small;lia).
assert(Product:w2n(n2w j*n2w 44:word 64)%w=j*44)by(unfold word_mul;rewrite w2n_n2w,J;change(w2n(n2w 44:word 64))with 44;rewrite N.mod_small;lia).
unfold withdrawal_row_address,Ygp;rewrite Yq by(unfold word_add;rewrite w2n_n2w,Product,N.mod_small;lia).
unfold word_add;rewrite w2n_n2w,Product,N.mod_small;lia.
Qed.
Definition withdraw_credit_call:=Yzk(strlit "create_ether")[Op asm.Add[Var Local(strlit "w");Const(n2w 16)];Var Local(strlit "wei")].
Theorem Ye8b input ctxt s0 k out s t bo arr idx w rows j count lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out withdraw_credit_call s ->
withdrawal_tables s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*count<=w2n(w_bs w) ->j<count ->
Ya s(strlit "w")(Ygp rows(n2w j)44) ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(withdraw_credit_call,s)=(None,t) ->lower<=clock t ->withdrawal_tables t bo arr idx w.
Proof.
intros D start Out Site State Order Lo Size Active Row U P Run Time.
assert(Code:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(C:code s=Yi)by(exact(YP _ _ Code _ _(Yn _ _ _ _ _ _ Out Site))).
destruct(YbC _ _ _ _ _ Run Logic.I)as(vs&pc&ls&rt&v&z&Args&L&Body&_& ->).
set(addr:=withdrawal_row_address rows j).
assert(K:eval s(Op asm.Add[Var Local(strlit "w");Const(n2w 16)])=Some(ValWord addr))by(exact(Ybd s _ _ _ Row)).
change(extra.OPT_MMAP(eval s)[Op asm.Add[Var Local(strlit "w");Const(n2w 16)];Var Local(strlit "wei")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite K in Args;destruct(eval s(Var Local(strlit "wei")))as[amount|]eqn:Amount;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "create_ether")=Some([(strlit "addr",One);(strlit "amount",Comb[One;One;One;One])],(credit_body,One)))by(vm_compute;reflexivity).
pose proof L as Lookup;unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Path:reached Yas out credit_body en).
{ eapply reached_child;[exact Site|unfold withdraw_credit_call,Yzk;apply called_run with(rt:=One);exists[ValWord addr;amount];split;[cbn[extra.OPT_MMAP];rewrite K,Amount;reflexivity|split;[exact Lookup|exact(YkC _ _ _ _ Run)]]]. }
destruct(withdrawal_row_in_input rows(w_bs w)j count Lo Size Active)as(Begin&End).
change(withdrawal_tables z bo arr idx w);exact(Ye8X input ctxt s0 k out en z bo arr idx w addr lower v D Out Path(YAs s en _ _ _ _ eq_refl State)Order Begin End eq_refl U P Body Time).
Qed.
End QasK.

Module QZB.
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
Import QeK Qaq Qek Qno Qgb Ql2 Qan QcE Q7D Q8B QHj QfL Q73 QkZ Q4K Q8C QaYE Q2G QMB Q4U QjY Qc1 QaM Qai Qa9 Qby Qaf QG Qau Qq4 Qou QaZH Qd6 Qg9 QZ Qcr QeE QaC QaZK QaZL QdS QaQ QbQ QaW QaO QaZM QbA QaZN Qa5 Qas QDi Qdc Qf3 QqZ Qah Qgm Qb2 QgO Qaad Qaae QiX Qab Qaai Qaak Qay Qak QY QAa Qbo Qa1 QRg QVj Qaaj Qbg Qag QbL QgB QCU QiL Qcw QaV Qaa Qn4 QfQ Qao Qcs Qcv Qdy Qcq Qf7 Qgg QaZD.
Import SourceSemantics.
Import QcB Qkc QasA Quw QbV Qaj.
Local Opaque guestAst Yi.
Import QasB QDG Qqd Qfd Qaaf QLF Qgv Qbf QaD QaB QdI QiZ Qo0 Qbo.

Import QaB Qgv Qae QagM QgB Qfd Qac Qbg Qaag Qou QH8 QasE Qaw QJ QaY Qd6.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import QasF QasG QasH QaK Qdb QasI Qhm QaIk Qak QaN.
Import alist.
Import QasJ QasK QiQ Qa0 QdY.
Definition withdrawal_iteration:=match Yh guestFn_process_withdrawals with Seq _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq(While _ p)_))))=>p|_=>Skip end.
Definition withdrawal_guard:=Cmp asm.Less(Var Local(strlit "i"))(Var Local(strlit "nwd")):exp 64.
Theorem Ye8c input ctxt s0 k out s t bo arr idx w rows j n lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out withdrawal_iteration s ->
withdrawal_tables s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*n<=w2n(w_bs w) ->j<n ->
Ya s(strlit "wd")rows ->Ya s(strlit "i")(n2w j) ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(withdrawal_iteration,s)=(None,t) ->lower<=clock t ->withdrawal_tables t bo arr idx w.
Proof.
intros D start Out Site W Order Lo Span Live Rows Iw U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(Yym _ _ _ _ _ _ _ _ Site Run)as(raw&u&V&A1&B1& ->).
change(eval s(indexed_address(strlit "wd")(strlit "i")44)=Some raw)in V;rewrite(Yus s _ _ _ _ 44 Rows Iw)in V;injection V as<-.
destruct(Yym _ _ _ _ _ _ _ _ A1 B1)as(amt&z&_&A2&B2& ->).
lazymatch type of B2 with evaluate(_,?YOg)=_=>set(b:=YOg)in*end.
assert(Mb:mapped b)by(exact(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out A2))).
destruct(Ye8a _ _ _ _ _ _(strlit "u256_mul")_ _(proj1 Mb)ltac:(vm_compute;reflexivity)A2 B2)
as(v&en&last&A3&L&B3&Mem&G&Dom&Byte&Exit&Clock).
destruct(Ya4 _ _ _ _ B3)as(mid&Credit&Rest).
assert(R:Ya en(strlit "w")(Ygp rows(n2w j)44)).
{ unfold Ya;rewrite L;unfold b;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(We:withdrawal_tables en bo arr idx w)by(exact(Yd4f bo arr idx w b en Mem G Dom Byte(YAs s b _ _ _ _ eq_refl W))).
assert(Cut:lower<=clock mid)by(pose proof(evaluate_clock _ _ _ _ Rest);change(lower<=clock z)in Time;lia).
assert(At:reached Yas out withdraw_credit_call en)by(eapply reached_child;[exact A3|apply seq_left_run]).
pose proof(Ye8b input ctxt s0 k out en mid bo arr idx w rows j n lower D Out At We Order Lo Span Live R U P Credit Cut)as Mid.
destruct(Ya4 _ _ _ _ Rest)as(after&Clear&Inc).
pose proof(Ye8Z mid after bo arr idx w Mid Clear)as Cl.
assert(F:Yl last=Yl after).
{ rewrite evaluate_eqn in Inc;cbn[evaluate_body]in Inc;destruct(eval after _)as[val|]in Inc;[|discriminate Inc];destruct(is_valid_value _ _ _ _)in Inc;[injection Inc as<-;reflexivity|discriminate Inc]. }
apply(YAs last _ _ _ _ _ Exit);exact(YAs after last _ _ _ _ F Cl).
Qed.
End QZB.

Module Qrr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qan Qc8 QcE Qx8 Qjp QdJ Qdm QaT QeL QbE QaB Qxt QwX QpM QqF Qq2 Qfs Qbk Qnd.
Local Opaque functions keeps_key Qah.entry_ok YDY forallb.
Import QQl QcB Qjb Qh8 Qj0 QAx Qg9 QbV QxE QDi QaC Qcr.
Theorem Yva input ctxt s0 k out p s bs buf:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out p s ->
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals s)sk_key=Some(ValWord buf) ->w2n bs+168<=w2n buf.
Proof.
intros D start At Later B K;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct output_init_after_tail as(Closed&Good&Bad).
destruct(Yfm _ _ _ Closed _ _ _ _ C Good Bad At)as(q&st&Mark&Reach&Sub).
pose proof(Yc5 Yd3 _ _ _ _ C Reach Mark)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(YHN input ctxt s0 k st D Reach)as(key&Sk&owner&tab&Bs&Slot&Low&Gap&Fit&Empty).
pose proof(Yn _ _ _ _ _ _ Sub Later)as Full;pose proof(YP _ _ C _ _ Reach)as Cs.
destruct initialized_tail_checked as(_&_&_&_&Stable&All&_).
rewrite(proj2(Yak _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)Full)),Bs in B;injection B as<-.
rewrite(proj2(Yak _ _ All _ _ _ _ Cs Stable Full)),Sk in K;injection K as<-;lia.
Qed.
Corollary Ye8d input ctxt s0 k out p s bo arr idx w:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out p s ->withdrawal_tables s bo arr idx w ->w2n(w_bs w)<=w2n bo.
Proof.
intros D start At Later(hp&a&d&e&H&Al&Hi&Sk&J&Cap&Bs&Ts&Low&Key&Past&_).
pose proof(Yva input ctxt s0 k out p s _ _ D At Later Bs Sk);lia.
Qed.
End Qrr.

Module QasL.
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
Import QeK Qaq Qek Qno Qgb Ql2 Qan QcE Q7D Q8B QHj QfL Q73 QkZ Q4K Q8C QaYE Q2G QMB Q4U QjY Qc1 QaM Qai Qa9 Qby Qaf QG Qau Qbo Qq4 Qou QaZH Qd6 Qg9 QY QZ Qcr QeE QaC QaZK QaZL QdS QaQ QbQ QaW QaO QaZM QbA QaZN Qa5 Qas QDi Qdc Qf3 QqZ Qah Qgm Qb2 Qaae.
Theorem Ye8e {F}(s t:state 64 F)bo arr idx w dest key val ret b n cell:
mapped s ->withdrawal_tables s bo arr idx w ->
(dest=w_bt w \/dest=w_rd w \/dest=w_wr w) ->
sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->
Ya s(strlit "t")dest ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
YWQ w bo arr b n ->YB b n cell ->memory t cell=memory s cell.
Proof.
intros M State Select Low High T K V Run Owned Inside.
pose proof State as(hp&a&d&e&Hp&Al&Fit&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Gr).
assert(Sel:exists arrays,List.In(Ymn dest arrays)(Yczo w a d e)).
{ destruct Select as[->|[->| ->]];[exists a|exists d|exists e];cbn[Yczo List.In];auto. }
destruct Sel as(arrays&In);set(tab:=Ymn dest arrays)in*.
assert(G:YdP s hp(YWQ w bo arr)[tab])by(eapply YczD;[intros q[<-|[]];exact In|exact Gr]).
pose proof(Yd4O s bo arr idx w hp State Hp)as Bounds.
destruct(YcTh s t hp(YWQ w bo arr)tab[]key val ret G ltac:(intros q[])Bounds
ltac:(intros x Read;destruct(Yd4P w bo arr key Low High x Read)as(ptr&len&O&C);exists ptr,len;split;[left;exact O|exact C])
ltac:(change(w2n key+20<=dimword 64);pose proof(w2n_lt(w_bs w));lia)Hp Al Fit M T K V Run)
as(stop&new&H&A&Range&Group&Frame).
exact(Frame b n cell(or_introl Owned)Inside).
Qed.
Corollary Ye8f {F}(s t:state 64 F)bo arr idx w dest key val ret cell:
mapped s ->withdrawal_tables s bo arr idx w ->(dest=w_bt w \/dest=w_rd w \/dest=w_wr w) ->
sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->
Ya s(strlit "t")dest ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
sourceBase<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->memory t cell=memory s cell.
Proof.
intros M W Dest Low High T K V Run Base End.
apply(Ye8e s t bo arr idx w dest key val ret(n2w sourceBase)(w2n(w_bs w)-sourceBase)cell M W Dest Low High T K V Run).
- unfold YWQ,Yczi;auto 8.
- unfold YB;change(w2n(n2w sourceBase:word 64))with 2701131776;change sourceBase with 2701131776 in*;lia.
Qed.
Import QAa Qay.
Lemma Ye8g {F}(s t:state 64 F)bo arr idx w f key v addr val cell:
mapped s ->withdrawal_tables s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->
eval s key=Some(ValWord addr) ->eval s v=Some(ValWord val) ->evaluate(YDV f key v,s)=(None,t) ->
f<>TransactionWrite ->sourceBase<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->memory t cell=memory s cell.
Proof.
intros M W Lo End K V Run IsRead Base Before;pose proof W as(hp&a&d&e&_&_&_&_&_&_&Bs&Ts&_&_&_&_&_&_&_&_&_&_&_&_&_&Bslot&Rd&Wr&_).
assert(Dst:eval s(YDW f)=Some(ValWord(YI0 w f)))by(destruct f;first[eapply YBR;[exact Bs|exact Bslot]|eapply YBR;[exact Ts|exact Rd]|eapply YBR;[exact Ts|exact Wr]]).
destruct(YbC _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&rv&z&Args&L&Body&_& ->).
change(extra.OPT_MMAP(eval s)[YDW f;key;v]=Some vs)in Args;cbn[extra.OPT_MMAP]in Args;rewrite Dst,K,V in Args;injection Args as<-.
unfold lookup_code in L;rewrite(proj1 M),(withdrawal_writer_lookup f)in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(S:withdrawal_tables en bo arr idx w)by(exact(Yd4f bo arr idx w s en eq_refl eq_refl eq_refl eq_refl W)).
assert(D:YI0 w f=w_bt w \/YI0 w f=w_rd w \/YI0 w f=w_wr w)by(destruct f;cbn;auto).
change(memory z cell=memory en cell);destruct f;[| |contradiction];
exact(Ye8f en z bo arr idx w _ addr val rv cell M S D Lo End eq_refl eq_refl eq_refl Body Base Before).
Qed.
End QasL.

Module QasM.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qb2 QQ QN QT QU Qad QbA Qae Qas Qaq Qa5 QaO.
Open Scope N_scope.
Theorem Ye8h {F}(s t:state 64 F)hp r key value ret:
YaB s hp r ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->
112<=w2n key ->w2n key+Yau r+7<=w2n(Yx r) ->
mapped s ->Ya s(strlit "t")(Yx r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall cell,88<=w2n cell ->w2n cell+8<=w2n(Yx r) ->memory t cell=memory s cell.
Proof.
intros Ready H Al Lim Low High M T K V Run.
set(tab:=Yx r)in*.
set(prefix:=fun(b:word 64)(n:N)=>b=n2w 88/\n=w2n tab-88).
assert(Base:w2n(n2w 88:word 64)=88)by reflexivity.
assert(End:w2n tab+88<=w2n hp)by(exact(proj2(Yda s hp r tab 88 Ready(or_introl(conj eq_refl eq_refl))))).
assert(G:YdP s hp prefix[r]).
{ split;[intros q[<-|[]];split;[exact Ready|]|intros p q[<-|[]][<-|[]]Ne;contradiction].
intros b n c k(-> & ->)Seg;left;destruct(Yda s hp r c k Ready Seg);unfold tab in*;lia. }
destruct(YcTh s t hp prefix r[]key value ret G ltac:(intros q[])
ltac:(intros b n(-> & ->);lia)
ltac:(intros cell(j&Bound& ->);exists(n2w 88),(w2n tab-88);split;[left;split;reflexivity|];
unfold YB;rewrite(Yns key(Yau r)j)by(pose proof(w2n_lt tab);lia);lia)
ltac:(pose proof(w2n_lt tab);lia)H Al Lim M T K V Run)as(stop&updated&_&_&_&_&Keep).
intros cell L R;apply(Keep(n2w 88)(w2n tab-88)cell);[left;split;reflexivity|unfold YB;lia].
Qed.
End QasM.

Module QasN.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QarU Qaad Qgm QDi QbA QaZN Qcr QaC Qab QiX QJ Qac QQ QG Qad Qae Qdc Qas Qaq QU QN QT.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QasM QbA QgO Qaae.
Theorem Ye8i {F}(s t:state 64 F)bo arr idx w dest key val ret cell:
mapped s ->withdrawal_tables s bo arr idx w ->(dest=w_bt w \/dest=w_rd w \/dest=w_wr w) ->
sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->
Ya s(strlit "t")dest ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
88<=w2n cell ->w2n cell+8<=w2n dest ->memory t cell=memory s cell.
Proof.
intros M State Dest Low High T K V Run Floor End.
destruct State as(hp&a&d&e&H&Al&Cap&_&_&_&_&_&_&_&_&_&_&_&First&Second&Rd&Wr&_&_&_&_&_&_&_&_&_&Gr).
assert(Sel:exists arrays,List.In(Ymn dest arrays)(Yczo w a d e)).
{ destruct Dest as[->|[->| ->]];[exists a|exists d|exists e];cbn[Yczo List.In];auto. }
destruct Sel as(arrays&In).
pose proof(proj1(proj1 Gr _ In))as Ready.
apply(Ye8h s t hp(Ymn dest arrays)key val ret Ready H Al Cap);try assumption.
- unfold sourceBase in Low;lia.
- change(w2n key+20+7<=w2n dest);destruct Dest as[->|[->| ->]];lia.
Qed.
Theorem Ye8j {F}(s t:state 64 F)bo arr idx w dest key val ret cell:
mapped s ->withdrawal_tables s bo arr idx w ->(dest=w_rd w \/dest=w_wr w) ->
sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->
Ya s(strlit "t")dest ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->
evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->
w2n(w_log w)+YJ<=w2n cell ->w2n cell+8<=w2n bo ->memory t cell=memory s cell.
Proof.
intros M State Dest Low High T K V Run Start End.
pose proof State as(hp&a&d&e&H&_&Hi&_&J&Cap&_&_&Blo&Log&Past&Gap&Fit&_&_&_&Rd&Wr&Sg&Top&_).
destruct(YYa(Yh guestFn_jset)s s t hp(w_log w)dest key val ret M H Hi ltac:(pose proof(w2n_lt bo);lia)
J Cap T K V(reached_root _ _)Run)as(en&fin&rv&next&n&Site&Call&Frame&Clock&Te&Ke&Ve&Al&Span&_&G&D&B&Write).
assert(Gl:Y19 s en).
{ intros k Mem;rewrite G;cbn[YwA List.map List.In]in Mem;repeat destruct Mem as[<-|Mem];try contradiction;rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Hn:Yo en next)by(unfold Yo;rewrite G,!FLOOKUP_UPDATE;reflexivity).
pose proof(Yd4N s en bo arr idx w hp next State H Hn Al Span Gl D B Write)as W.
change(memory(Yl t)cell=memory s cell);rewrite Frame;change(memory fin cell=memory s cell).
rewrite(Ye8i en fin bo arr idx w dest key val rv cell(path_mapped _ _ _ _ M Site)
W(or_intror Dest)Low High Te Ke Ve Call ltac:(lia)ltac:(destruct Dest as[->| ->];lia)).
apply Write;lia.
Qed.
Import extra.
Import panLang.
Import QaB QRg QAa Qay Qak QY QgB Qaaj Qbo.
Lemma Ye8k {F}(s t:state 64 F)bo arr idx w key v addr val cell:
let f:=TransactionWrite in
mapped s ->withdrawal_tables s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->
eval s key=Some(ValWord addr) ->eval s v=Some(ValWord val) ->evaluate(YDV f key v,s)=(None,t) ->w2n(w_log w)+YJ<=w2n cell ->w2n cell+8<=w2n bo ->memory t cell=memory s cell.
Proof.
intros f M W Lo End K V Run After Before;pose proof W as(hp&a&d&e&_&_&_&_&_&_&Bs&Ts&_&_&_&_&_&_&_&_&_&_&_&_&_&Bslot&Rd&Wr&_).
assert(Dst:eval s(YDW f)=Some(ValWord(YI0 w f)))by(destruct f;first[eapply YBR;[exact Bs|exact Bslot]|eapply YBR;[exact Ts|exact Rd]|eapply YBR;[exact Ts|exact Wr]]).
destruct(YbC _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&rv&z&Args&L&Body&_& ->).
change(extra.OPT_MMAP(eval s)[YDW f;key;v]=Some vs)in Args;cbn[extra.OPT_MMAP]in Args;rewrite Dst,K,V in Args;injection Args as<-.
unfold lookup_code in L;rewrite(proj1 M),(withdrawal_writer_lookup f)in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(S:withdrawal_tables en bo arr idx w)by(exact(Yd4f bo arr idx w s en eq_refl eq_refl eq_refl eq_refl W)).
change(memory z cell=memory en cell);exact(Ye8j en z bo arr idx w _ addr val rv cell M S(or_intror eq_refl)Lo End eq_refl eq_refl eq_refl Body After Before).
Qed.
Lemma Ye8l {F}(s t:state 64 F)bo arr idx w addr val ret cell:mapped s ->withdrawal_tables s bo arr idx w ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->Ya s(strlit "a")val ->
evaluate(Yh guestFn_set_account,s)=(Some(panSem.Return ret),t) ->w2n(w_log w)+YJ<=w2n cell ->w2n cell+8<=w2n bo ->memory t cell=memory s cell.
Proof.
intros M W Lo Hi A V Run After Before;destruct(YaD(YDV TransactionWrite(Var Local(strlit "addr"))(Var Local(strlit "a")))_ s t ret eq_refl Run)as(u&Call&End).
change(memory(Yl t)cell=memory s cell);rewrite(YjD _ _ _ _ End);exact(Ye8k s u bo arr idx w(Var Local(strlit "addr"))(Var Local(strlit "a"))addr val cell M W Lo Hi A V Call After Before).
Qed.
Lemma Ye8m {F}(s t:state 64 F)bo arr idx w addr val e1 e2 cell:mapped s ->withdrawal_tables s bo arr idx w ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->eval s e1=Some(ValWord addr) ->eval s e2=Some(ValWord val) ->
evaluate(Yzk(strlit "set_account")[e1;e2],s)=(None,t) ->w2n(w_log w)+YJ<=w2n cell ->w2n cell+8<=w2n bo ->memory t cell=memory s cell.
Proof.
intros M W Lo Hi A V Run After Before;destruct(Yd4k s t(strlit "set_account")e1 e2(Yh guestFn_set_account)addr val(proj1 M)ltac:(vm_compute;reflexivity)A V Run)
as(en&fin&rv&E&K&Va&Entry&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
change(memory(Yl t)cell=memory(Yl s)cell);rewrite Exit,<-Entry;exact(Ye8l en fin bo arr idx w addr val rv cell Me(YAs s en _ _ _ _ Entry W)Lo Hi K Va E After Before).
Qed.
End QasN.

Module QasO.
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
Import QeK Qaq Qek Qno Qgb Ql2 Qan QcE Q7D Q8B QHj QfL Q73 QkZ Q4K Q8C QaYE Q2G QMB Q4U QjY Qc1 QaM Qai Qa9 Qby Qaf QG Qau Qbo Qq4 Qou QaZH Qd6 Qg9 QY QZ Qcr QeE QaC QaZK QaZL QdS QaQ QbQ QaW QaO QaZM QbA QaZN Qa5 Qas QDi Qdc Qf3 QqZ Qah Qgm Qb2 Qaae QasN QAa Qay.
Lemma Ye8n {F}(s t:state 64 F)bo arr idx w f key v addr val cell:
mapped s ->withdrawal_tables s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->
eval s key=Some(ValWord addr) ->eval s v=Some(ValWord val) ->evaluate(YDV f key v,s)=(None,t) ->
f<>TransactionWrite ->88<=w2n cell ->w2n cell+8<=w2n(YI0 w f) ->memory t cell=memory s cell.
Proof.
intros M W Lo End K V Run IsRead Base Before;pose proof W as(hp&a&d&e&_&_&_&_&_&_&Bs&Ts&_&_&_&_&_&_&_&_&_&_&_&_&_&Bslot&Rd&Wr&_).
assert(Dst:eval s(YDW f)=Some(ValWord(YI0 w f)))by(destruct f;first[eapply YBR;[exact Bs|exact Bslot]|eapply YBR;[exact Ts|exact Rd]|eapply YBR;[exact Ts|exact Wr]]).
destruct(YbC _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&rv&z&Args&L&Body&_& ->).
change(extra.OPT_MMAP(eval s)[YDW f;key;v]=Some vs)in Args;cbn[extra.OPT_MMAP]in Args;rewrite Dst,K,V in Args;injection Args as<-.
unfold lookup_code in L;rewrite(proj1 M),(withdrawal_writer_lookup f)in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(S:withdrawal_tables en bo arr idx w)by(exact(Yd4f bo arr idx w s en eq_refl eq_refl eq_refl eq_refl W)).
assert(D:YI0 w f=w_bt w \/YI0 w f=w_rd w \/YI0 w f=w_wr w)by(destruct f;cbn;auto).
change(memory z cell=memory en cell);destruct f;[| |contradiction];
exact(Ye8i en z bo arr idx w _ addr val rv cell M S D Lo End eq_refl eq_refl eq_refl Body Base Before).
Qed.
End QasO.

Module QasP.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import QasO QarU QasL Qaae Qgm QDi QbA QaZN Qcr QaC QQ QG Qad Qae Qdc Qas Qaq QU QN QT Qa5 QaO Qb2.
Open Scope N_scope.
Definition Ye8o {F}(s:state 64 F)w(bo:word 64):=forall hp arrays,
Yo s hp ->YaB s hp(Ymn(w_bt w)arrays) ->
forall b len,YZ(Ymn(w_bt w)arrays)b len ->
w2n b+len<=w2n(w_log w) \/w2n bo<=w2n b.
Theorem Ye8p {F}(s t:state 64 F)bo arr idx w key val ret cell:
mapped s ->withdrawal_tables s bo arr idx w ->Ye8o s w bo ->
sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->
Ya s(strlit "t")(w_bt w) ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
w2n(w_log w)<=w2n cell ->w2n cell+8<=w2n bo ->memory t cell=memory s cell.
Proof.
intros M State Gap Low Bound T K V Run Before After.
pose proof State as(hp&a&d&e&Hp&Al&Fit&_&_&_&_&_&Buf&Log&Past&Out&Tx&_&_&_&Rd&Wr&Stor&Top&_&_&_&_&_&_&_&Gr).
set(r:=Ymn(w_bt w)a).
assert(Member:List.In r(Yczo w a d e))by(left;reflexivity).
pose proof(proj1 Gr r Member)as(Ready&Old).
set(region:=fun(b:word 64)(n:N)=>YWQ w bo arr b n \/(b=w_log w/\n=w2n bo-w2n(w_log w))).
assert(G:YdP s hp region[r]).
{ split;[intros q[<-|[]];split;[exact Ready|]|intros p q[<-|[]][<-|[]]Ne;contradiction].
intros b n c k[O|(-> & ->)]S;[exact(Old b n c k O S)|].
destruct(Gap hp a Hp Ready c k S);unfold YU;lia. }
pose proof(Yd4O s bo arr idx w hp State Hp)as Bounds.
destruct(YcTh s t hp region r[]key val ret G ltac:(intros q[])
ltac:(intros b n[O|(-> & ->)];[exact(Bounds b n O)|change YJ with 16777216 in Past;lia])
ltac:(intros x Read;destruct(Yd4P w bo arr key Low Bound x Read)as(b&n&O&C);
exists b,n;split;[left;left;exact O|exact C])
ltac:(change(w2n key+20<=dimword 64);pose proof(w2n_lt(w_bs w));lia)Hp Al Fit M T K V Run)
as(stop&new&H&A&Range&Group&Frame).
apply(Frame(w_log w)(w2n bo-w2n(w_log w))cell);[left;right;auto|unfold YB;lia].
Qed.
Import extra.
Import panLang.
Import QAa Qay Qaaj QgB QY Qbo Qak QaB.
Lemma Ye8q {F}(s t:state 64 F)bo arr idx w key v addr val cell:
let f:=BlockRead in
mapped s ->withdrawal_tables s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->
eval s key=Some(ValWord addr) ->eval s v=Some(ValWord val) ->evaluate(YDV f key v,s)=(None,t) ->
Ye8o s w bo ->w2n(w_log w)<=w2n cell ->w2n cell+8<=w2n bo ->memory t cell=memory s cell.
Proof.
intros f M W Lo End K V Run Gap Base Before;pose proof W as(hp&a&d&e&_&_&_&_&_&_&Bs&Ts&_&_&_&_&_&_&_&_&_&_&_&_&_&Bslot&Rd&Wr&_).
assert(Dst:eval s(YDW f)=Some(ValWord(YI0 w f)))by(destruct f;first[eapply YBR;[exact Bs|exact Bslot]|eapply YBR;[exact Ts|exact Rd]|eapply YBR;[exact Ts|exact Wr]]).
destruct(YbC _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&rv&z&Args&L&Body&_& ->).
change(extra.OPT_MMAP(eval s)[YDW f;key;v]=Some vs)in Args;cbn[extra.OPT_MMAP]in Args;rewrite Dst,K,V in Args;injection Args as<-.
unfold lookup_code in L;rewrite(proj1 M),(withdrawal_writer_lookup f)in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(S:withdrawal_tables en bo arr idx w)by(exact(Yd4f bo arr idx w s en eq_refl eq_refl eq_refl eq_refl W)).
change(memory z cell=memory en cell);exact(Ye8p en z bo arr idx w addr val rv cell M S Gap Lo End eq_refl eq_refl eq_refl Body Base Before).
Qed.
End QasP.

Module QasQ.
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
Import QeK Qaq Qek Qno Qgb Ql2 Qan QcE Q7D Q8B QHj QfL Q73 QkZ Q4K Q8C QaYE Q2G QMB Q4U QjY Qc1 QaM Qai Qa9 Qby Qaf QG Qau Qq4 Qou QaZH Qd6 Qg9 QZ Qcr QeE QaC QaZK QaZL QdS QaQ QbQ QaW QaO QaZM QbA QaZN Qa5 Qas QDi Qdc Qf3 QqZ Qah Qgm Qb2 QgO Qaad Qaae QiX Qab Qaai Qaak Qay Qak QY QAa Qbo Qa1 QRg QVj Qaaj Qbg Qag QbL QgB QCU QiL Qcw QaV Qaa Qn4.
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Local Abbreviation keyexp:=(Var Local(strlit "addr"):exp 64).
Local Abbreviation one:=(Const(n2w 1):exp 64).
Import QasL QasA QasO QasP.
Theorem Ye8r {F}(s t:state 64 F)bo arr idx w addr cell rv:
mapped s ->withdrawal_tables s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->
88<=w2n cell ->w2n cell+8<=w2n(w_rd w) ->
(forall en f r,reached opt s(Yh guestFn_record_pre_state_read)en ->withdrawal_tables en bo arr idx w ->
Ya en(strlit "addr")addr ->evaluate(Yh guestFn_record_pre_state_read,en)=(Some(panSem.Return r),f) ->
memory f cell=memory en cell) ->

(forall en last v,reached opt s after_block_read en ->withdrawal_tables en bo arr idx w ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->memory last cell=memory en cell) ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->memory t cell=memory s cell.
Proof.
intros M W Lo Hi A Base Before BlockMark Witness Run.
destruct(YaD(YdX 8 "addr")_ s t rv eq_refl Run)as(u&Mark&Tail).
pose proof(Ye8n s u bo arr idx w TransactionRead keyexp one addr(n2w 1)cell M W Lo Hi A eq_refl Mark ltac:(discriminate)Base Before)as Keep.
rewrite<-Keep;pose proof(Yd4i s u bo arr idx w TransactionRead keyexp one addr(n2w 1)M W Lo Hi A eq_refl Mark)as U.
assert(Au:Ya u(strlit "addr")addr)by(unfold Ya;rewrite(YhE _ _ _ _ Mark);exact A).
assert(Here:reached opt s(YmO opt)u)by(eapply reached_child;[constructor 1|apply seq_right_run;exact Mark]).
pose proof(YQ _ _ _ _ Mark M)as Mu.
destruct(Yd4n _ _ _ _ addr rv Here(proj1 Mu)Au Tail)as[Frame|(m&z&fin&v&Frame&Key&Again&Block&Rest&Final)].
- change(memory(Yl t)cell=memory(Yl u)cell);rewrite Frame;reflexivity.
- assert(Mm:mapped m)by(change(mapped(Yl m));rewrite Frame;exact Mu).
pose proof(YAs u m _ _ _ _ Frame U)as Wm.
pose proof(Ye8n m z bo arr idx w TransactionRead keyexp one addr(n2w 1)cell Mm Wm Lo Hi Key eq_refl Again ltac:(discriminate)Base Before)as KeepZ.
pose proof(Yd4i m z bo arr idx w TransactionRead keyexp one addr(n2w 1)Mm Wm Lo Hi Key eq_refl Again)as Zt.
assert(Az:Ya z(strlit "addr")addr)by(unfold Ya;rewrite(YhE _ _ _ _ Again);exact Key).
pose proof(YQ _ _ _ _ Again Mm)as Mz.
change(memory(Yl t)cell=memory(Yl u)cell);rewrite Final,<-Frame;change(memory fin cell=memory m cell);rewrite<-KeepZ.
destruct(Yph _ _ _ _ addr v Block(proj1 Mz)Az Rest)as[Same|(en&f&before&last&r&Site&Entry&Ae&Record&Exit&Ab&Visit&End&Last)].
+change(memory(Yl fin)cell=memory(Yl z)cell);rewrite Same;reflexivity.
+assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Mz).
pose proof(YAs z en _ _ _ _ Entry Zt)as We.
pose proof(Ye8B en f bo arr idx w addr r Me We Lo Hi Ae Record)as Ft.
pose proof(BlockMark en f r Site We Ae Record)as Marked.
pose proof(YaO _ _ _ _ Visit)as Time;rewrite Run,End in Time.
pose proof(Witness before last v Visit(YAs f before _ _ _ _ Exit Ft)End Time)as WLast.
change(memory(Yl fin)cell=memory(Yl z)cell);rewrite Last,<-Entry;change(memory last cell=memory en cell);rewrite WLast.
change(memory(Yl before)cell=memory en cell);rewrite Exit;exact Marked.
Qed.

Import SourceSemantics.
Import Qau Qgg Qf7 Qh8 Qaj QcB.
Local Opaque guestAst Yi.
Theorem Ye8s input ctxt s0 k s t bo arr idx w addr cell nib rv lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start opt s ->withdrawal_tables s bo arr idx w ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->
w2n YG<=w2n cell ->w2n cell+8<=w2n bo ->w2n(w_log w)<=w2n cell ->
(forall en,reached opt s(Yh guestFn_record_pre_state_read)en ->withdrawal_tables en bo arr idx w ->
Ye8o en w bo) ->

FLOOKUP(globals s)YaH=Some(ValWord nib) ->w2n nib+64<=w2n cell ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->memory t cell=memory s cell.
Proof.
intros D start At W Lo Hi Key Front Before Log Gaps Nib Below U P Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof W as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&OutputTop&ArrayTop&_&_&_&ReadTop&_).
apply(Ye8r s t bo arr idx w addr cell rv Ms W Lo Hi Key);
[change(w2n YG)with 2701132496 in Front;lia|lia| | |exact Run].
{ intros en f r Site Tables Addr Record.
destruct(YaD(YDV BlockRead keyexp one)_ en f r eq_refl Record)as(marked&SetIt&Done).
change(memory(Yl f)cell=memory en cell);rewrite(YjD _ _ _ _ Done).
exact(Ye8q en marked bo arr idx w keyexp one addr(n2w 1)cell
(path_mapped _ _ _ _ Ms Site)Tables Lo Hi Addr eq_refl SetIt(Gaps en Site Tables)Log Before). }
intros en last v Visit State End Time.
destruct State as(hp&a&d&e&H&Al&Limit&Sk&J&Cap&Bs&Ts&Low&Gap&Lg&Bo&Arr&Floor&Bt&Lr&Lw&Ls&Lst&Top&_).
assert(Ne:FLOOKUP(globals en)YaH=Some(ValWord nib))by(rewrite(proj2(Yak _ _(proj1 nibble_key_checked)opt s after_block_read en(proj1 Ms)ltac:(vm_compute;reflexivity)Visit));exact Nib).
pose proof(Yn _ _ _ _ _ _ At Visit)as Site.
exact(YjQ en last cell v(YP _ _(proj1 M)_ _ Site)
(initialized_witness_word input ctxt s0 k en last hp nib cell lower v D Site H Limit ltac:(lia)Ne Below Front U P End ltac:(lia))End).
Qed.
End QasQ.

Module QasR.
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
Import QeK Qaq Qek Qno Qgb Ql2 Qan QcE Q7D Q8B QHj QfL Q73 QkZ Q4K Q8C QaYE Q2G QMB Q4U QjY Qc1 QaM Qai Qa9 Qby Qaf QG Qau Qq4 Qou QaZH Qd6 Qg9 QZ Qcr QeE QaC QaZK QaZL QdS QaQ QbQ QaW QaO QaZM QbA QaZN Qa5 Qas QDi Qdc Qf3 QqZ Qah Qgm Qb2 QgO Qaad Qaae QiX Qab Qaai Qaak Qay Qak QY QAa Qbo Qa1 QRg QVj Qaaj Qbg Qag QbL QgB QCU QiL Qcw QaV Qaa Qn4.
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Local Abbreviation keyexp:=(Var Local(strlit "addr"):exp 64).
Local Abbreviation one:=(Const(n2w 1):exp 64).
Import QasL QasA QasQ.
Theorem Ye8t {F}(s t:state 64 F)bo arr idx w addr cell rv:
mapped s ->withdrawal_tables s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->
sourceBase<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->
(forall en last v,reached opt s after_block_read en ->withdrawal_tables en bo arr idx w ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->memory last cell=memory en cell) ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->memory t cell=memory s cell.
Proof.
intros M W Lo Hi A Base Before Witness Run.
pose proof W as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bt&Top&Rd&_).
apply(Ye8r s t bo arr idx w addr cell rv M W Lo Hi A);
[change sourceBase with 2701131776 in Base;lia|lia| |exact Witness|exact Run].
intros en f r Site Tables Addr Record.
destruct(YaD(YDV BlockRead keyexp one)_ en f r eq_refl Record)as(marked&SetIt&Done).
change(memory(Yl f)cell=memory en cell);rewrite(YjD _ _ _ _ Done).
exact(Ye8g en marked bo arr idx w BlockRead keyexp one addr(n2w 1)cell
(path_mapped _ _ _ _ M Site)Tables Lo Hi Addr eq_refl SetIt ltac:(discriminate)Base Before).
Qed.
Import SourceSemantics.
Import Qau Qgg Qf7 Qh8 Qaj QcB.
Local Opaque guestAst Yi.
Theorem Ye8u input ctxt s0 k s t bo arr idx w addr cell nib rv lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start opt s ->withdrawal_tables s bo arr idx w ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->
w2n YG<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->
FLOOKUP(globals s)YaH=Some(ValWord nib) ->w2n nib+64<=w2n cell ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->memory t cell=memory s cell.
Proof.
intros D start At W Lo Hi Key Front Before Nib Below U P Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
apply(Ye8t s t bo arr idx w addr cell rv Ms W Lo Hi Key);[change sourceBase with 2701131776;change(w2n YG)with 2701132496 in Front;lia|exact Before| |exact Run].
intros en last v Visit State End Time.
destruct State as(hp&a&d&e&H&Al&Limit&Sk&J&Cap&Bs&Ts&Low&Gap&Lg&Bo&Arr&Floor&Bt&Lr&Lw&Ls&Lst&Top&_).
assert(Ne:FLOOKUP(globals en)YaH=Some(ValWord nib))by(rewrite(proj2(Yak _ _(proj1 nibble_key_checked)opt s after_block_read en(proj1 Ms)ltac:(vm_compute;reflexivity)Visit));exact Nib).
pose proof(Yn _ _ _ _ _ _ At Visit)as Site.
exact(YjQ en last cell v(YP _ _(proj1 M)_ _ Site)
(initialized_witness_word input ctxt s0 k en last hp nib cell lower v D Site H Limit ltac:(lia)Ne Below Front U P End ltac:(lia))End).
Qed.
End QasR.

Module QasS.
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
Import QeK Qaq Qek Qno Qgb Ql2 Qan QcE Q7D Q8B QHj QfL Q73 QkZ Q4K Q8C QaYE Q2G QMB Q4U QjY Qc1 QaM Qai Qa9 Qby Qaf QG Qau Qq4 Qou QaZH Qd6 Qg9 QZ Qcr QeE QaC QaZK QaZL QdS QaQ QbQ QaW QaO QaZM QbA QaZN Qa5 Qas QDi Qdc Qf3 QqZ Qah Qgm Qb2 QgO Qaad Qaae QiX Qab Qaai Qaak Qay Qak QY QAa Qbo Qa1 QRg QVj Qaaj Qbg Qag QbL QgB QCU QiL Qcw QaV Qaa Qn4 QfQ Qao Qcs Qcv Qdy Qcq Qf7 Qgg QaZD.
Import SourceSemantics.
Import QcB Qkc QasA Quw QbV Qaj.
Local Opaque guestAst Yi.
Import QasB QDG Qqd Qfd QasR.
Theorem Ye8v input ctxt s0 k out s t bo arr idx w addr cell lower rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out(Yh guestFn_get_account)s ->
withdrawal_tables s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->(w2n cell+8<=w2n bo \/w2n cell+8<=w2n(w_bs w)) ->
(forall en z val,reached Yas out(Yh guestFn_get_account_optional)en ->
globals en=globals s ->withdrawal_tables en bo arr idx w ->Ya en(strlit "addr")addr ->
evaluate(Yh guestFn_get_account_optional,en)=(Some(panSem.Return val),z) ->lower<=clock z ->
memory z cell=memory en cell) ->memory t cell=memory s cell.
Proof.
intros D start Out Site W Order Lo Hi A U P Run Time Upper Optional.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out Site))as Ms.
rewrite YvS in Run,Site.
destruct(YeN _ _ _ _ _ _ _ _ _ _ Site Run)as(vs&pc&ls&rt&v&z&fin&Args&L&Here&Get&Next&Rest&Exit&Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in A;rewrite A in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Z:withdrawal_tables z bo arr idx w).
{ apply(Ye8D input ctxt s0 k out en z bo arr idx w addr lower v D Out Here(YAs s en _ _ _ _ eq_refl W)Order Lo Hi eq_refl U P Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock fin<=clock z)in Le;lia. }
assert(Word:memory z cell=memory en cell).
{ apply(Optional en z v Here eq_refl(YAs s en _ _ _ _ eq_refl W)eq_refl Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock fin<=clock z)in Le;lia. }
pose proof(YAs z b _ _ _ _ eq_refl Z)as B.
destruct(YaD(If Yqn Ygf Skip)_ b fin rv eq_refl Rest)as(mid&Test&End).
change(memory(Yl t)cell=memory s cell);rewrite Exit,(YjD _ _ _ _ End);change(memory mid cell=memory en cell);rewrite<-Word;change(memory mid cell=memory b cell).
destruct(Yqd _ _ _ _ Test)as[(flag&G&Nonzero&Call)| ->];[|reflexivity].
pose proof B as(hp&a&d&e&H&Al&Limit&Sk&J&Cap&Bs&Ts&Low&Gap&Lg&Bo&Arr&Floor&Bt&Lr&Lw&Ls&Lst&Top&_).
apply(YcaS b mid hp(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out Next))H Limit Call);destruct Upper;lia.
Qed.
End QasS.

Module QasT.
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
Import QeK Qaq Qek Qno Qgb Ql2 Qan QcE Q7D Q8B QHj QfL Q73 QkZ Q4K Q8C QaYE Q2G QMB Q4U QjY Qc1 QaM Qai Qa9 Qby Qaf QG Qau Qq4 Qou QaZH Qd6 Qg9 QZ Qcr QeE QaC QaZK QaZL QdS QaQ QbQ QaW QaO QaZM QbA QaZN Qa5 Qas QDi Qdc Qf3 QqZ Qah Qgm Qb2 QgO Qaad Qaae QiX Qab Qaai Qaak Qay Qak QY QAa Qbo Qa1 QRg QVj Qaaj Qbg Qag QbL QgB QCU QiL Qcw QaV Qaa Qn4 QfQ Qao Qcs Qcv Qdy Qcq Qf7 Qgg QaZD.
Import SourceSemantics.
Import QcB Qkc QasA Quw QbV Qaj.
Local Opaque guestAst Yi.
Import QasB QDG Qqd Qfd QasR QasS.
Theorem Ye8w input ctxt s0 k out s t bo arr idx w addr cell nib lower rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out(Yh guestFn_get_account)s ->
withdrawal_tables s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->w2n YG<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->FLOOKUP(globals s)YaH=Some(ValWord nib) ->w2n nib+64<=w2n cell ->memory t cell=memory s cell.
Proof.
intros D start Out Site W Order Lo Hi Addr U P Run Time Front Before Nib Below.
apply(Ye8v input ctxt s0 k out s t bo arr idx w addr cell lower rv D Out Site W Order Lo Hi Addr U P Run Time(or_intror Before)).
intros en z val Here Same Tables Key Get Cut.
apply(Ye8u input ctxt s0 k en z bo arr idx w addr cell nib val lower D
(Yn _ _ _ _ _ _ Out Here)Tables Lo Hi Key Front Before);try assumption.
now rewrite Same.
Qed.
End QasT.

Module QasU.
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
Import QeK Qaq Qek Qno Qgb Ql2 Qan QcE Q7D Q8B QHj QfL Q73 QkZ Q4K Q8C QaYE Q2G QMB Q4U QjY Qc1 QaM Qai Qa9 Qby Qaf QG Qau Qbo Qq4 Qou QaZH Qd6 Qg9 QY QZ Qcr QeE QaC QaZK QaZL QdS QaQ QbQ QaW QaO QaZM QbA QaZN Qa5 Qas QDi Qdc Qf3 QqZ Qah Qgm Qb2 QgO Qaad Qaae QiX Qab QasL.
Theorem Ye8x {F}(s t:state 64 F)bo arr idx w dest key val ret cell:
mapped s ->withdrawal_tables s bo arr idx w ->(dest=w_bt w \/dest=w_rd w \/dest=w_wr w) ->
sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->
Ya s(strlit "t")dest ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->
evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->sourceBase<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->w2n cell+8<=w2n(w_log w) ->memory t cell=memory s cell.
Proof.
intros M State Dest Lo Bound T K V Run Base Before Journal.
pose proof State as(hp&a&d&e&H&_&Hi&_&J&Cap&_&_&_&_&Past&_).
destruct(YYa(Yh guestFn_jset)s s t hp(w_log w)dest key val ret M H Hi ltac:(pose proof(w2n_lt bo);lia)
J Cap T K V(reached_root _ _)Run)as(en&fin&rv&next&n&Site&Call&Frame&Clock&Te&Ke&Ve&Al&Span&_&G&D&B&Write).
assert(Gl:Y19 s en).
{ intros k Mem;rewrite G;cbn[YwA List.map List.In]in Mem;destruct Mem as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Hn:Yo en next)by(unfold Yo;rewrite G,!FLOOKUP_UPDATE;reflexivity).
pose proof(Yd4N s en bo arr idx w hp next State H Hn Al Span Gl D B Write)as In.
pose proof(Ye8f en fin bo arr idx w dest key val rv cell(path_mapped _ _ _ _ M Site)In Dest Lo Bound Te Ke Ve Call Base Before)as Out.
change(memory(Yl t)cell=memory s cell);rewrite Frame;change(memory fin cell=memory s cell);rewrite Out.
pose proof State as(hp0&a0&d0&e0&H0&Al0&Lim0&_&_&_&_&_&_&_&_&_&_&_&Btop&Lr&Lw&Ls&Lst&Top&_).
unfold Yo in H,H0;rewrite H in H0;injection H0 as<-;apply Write;lia.
Qed.
Import QgB QRg QAa Qay Qak QY.
Lemma Ye8y {F}(s t:state 64 F)bo arr idx w key v addr val cell:
let f:=TransactionWrite in
mapped s ->withdrawal_tables s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->
eval s key=Some(ValWord addr) ->eval s v=Some(ValWord val) ->evaluate(YDV f key v,s)=(None,t) ->sourceBase<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->w2n cell+8<=w2n(w_log w) ->memory t cell=memory s cell.
Proof.
intros f M W Lo End K V Run Base Before Journal;pose proof W as(hp&a&d&e&_&_&_&_&_&_&Bs&Ts&_&_&_&_&_&_&_&_&_&_&_&_&_&Bslot&Rd&Wr&_).
assert(Dst:eval s(YDW f)=Some(ValWord(YI0 w f)))by(destruct f;first[eapply YBR;[exact Bs|exact Bslot]|eapply YBR;[exact Ts|exact Rd]|eapply YBR;[exact Ts|exact Wr]]).
destruct(YbC _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&rv&z&Args&L&Body&_& ->).
change(extra.OPT_MMAP(eval s)[YDW f;key;v]=Some vs)in Args;cbn[extra.OPT_MMAP]in Args;rewrite Dst,K,V in Args;injection Args as<-.
unfold lookup_code in L;rewrite(proj1 M),(withdrawal_writer_lookup f)in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(S:withdrawal_tables en bo arr idx w)by(exact(Yd4f bo arr idx w s en eq_refl eq_refl eq_refl eq_refl W)).
assert(D:YI0 w f=w_bt w \/YI0 w f=w_rd w \/YI0 w f=w_wr w)by(destruct f;cbn;auto).
change(memory z cell=memory en cell);exact(Ye8x en z bo arr idx w _ addr val rv cell M S D Lo End eq_refl eq_refl eq_refl Body Base Before Journal).
Qed.
Lemma Ye8z {F}(s t:state 64 F)bo arr idx w addr val ret cell:mapped s ->withdrawal_tables s bo arr idx w ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->Ya s(strlit "a")val ->
evaluate(Yh guestFn_set_account,s)=(Some(panSem.Return ret),t) ->sourceBase<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->w2n cell+8<=w2n(w_log w) ->memory t cell=memory s cell.
Proof.
intros M W Lo Hi A V Run Base Before Journal;destruct(YaD(YDV TransactionWrite(Var Local(strlit "addr"))(Var Local(strlit "a")))_ s t ret eq_refl Run)as(u&Call&End).
change(memory(Yl t)cell=memory s cell);rewrite(YjD _ _ _ _ End);exact(Ye8y s u bo arr idx w(Var Local(strlit "addr"))(Var Local(strlit "a"))addr val cell M W Lo Hi A V Call Base Before Journal).
Qed.
Lemma Ye90 {F}(s t:state 64 F)bo arr idx w addr val e1 e2 cell:mapped s ->withdrawal_tables s bo arr idx w ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->eval s e1=Some(ValWord addr) ->eval s e2=Some(ValWord val) ->
evaluate(Yzk(strlit "set_account")[e1;e2],s)=(None,t) ->sourceBase<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->w2n cell+8<=w2n(w_log w) ->memory t cell=memory s cell.
Proof.
intros M W Lo Hi A V Run Base Before Journal;destruct(Yd4k s t(strlit "set_account")e1 e2(Yh guestFn_set_account)addr val(proj1 M)ltac:(vm_compute;reflexivity)A V Run)
as(en&fin&rv&E&K&Va&Entry&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
change(memory(Yl t)cell=memory(Yl s)cell);rewrite Exit,<-Entry;exact(Ye8z en fin bo arr idx w addr val rv cell Me(YAs s en _ _ _ _ Entry W)Lo Hi K Va E Base Before Journal).
Qed.
End QasU.

Module QasV.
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
Import QeK Qaq Qek Qno Qgb Ql2 Qan QcE Q7D Q8B QHj QfL Q73 QkZ Q4K Q8C QaYE Q2G QMB Q4U QjY Qc1 QaM Qai Qa9 Qby Qaf QG Qau Qq4 Qou QaZH Qd6 Qg9 QZ Qcr QeE QaC QaZK QaZL QdS QaQ QbQ QaW QaO QaZM QbA QaZN Qa5 Qas QDi Qdc Qf3 QqZ Qah Qgm Qb2 QgO Qaad Qaae QiX Qab Qaai Qaak Qay Qak QY QAa Qbo Qa1 QRg QVj Qaaj Qbg Qag QbL QgB QasG QasU QasN.
Definition Ye91 w(bo cell:word 64):=
(sourceBase<=w2n cell/\w2n cell+8<=w2n(w_bs w) /\w2n cell+8<=w2n(w_log w)) \/
(w2n(w_log w)+YJ<=w2n cell/\w2n cell+8<=w2n bo).
Lemma Ye92 {F}(s t:state 64 F)bo arr idx w addr val e1 e2 cell:
mapped s ->withdrawal_tables s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->
eval s e1=Some(ValWord addr) ->eval s e2=Some(ValWord val) ->
evaluate(Yzk(strlit "set_account")[e1;e2],s)=(None,t) ->
Ye91 w bo cell ->memory t cell=memory s cell.
Proof.
intros M W Low Bound Arg Value Run[(L&B&J)|(L&B)].
- exact(Ye90 s t bo arr idx w addr val e1 e2 cell M W Low Bound Arg Value Run L B J).
- exact(Ye8m s t bo arr idx w addr val e1 e2 cell M W Low Bound Arg Value Run L B).
Qed.
Lemma Ye93 {F}(s t:state 64 F)bo arr idx w addr ret cell:mapped s ->withdrawal_tables s bo arr idx w ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->
evaluate(Yh guestFn_destroy_account,s)=(Some(panSem.Return ret),t) ->Ye91 w bo cell ->memory t cell=memory s cell.
Proof.
intros M S Lo Hi A Run Window.
destruct(YaD(Yzk(strlit "destroy_storage")[Var Local(strlit "addr")])_ s t ret eq_refl Run)as(u&Clear&Rest).
destruct(Yd4j s u(strlit "destroy_storage") (Var Local(strlit "addr")) (strlit "addr")(Yh guestFn_destroy_storage)addr(proj1 M)ltac:(vm_compute;reflexivity)A Clear)as(en&fin&v&E&Key&Entry&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
pose proof(YAs fin u _ _ _ _ Exit(Ye8T en fin bo arr idx w v Me(YAs s en _ _ _ _ Entry S)E))as U.
pose proof(YO9 en fin v Me(Yd4d _ _ _ _ _(YAs s en _ _ _ _ Entry S))E)as Data;injection Data as Mem _.
assert(C:memory u cell=memory s cell)by(change(memory(Yl u)cell=memory(Yl s)cell);rewrite Exit,<-Entry;exact(f_equal(fun m=>m cell)Mem)).
assert(Ku:Ya u(strlit "addr")addr)by(unfold Ya;rewrite(YhE _ _ _ _ Clear);exact A).
destruct(YaD(Yzk(strlit "set_account")[Var Local(strlit "addr");Const(n2w 1)])_ u t ret eq_refl Rest)as(z&SetIt&End).
rewrite<-C;change(memory(Yl t)cell=memory u cell);rewrite(YjD _ _ _ _ End);exact(Ye92 u z bo arr idx w addr(n2w 1)(Var Local(strlit "addr"))(Const(n2w 1))cell(YQ _ _ _ _ Clear M)U Lo Hi Ku eq_refl SetIt Window).
Qed.
Theorem Ye94 {F}(s t:state 64 F)bo arr idx w addr val ret cell:mapped s ->withdrawal_tables s bo arr idx w ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->Ya s(strlit "a")val ->
evaluate(Yh guestFn_modify_state_commit,s)=(Some(panSem.Return ret),t) ->Ye91 w bo cell ->memory t cell=memory s cell.
Proof.
intros M S Lo Hi A V Run Window;destruct(YaD(Yzk(strlit "set_account")[Var Local(strlit "addr");Var Local(strlit "a")])_ s t ret eq_refl Run)as(u&Write&Rest).
pose proof(Yd4m s u bo arr idx w addr val(Var Local(strlit "addr"))(Var Local(strlit "a"))M S Lo Hi A V Write)as U.
pose proof(Ye92 s u bo arr idx w addr val(Var Local(strlit "addr"))(Var Local(strlit "a"))cell M S Lo Hi A V Write Window)as Word.
pose proof(YQ _ _ _ _ Write M)as Mu.
assert(Au:Ya u(strlit "addr")addr)by(unfold Ya;rewrite(YhE _ _ _ _ Write);exact A).
destruct(Ya8 _ _ _ _ _ _ _ _ Rest)as(vs&pc&ls&sh&v&mid&last&Args&L&Call&Tail& ->).
rewrite(proj1 Mu)in L;lazymatch type of Call with evaluate(_,?en)=_=>pose proof(YbQ 8(strlit "acct_is_empty")ltac:(vm_compute;reflexivity)vs pc ls sh L en mid _(proj1 Mu)Call)as Data end.
injection Data as Mem G;destruct(evaluate_invariants _ _ _ _ Call)as(D&_&B&_).
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Up:withdrawal_tables b bo arr idx w)by(exact(Yd4f bo arr idx w u b Mem G D B U)).
assert(Ab:Ya b(strlit "addr")addr)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Au).
assert(Mb:mapped b)by(exact(YQ _ _ _ _ Call Mu)).
lazymatch type of Tail with evaluate(Seq ?p ?q,_)=_=>destruct(YaD p q b last ret eq_refl Tail)as(z&Test&End)end.
change(memory(Yl last)cell=memory s cell);rewrite(YjD _ _ _ _ End),<-Word.
assert(Bword:memory b cell=memory u cell)by(change(memory mid cell=memory u cell);exact(f_equal(fun m=>m cell)Mem)).
rewrite<-Bword;change(memory z cell=memory b cell).
destruct(Yqd _ _ _ _ Test)as[(bit&_&_&Destroy)| ->];[|reflexivity].
destruct(Yd4j b z(strlit "destroy_account") (Var Local(strlit "addr")) (strlit "addr")(Yh guestFn_destroy_account)addr(proj1 Mb)ltac:(vm_compute;reflexivity)Ab Destroy)as(en&fin&v0&E&Addr&Entry&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Mb).
change(memory(Yl z)cell=memory(Yl b)cell);rewrite Exit,<-Entry;exact(Ye93 en fin bo arr idx w addr v0 cell Me(YAs b en _ _ _ _ Entry Up)Lo Hi Addr E Window).
Qed.
End QasV.

Module QasW.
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
Import QeK Qaq Qek Qno Qgb Ql2 Qan QcE Q7D Q8B QHj QfL Q73 QkZ Q4K Q8C QaYE Q2G QMB Q4U QjY Qc1 QaM Qai Qa9 Qby Qaf QG Qau Qq4 Qou QaZH Qd6 Qg9 QZ Qcr QeE QaC QaZK QaZL QdS QaQ QbQ QaW QaO QaZM QbA QaZN Qa5 Qas QDi Qdc Qf3 QqZ Qah Qgm Qb2 QgO Qaad Qaae QiX Qab Qaai Qaak Qay Qak QY QAa Qbo Qa1 QRg QVj Qaaj Qbg Qag QbL QgB QCU QiL Qcw QaV Qaa Qn4 QfQ Qao Qcs Qcv Qdy Qcq Qf7 Qgg QaZD.
Import SourceSemantics.
Import QcB Qkc QasA Quw QbV Qaj.
Local Opaque guestAst Yi.
Import QasB QDG Qqd Qfd Qaaf QLF Qgv Qbf QaD QaB QdI QiZ Qo0 Qbo.

Import QaB Qgv Qae QagM QgB Qfd Qac Qbg Qaag Qou QH8 QasE Qaw QJ QaY Qd6.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import QasF QasG QasH QaK QasT QasV.
Theorem Ye95 input ctxt s0 k out s t bo arr idx w addr cell lower rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out credit_body s ->
withdrawal_tables s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(credit_body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->w2n cell+8<=w2n bo ->Ye91 w bo cell ->
(forall en z ret,reached Yas out(Yh guestFn_get_account)en ->
globals en=globals s ->withdrawal_tables en bo arr idx w ->Ya en(strlit "addr")addr ->
evaluate(Yh guestFn_get_account,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->
memory z cell=memory en cell) ->memory t cell=memory s cell.
Proof.
intros D start Out Site Input Order Lo HiKey Akey U P Run Cut Before Window Getter.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo;pose proof(path_mapped _ _ _ _ Mo Site)as Ms.
destruct(YeN _ _ _ _ _ _ _ _ _ _ Site Run)as(vs&pc&ls&rt&ret&z&fin&A&L&Enter&Look&Next&Rest&End&Cfin).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in A;cbn[extra.OPT_MMAP eval]in A;unfold Ya in Akey;rewrite Akey in A;injection A as<-.
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
change(evaluate(Yd4W,b)=(Some(panSem.Return rv),fin))in Rest.
change(reached Yas out Yd4W b)in Next.

assert(Zs:withdrawal_tables z bo arr idx w).
{ apply(Ye8S input ctxt s0 k out _ z bo arr idx w addr lower ret D Out Enter(YAs s _ _ _ _ _ eq_refl Input)Order Lo HiKey eq_refl U P Look).
pose proof(evaluate_clock _ _ _ _ Rest)as Cl;change(clock fin<=clock z)in Cl;lia. }
assert(Wz:memory z cell=memory s cell).
{ apply(Getter _ z ret Enter eq_refl(YAs s _ _ _ _ _ eq_refl Input)eq_refl Look).
pose proof(evaluate_clock _ _ _ _ Rest)as Cl;change(clock fin<=clock z)in Cl;lia. }
pose proof(YAs z b _ _ _ _ eq_refl Zs)as State.
pose proof State as(hp&Ye8Y&read_arrays&write_arrays&H&Al&Hi&_).
destruct(YaD YYx YVy b fin rv eq_refl Rest)as(u&Copy&Add).
pose proof(path_mapped _ _ _ _ Mo Next)as Mb.
destruct(Ye8W b u hp Mb H Hi Copy)as(Ac&Range&Fr).
assert(AtU:reached Yas out YVy u)by(eapply reached_child;[exact Next|apply seq_right_run;exact Copy]).
destruct(YeN _ _ _ _ _ _ _ _ _ _ AtU Add)as(args&add&l&sh&nb&sum&post&Args&Lk&SumAt&Plus&St&Rem&Finish&Cpost).
pose proof(YSh _ _ _ _ _ u fin rv args add l sh nb sum Add Args Lk Plus)as Shape.
pose proof(path_mapped _ _ _ _ Mo AtU)as Mu;rewrite(proj1 Mu)in Lk.
lazymatch type of Plus with evaluate(_,?en)=_=>pose proof(YbQ 8(strlit "u256_add")ltac:(vm_compute;reflexivity)args add l sh Lk en sum _(proj1 Mu)Plus)as Data end.
lazymatch type of Rem with evaluate(_,?en)=_=>set(st:=en)in*end.
assert(Word:Ya st(strlit "a")hp)by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ac).
assert(Nb:FLOOKUP(locals st)(strlit "nb")=Some nb)by(unfold st;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YaD(Store(Op asm.Add[Var Local(strlit "a");Const(n2w 8)])(Var Local(strlit "nb")))YwG st post rv eq_refl Rem)as(mid&StoreRun&After).
assert(AtMid:reached Yas out YwG mid)by(eapply reached_child;[exact St|apply seq_right_run;exact StoreRun]).
destruct(Yd4Y st mid hp nb Word Nb Shape ltac:(pose proof(w2n_lt(Yab hp(n2w 56)));lia)StoreRun)as(Gm&Keep).
assert(Fm:Yd4R b mid hp(Yab hp(n2w 56))).
{ destruct Fr as(G&W);injection Data as Md Gd;split;[rewrite Gm;change(globals sum=globals b|+(strlit "heap_ptr",ValWord(Yab hp(n2w 56))));rewrite Gd;exact G|intros a Old;rewrite Keep by exact Old;change(memory sum a=memory b a);rewrite Md;exact(W a Old)]. }
destruct(evaluate_invariants _ _ _ _ Copy)as(Du&_&Bu&_);destruct(evaluate_invariants _ _ _ _ Plus)as(Ds&_&Bs&_);destruct(evaluate_invariants _ _ _ _ StoreRun)as(Dm&_&Bm&_).
assert(Sm:withdrawal_tables mid bo arr idx w).
{ destruct Fm as(G&Old);apply(Yd4N b mid bo arr idx w hp(Yab hp(n2w 56))State H).
- unfold Yo;rewrite G,FLOOKUP_UPDATE;reflexivity.
- unfold Yab;apply aligned_align.
- lia.
- intros key In;rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[Eq|Ne];[subst key;cbv[YwA List.map List.In]in In;intuition discriminate|reflexivity].
- rewrite Dm;change(memaddrs sum=memaddrs b);rewrite Ds;exact Du.
- rewrite Bm;change(be sum=be b);rewrite Bs;exact Bu.
- intros x OldBound _;exact(Old x OldBound). }
assert(Kb:Ya b(strlit "addr")addr)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Akey).
destruct(Yc1 b u(Some(strlit "a"))(strlit "acct_copy")_ Copy)as(pc0&ls0&rt0&val0&f0&_&_&_&Loc).
assert(Ku:Ya u(strlit "addr")addr)by(unfold Ya;rewrite Loc;cbn[YDN];rewrite FLOOKUP_UPDATE;exact Kb).
assert(Ks:Ya st(strlit "addr")addr)by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ku).
pose proof(proj1(Ybj _ _ _ _ StoreRun))as Lmid.
destruct(YaD(Yzk(strlit "modify_state_commit")[Var Local(strlit "addr");Var Local(strlit "a")])_ mid post rv eq_refl After)as(n&Commit&R).
pose proof(path_mapped _ _ _ _ Mo AtMid)as Mm.
destruct(Yd4k mid n(strlit "modify_state_commit")(Var Local(strlit "addr"))(Var Local(strlit "a"))commit_body addr hp(proj1 Mm)ltac:(vm_compute;reflexivity)ltac:(cbn[eval];rewrite Lmid;exact Ks)ltac:(cbn[eval];rewrite Lmid;exact Word)Commit)as(en&f&v&Ev&K&Val&Entry&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Mm).
assert(Bhp:w2n cell+8<=w2n hp).
{ pose proof State as(hp0&a0&d0&e0&H0&Al0&Lim0&_&_&_&_&_&_&_&_&Gap0&Fit0&_&_&Btop&Lr&Lw&Ls&Lst&Top&_).
unfold Yo in H,H0;rewrite H in H0;injection H0 as<-;lia. }
pose proof(proj2 Fm cell Bhp)as Wmid.
change(memory(Yl t)cell=memory s cell);rewrite End,Finish,(YjD _ _ _ _ R),Exit.
change(memory f cell=memory s cell);rewrite<-Wz.
change(memory f cell=memory b cell);rewrite<-Wmid.
change(memory f cell=memory(Yl mid)cell);rewrite<-Entry.
exact(Ye94 en f bo arr idx w addr hp v cell Me(YAs mid en _ _ _ _ Entry Sm)Lo HiKey K Val Ev Window).
Qed.
End QasW.

Module QasX.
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
Import QeK Qaq Qek Qno Qgb Ql2 Qan QcE Q7D Q8B QHj QfL Q73 QkZ Q4K Q8C QaYE Q2G QMB Q4U QjY Qc1 QaM Qai Qa9 Qby Qaf QG Qau Qq4 Qou QaZH Qd6 Qg9 QZ Qcr QeE QaC QaZK QaZL QdS QaQ QbQ QaW QaO QaZM QbA QaZN Qa5 Qas QDi Qdc Qf3 QqZ Qah Qgm Qb2 QgO Qaad Qaae QiX Qab Qaai Qaak Qay Qak QY QAa Qbo Qa1 QRg QVj Qaaj Qbg Qag QbL QgB QCU QiL Qcw QaV Qaa Qn4 QfQ Qao Qcs Qcv Qdy Qcq Qf7 Qgg QaZD.
Import SourceSemantics.
Import QcB Qkc QasA Quw QbV Qaj.
Local Opaque guestAst Yi.
Import QasB QDG Qqd Qfd Qaaf QLF Qgv Qbf QaD QaB QdI QiZ Qo0 Qbo.

Import QaB Qgv Qae QagM QgB Qfd Qac Qbg Qaag Qou QH8 QasE Qaw QJ QaY Qd6.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import QasF QasG QasH QaK QasT QasW QasV.
Theorem Ye96 input ctxt s0 k out s t bo arr idx w addr cell nib lower rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out credit_body s ->
withdrawal_tables s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(credit_body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->w2n YG<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->w2n cell+8<=w2n(w_log w) ->FLOOKUP(globals s)YaH=Some(ValWord nib) ->w2n nib+64<=w2n cell ->memory t cell=memory s cell.
Proof.
intros D start Out Site Input Order Lo HiKey Akey U P Run Cut Front Before Journal Nib Below.
apply(Ye95 input ctxt s0 k out s t bo arr idx w addr cell lower rv D Out Site Input Order Lo HiKey Akey U P Run Cut ltac:(lia)).
- left;split;[|exact(conj Before Journal)].
change(w2n YG)with 2701132496 in Front;change sourceBase with 2701131776;lia.
- intros en z ret Enter Name Tables Addr Look Time.
apply(Ye8w input ctxt s0 k out en z bo arr idx w addr cell nib lower ret D Out Enter Tables Order Lo HiKey Addr U P Look Time);try assumption.
now rewrite Name.
Qed.
End QasX.

Module QasY.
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
Import QeK Qaq Qek Qno Qgb Ql2 Qan QcE Q7D Q8B QHj QfL Q73 QkZ Q4K Q8C QaYE Q2G QMB Q4U QjY Qc1 QaM Qai Qa9 Qby Qaf QG Qau Qq4 Qou QaZH Qd6 Qg9 QZ Qcr QeE QaC QaZK QaZL QdS QaQ QbQ QaW QaO QaZM QbA QaZN Qa5 Qas QDi Qdc Qf3 QqZ Qah Qgm Qb2 QgO Qaad Qaae QiX Qab Qaai Qaak Qay Qak QY QAa Qbo Qa1 QRg QVj Qaaj Qbg Qag QbL QgB QCU QiL Qcw QaV Qaa Qn4 QfQ Qao Qcs Qcv Qdy Qcq Qf7 Qgg QaZD.
Import SourceSemantics.
Import QcB Qkc QasA Quw QbV Qaj.
Local Opaque guestAst Yi.
Import QasB QDG Qqd Qfd Qaaf QLF Qgv Qbf QaD QaB QdI QiZ Qo0 Qbo.

Import QaB Qgv Qae QagM QgB Qfd Qac Qbg Qaag Qou QH8 QasE Qaw QJ QaY Qd6.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import QasF QasG QasH QaK QasT QasV QasW QasS QasQ QasP.
Theorem Ye97 input ctxt s0 k out s t bo arr idx w addr cell nib lower rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out credit_body s ->
withdrawal_tables s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(credit_body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->w2n cell+8<=w2n bo ->
w2n(w_log w)+YJ<=w2n cell ->w2n YG<=w2n cell ->
FLOOKUP(globals s)YaH=Some(ValWord nib) ->w2n nib+64<=w2n cell ->
(forall en,reached Yas out(Yh guestFn_record_pre_state_read)en ->withdrawal_tables en bo arr idx w ->
Ye8o en w bo) ->memory t cell=memory s cell.
Proof.
intros D start Out Site W Order Lo Hi Addr U P Run Cut End Log Front Nib Below Gaps.
apply(Ye95 input ctxt s0 k out s t bo arr idx w addr cell lower rv D Out Site W Order Lo Hi Addr U P Run Cut End(or_intror(conj Log End))).
intros getter z ret Here Same Tables Key Get Time.
apply(Ye8v input ctxt s0 k out getter z bo arr idx w addr cell lower ret D Out Here Tables Order Lo Hi Key U P Get Time(or_introl End)).
intros en fin value At Ge Te Ae Read Tfin.
apply(Ye8s input ctxt s0 k en fin bo arr idx w addr cell nib value lower D
(Yn _ _ _ _ _ _ Out At)Te Lo Hi Ae Front End ltac:(lia));try assumption.
- intros x Visit Wx;exact(Gaps x(Yn _ _ _ _ _ _ At Visit)Wx).
- now rewrite Ge,Same.
Qed.
End QasY.

Module QasZ.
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
Import QeK Qaq Qek Qno Qgb Ql2 Qan QcE Q7D Q8B QHj QfL Q73 QkZ Q4K Q8C QaYE Q2G QMB Q4U QjY Qc1 QaM Qai Qa9 Qby Qaf QG Qau Qq4 Qou QaZH Qd6 Qg9 QZ Qcr QeE QaC QaZK QaZL QdS QaQ QbQ QaW QaO QaZM QbA QaZN Qa5 Qas QDi Qdc Qf3 QqZ Qah Qgm Qb2 QgO Qaad Qaae QiX Qab Qaai Qaak Qay Qak QY QAa Qbo Qa1 QRg QVj Qaaj Qbg Qag QbL QgB QCU QiL Qcw QaV Qaa Qn4 QfQ Qao Qcs Qcv Qdy Qcq Qf7 Qgg QaZD.
Import SourceSemantics.
Import QcB Qkc QasA Quw QbV Qaj.
Local Opaque guestAst Yi.
Import QasB QDG Qqd Qfd Qaaf QLF Qgv Qbf QaD QaB QdI QiZ Qo0 Qbo.

Import QaB Qgv Qae QagM QgB Qfd Qac Qbg Qaag Qou QH8 QasE Qaw QJ QaY Qd6.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import QasF QasG QasH QaK Qdb QasI Qhm QaIk Qak QaN.
Import alist.
Import QasX QasK QasY QasP.
Definition Ye98 {F}(out:state 64 F)bo arr idx w(cell:word 64):=
(w2n cell+8<=w2n(w_bs w) /\w2n cell+8<=w2n(w_log w)) \/
(w2n cell+8<=w2n bo/\w2n(w_log w)+YJ<=w2n cell/\
forall en,reached Yas out(Yh guestFn_record_pre_state_read)en ->withdrawal_tables en bo arr idx w ->
Ye8o en w bo).
Theorem Ye99 input ctxt s0 k out s t bo arr idx w rows j count lower cell nib:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out withdraw_credit_call s ->
withdrawal_tables s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*count<=w2n(w_bs w) ->j<count ->
Ya s(strlit "w")(Ygp rows(n2w j)44) ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(withdraw_credit_call,s)=(None,t) ->lower<=clock t ->w2n YG<=w2n cell ->Ye98 out bo arr idx w cell ->FLOOKUP(globals s)YaH=Some(ValWord nib) ->w2n nib+64<=w2n cell ->memory t cell=memory s cell.
Proof.
intros D start Out Site State Order Lo Size Active Row U P Run Time Front Window Nib Below.
assert(Code:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(C:code s=Yi)by(exact(YP _ _ Code _ _(Yn _ _ _ _ _ _ Out Site))).
destruct(YbC _ _ _ _ _ Run Logic.I)as(vs&pc&ls&rt&v&z&Args&L&Body&_& ->).
set(addr:=withdrawal_row_address rows j).
assert(K:eval s(Op asm.Add[Var Local(strlit "w");Const(n2w 16)])=Some(ValWord addr))by(exact(Ybd s _ _ _ Row)).
change(extra.OPT_MMAP(eval s)[Op asm.Add[Var Local(strlit "w");Const(n2w 16)];Var Local(strlit "wei")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite K in Args;destruct(eval s(Var Local(strlit "wei")))as[amount|]eqn:Amount;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "create_ether")=Some([(strlit "addr",One);(strlit "amount",Comb[One;One;One;One])],(credit_body,One)))by(vm_compute;reflexivity).
pose proof L as Lookup;unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Path:reached Yas out credit_body en).
{ eapply reached_child;[exact Site|unfold withdraw_credit_call,Yzk;apply called_run with(rt:=One);exists[ValWord addr;amount];split;[cbn[extra.OPT_MMAP];rewrite K,Amount;reflexivity|split;[exact Lookup|exact(YkC _ _ _ _ Run)]]]. }
destruct(withdrawal_row_in_input rows(w_bs w)j count Lo Size Active)as(Begin&End).
change(memory z cell=memory en cell);destruct Window as[(Before&Journal)|(EndCell&Log&Gaps)].
- exact(Ye96 input ctxt s0 k out en z bo arr idx w addr cell nib lower v D Out Path
(YAs s en _ _ _ _ eq_refl State)Order Begin End eq_refl U P Body Time Front Before Journal Nib Below).
- exact(Ye97 input ctxt s0 k out en z bo arr idx w addr cell nib lower v D Out Path
(YAs s en _ _ _ _ eq_refl State)Order Begin End eq_refl U P Body Time EndCell Log Front Nib Below Gaps).
Qed.

Import QasJ QasK QiQ Qa0 QdY QZB.
Theorem Ye9A input ctxt s0 k out s t bo arr idx w rows j n lower cell nib:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out withdrawal_iteration s ->
withdrawal_tables s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*n<=w2n(w_bs w) ->j<n ->
Ya s(strlit "wd")rows ->Ya s(strlit "i")(n2w j) ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(withdrawal_iteration,s)=(None,t) ->lower<=clock t ->w2n YG<=w2n cell ->Ye98 out bo arr idx w cell ->FLOOKUP(globals s)YaH=Some(ValWord nib) ->w2n nib+64<=w2n cell ->memory t cell=memory s cell.
Proof.
intros D start Out Site W Order Lo Span Live Rows Iw U P Run Time Front Window Nib Below.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(Yym _ _ _ _ _ _ _ _ Site Run)as(raw&u&V&A1&B1& ->).
change(eval s(indexed_address(strlit "wd")(strlit "i")44)=Some raw)in V;rewrite(Yus s _ _ _ _ 44 Rows Iw)in V;injection V as<-.
destruct(Yym _ _ _ _ _ _ _ _ A1 B1)as(amt&z&_&A2&B2& ->).
lazymatch type of B2 with evaluate(_,?YOg)=_=>set(b:=YOg)in*end.
assert(Mb:mapped b)by(exact(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out A2))).
destruct(Ye8a _ _ _ _ _ _(strlit "u256_mul")_ _(proj1 Mb)ltac:(vm_compute;reflexivity)A2 B2)
as(v&en&last&A3&L&B3&Mem&G&Dom&Byte&Exit&Clock).
destruct(Ya4 _ _ _ _ B3)as(mid&Credit&Rest).
assert(R:Ya en(strlit "w")(Ygp rows(n2w j)44)).
{ unfold Ya;rewrite L;unfold b;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(We:withdrawal_tables en bo arr idx w)by(exact(Yd4f bo arr idx w b en Mem G Dom Byte(YAs s b _ _ _ _ eq_refl W))).
assert(Cut:lower<=clock mid)by(pose proof(evaluate_clock _ _ _ _ Rest);change(lower<=clock z)in Time;lia).
assert(At:reached Yas out withdraw_credit_call en)by(eapply reached_child;[exact A3|apply seq_left_run]).
assert(Ne:FLOOKUP(globals en)YaH=Some(ValWord nib))by(rewrite G;exact Nib).
pose proof(Ye99 input ctxt s0 k out en mid bo arr idx w rows j n lower cell nib D Out At We Order Lo Span Live R U P Credit Cut Front Window Ne Below)as Mid.
destruct(Ya4 _ _ _ _ Rest)as(after&Clear&Inc).
assert(Cm:memory after=memory mid).
{ rewrite evaluate_eqn in Clear;cbn[evaluate_body eval]in Clear;destruct(is_valid_value _ _ _ _)in Clear;[injection Clear as<-;reflexivity|discriminate Clear]. }
assert(F:Yl last=Yl after).
{ rewrite evaluate_eqn in Inc;cbn[evaluate_body]in Inc;destruct(eval after _)as[val|]in Inc;[|discriminate Inc];destruct(is_valid_value _ _ _ _)in Inc;[injection Inc as<-;reflexivity|discriminate Inc]. }
lazymatch type of Exit with Yl ?x=_=>change(memory(Yl x)cell=memory s cell)end;rewrite Exit,F;change(memory after cell=memory b cell);rewrite Cm,Mid,Mem;reflexivity.
Qed.

Import QZB Qds Qh8.
Theorem Ye9B input ctxt s0 k out bo arr idx w rows n lower cell nib:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*n<=w2n(w_bs w) ->
n<=2^32 ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->
w2n YG<=w2n cell ->Ye98 out bo arr idx w cell ->w2n nib+64<=w2n cell ->
forall s t j,reached Yas out(While withdrawal_guard withdrawal_iteration)s ->
withdrawal_tables s bo arr idx w ->Ya s(strlit "wd")rows ->Ya s(strlit "i")(n2w j) ->Ya s(strlit "nwd")(n2w n) ->j<=n ->
evaluate(While withdrawal_guard withdrawal_iteration,s)=(None,t) ->lower<=clock t ->FLOOKUP(globals s)YaH=Some(ValWord nib) ->memory t cell=memory s cell.
Proof.
intros D start Out Order Lo Size Cap U P Front Window Below s;remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->t j Site W Rows Iw Nw Bound Run Time Nib;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s withdrawal_guard)as[[[flag]| |]|]eqn:G;try discriminate Run.
destruct(negb _)eqn:On in Run;[|injection Run as<-;reflexivity].
assert(Nz:flag<>n2w 0)by(intro Eq;subst;discriminate On).
pose proof(Yc7p s "nwd" j n flag Bound Cap Iw Nw G Nz)as Live.
destruct(clock s=?0)eqn:Tick;[discriminate Run|apply N.eqb_neq in Tick].
pose proof(reached_child _ _ _ _ _ _ Site(while_body_run _ _ _ _ G Nz Tick))as Here.
destruct(evaluate(withdrawal_iteration,dec_clock s))as[[r|]mid]eqn:Body in Run.
- pose proof(YfQ withdrawal_iteration eq_refl _ _ _ Body)as Ordinary;destruct r;try discriminate;contradiction.
- pose proof(evaluate_clock _ _ _ _ Run)as Past.
pose proof(Ye8c input ctxt s0 k out(dec_clock s)mid bo arr idx w rows j n lower D Out Here(YAs s _ _ _ _ _ eq_refl W)Order Lo Size Live Rows Iw U P Body ltac:(lia))as Mid.
assert(L:clock mid<clock s)by(pose proof(evaluate_clock _ _ _ _ Body)as Cl;change(clock mid<=clock s-1)in Cl;lia).
pose proof(YhS(strlit "i")withdrawal_iteration 1 eq_refl(dec_clock s)(n2w j)Iw)as Inc.
pose proof(YhS(strlit "nwd")withdrawal_iteration 0 eq_refl(dec_clock s)(n2w n)Nw)as Count.
pose proof(YhS(strlit "wd")withdrawal_iteration 0 eq_refl(dec_clock s)rows Rows)as Array.
rewrite Body,word_add_n2w in Inc;rewrite Body,(proj1 WORD_ADD_0)in Count,Array.
pose proof(Ye9A input ctxt s0 k out(dec_clock s)mid bo arr idx w rows j n lower cell nib D Out Here(YAs s _ _ _ _ _ eq_refl W)Order Lo Size Live Rows Iw U P Body ltac:(lia)Front Window Nib Below)as Keep.
assert(C0:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(C:code(dec_clock s)=Yi)by(exact(YP _ _ C0 _ _(Yn _ _ _ _ _ _ Out Here))).
assert(Nm:FLOOKUP(globals mid)YaH=Some(ValWord nib))by(rewrite(Yap _ _(proj1 nibble_key_checked)(withdrawal_iteration,dec_clock s)C eq_refl _ _ Body);exact Nib).
change(memory mid cell=memory s cell)in Keep;rewrite<-Keep;exact(IH(clock mid)L mid eq_refl t(j+1)(reached_child _ _ _ _ _ _ Site(while_next_run _ _ _ _ _ _ G Nz Tick Body(or_introl eq_refl)))Mid Array Inc Count ltac:(lia)Run Time Nm).
Qed.
End QasZ.

Module Qasa.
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
Import QeK Qaq Qek Qno Qgb Ql2 Qan QcE Q7D Q8B QHj QfL Q73 QkZ Q4K Q8C QaYE Q2G QMB Q4U QjY Qc1 QaM Qai Qa9 Qby Qaf QG Qau Qq4 Qou QaZH Qd6 Qg9 QZ Qcr QeE QaC QaZK QaZL QdS QaQ QbQ QaW QaO QaZM QbA QaZN Qa5 Qas QDi Qdc Qf3 QqZ Qah Qgm Qb2 QgO Qaad Qaae QiX Qab Qaai Qaak Qay Qak QY QAa Qbo Qa1 QRg QVj Qaaj Qbg Qag QbL QgB QCU QiL Qcw QaV Qaa Qn4 QfQ Qao Qcs Qcv Qdy Qcq Qf7 Qgg QaZD.
Import SourceSemantics.
Import QcB Qkc QasA Quw QbV Qaj.
Local Opaque guestAst Yi.
Import QasB QDG Qqd Qfd Qaaf QLF Qgv Qbf QaD QaB QdI QiZ Qo0 Qbo.

Import QaB Qgv Qae QagM QgB Qfd Qac Qbg Qaag Qou QH8 QasE Qaw QJ QaY Qd6.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import QasF QasG QasH QaK Qdb QasI Qhm QaIk Qak QaN.
Import alist.
Import QasJ QasK QiQ Qa0 QdY QZB Qds QaZ Qrr QKg QjY Qek QeQ.
Definition withdrawal_inputs {F} := @QeQ.withdrawal_inputs F.
Definition withdrawal_merge:=Yzk(strlit "incorporate_tx_into_block")[].
Lemma returning_input_decl {F} root(start s t:state 64 F)key sh e q ret:
reached root start(Dec key sh e q)s ->evaluate(Dec key sh e q,s)=(Some(panSem.Return ret),t) ->
exists v z,eval s e=Some v/\reached root start q(set_var key v s) /\evaluate(q,set_var key v s)=(Some(panSem.Return ret),z) /\t=YcQ s z key.
Proof.
intros Site Run;destruct(YDe _ _ _ _ _ _ _ _ _ Site Run)as(v&z&V&_&A&E).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(x&y&X&Y& ->);rewrite V in X;injection X as<-;rewrite E in Y;injection Y as<-;exists v,z;auto.
Qed.
Lemma withdrawal_field_read {F}(s:state 64 F)pl off value v:Ya s(strlit "pl")pl ->Yj s pl off=panSem.Word value ->
eval s(panLang.Load One(Op asm.Add[Var Local(strlit "pl");Const(n2w off)]))=Some v ->v=ValWord value.
Proof.
intros P W;cbn[eval extra.OPT_MMAP];rewrite P;change(mem_load One(pl+(n2w off+n2w 0))%w(memaddrs s)(memory s)(structs s)=Some v ->v=ValWord value).
rewrite(proj1 WORD_ADD_0);cbn[mem_load mem_load_f];destruct(classical_dec _);[unfold Yj in W;rewrite W;intros[= <-];reflexivity|discriminate].
Qed.
Import QasZ Qh8.
End Qasa.

Module QS0.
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
Import QeK Qaq Qek Qno Qgb Ql2 Qan QcE Q7D Q8B QHj QfL Q73 QkZ Q4K Q8C QaYE Q2G QMB Q4U QjY Qc1 QaM Qai Qa9 Qby Qaf QG Qau Qq4 Qou QaZH Qd6 Qg9 QZ Qcr QeE QaC QaZK QaZL QdS QaQ QbQ QaW QaO QaZM QbA QaZN Qa5 Qas QDi Qdc Qf3 QqZ Qah Qgm Qb2 QgO Qaad Qaae QiX Qab Qaai Qaak Qay Qak QY QAa Qbo Qa1 QRg QVj Qaaj Qbg Qag QbL QgB QCU QiL Qcw QaV Qaa Qn4 QfQ Qao Qcs Qcv Qdy Qcq Qf7 Qgg QaZD.
Import SourceSemantics.
Import QcB Qkc QasA Quw QbV Qaj.
Local Opaque guestAst Yi.
Import QasB QDG Qqd Qfd Qaaf QLF Qgv Qbf QaD QaB QdI QiZ Qo0 Qbo.

Import QaB Qgv Qae QagM QgB Qfd Qac Qbg Qaag Qou QH8 QasE Qaw QJ QaY Qd6.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import QasF QasG QasH QaK Qdb QasI Qhm QaIk Qak QaN.
Import alist.
Import QasJ QasK QiQ Qa0 QdY QZB Qds QaZ Qrr QKg QjY Qek QeQ Qasa.
Definition withdrawal_inputs {F} := @Qasa.withdrawal_inputs F.
Definition withdrawal_merge:=Qasa.withdrawal_merge.
Definition returning_input_decl {F} := @Qasa.returning_input_decl F.
Definition withdrawal_field_read {F} := @Qasa.withdrawal_field_read F.
End QS0.

Module QEt.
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
Import QN QT Qaf QJ Qbu QbX QaO QaT Qqu Qco QbO Qay Qap Qaa.

Import QdT QfF.
Local Opaque evaluate Yi.
Local Abbreviation YhM:= (Yh guestFn_merge_tx_into_block).

Import Qax.
Local Abbreviation YcSl:= (Yh guestFn_update_builder_from_tx).
Import Qjw QZY QUi QarY QDi Qas9 QI5 QhV QaZ QaB QLL Qaa QG QaH Qah Qvp.
Definition YPW:=map strlit["idx_start_account";"get_code";"add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"].
Definition account_scan_writer f:=Yv7 YcSm f||Yv7 YPW f.






Import QS0 Qds QaQ QaW Qc8 Qab.
End QEt.

Module Qasb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import extra.
Import Qdv Qax Qih Qck Qao QJ Qaf QT QN Qjn QU QdT QEt Qary Qas0 Qeq QcG.
Definition Ye9C:=map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"].
Definition Y0m:=map Yh[guestFn_add_balance_change;guestFn_add_nonce_change;guestFn_add_code_change;guestFn_bal_remove_change].
Definition Ye9D:=Eval vm_compute in call_closure 5000[]Ye9C.
Definition Ye9E(f:funname):=existsb(fun g=>bool_decide(g=f))Ye9D.
Definition Ye9F(p:prog 64):=match p with
|Call _ f args|DecCall _ _ f args _=>YIz f&&negb(match args with Var Global k::_=>bool_decide(k=strlit "bal_accounts")|_=>false end)
|_=>false end.
Definition delete_start(p:prog 64):=match p with
|Dec k _ _(Dec t _ _(DecCall l _ f _(Seq(If _ _ _)_)))=>
bool_decide(k=strlit "klen") &&bool_decide(t=strlit "stride") &&bool_decide(l=strlit "leaf") &&bool_decide(f=strlit "htab_find_leaf")
|_=>false end.
Definition Ye9G(p:prog 64):=match p with
|DecCall _ _ f _ _=>bool_decide(f=strlit "bal_ensure_account") ||bool_decide(f=strlit "htab_get")
|_=>false end.
Example vector_calls_checked:
forallb(YaG Ye9F Ye9E)(functions guestAst)=true/\
forallb(YaG delete_start Ye9E)(functions guestAst)=true/\
forallb(YaG Ye9G QcG.writer_family)(functions guestAst)=true/\
delete_start(Yh guestFn_htab_del)=true/\
forallb(fun p=>excludes_site Ye9F Ye9E p&&excludes_site delete_start Ye9E p&&
Ye9G p&&YCI p&&negb(YFF p))Y0m=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma Ye9H:~List.In(strlit "idx_start_account")Ye7P.
Proof. intros[E|[E|[E|[E|[E|[E|[]]]]]]];discriminate. Qed.
Lemma Ye9I:~List.In(strlit "get_code")Ye7P.
Proof. intros[E|[E|[E|[E|[E|[E|[]]]]]]];discriminate. Qed.
Local Opaque functions guestAst Yi.
Lemma Ye9J f(vs:list(panSem.v 64))p ls rt:List.In f YPW ->List.In f Ye7P ->
lookup_code Yi f vs=Some(p,(ls,rt)) ->List.In p Y0m.
Proof.
intros Name V Look;destruct Name as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
- exact(False_rect _(Ye9H V)).
- exact(False_rect _(Ye9I V)).
- lookup_merge_table_body Look(Yh guestFn_add_balance_change);cbn[Y0m List.map List.In];tauto.
- lookup_merge_table_body Look(Yh guestFn_add_nonce_change);cbn[Y0m List.map List.In];tauto.
- lookup_merge_table_body Look(Yh guestFn_add_code_change);cbn[Y0m List.map List.In];tauto.
- lookup_merge_table_body Look(Yh guestFn_bal_remove_change);cbn[Y0m List.map List.In];tauto.
Qed.
Lemma Ye9K p:List.In p Y0m ->
excludes_site Ye9F Ye9E p=true/\excludes_site delete_start Ye9E p=true/\
Ye9G p=true/\YCI p=true/\YFF p=false.
Proof.
intros I;destruct vector_calls_checked as(_&_&_&_&All);rewrite forallb_forall in All;specialize(All _ I).
repeat rewrite Bool.andb_true_iff in All;destruct All as((((A&B) &C) &D) &E);apply Bool.negb_true_iff in E;tauto.
Qed.

Lemma Ye9L {F} p(s u:state 64 F):
List.In p Y0m ->code s=Yi ->~reached p s(Yh guestFn_htab_del)u.
Proof.
intros P C At;destruct vector_calls_checked as(_&Safe&_&Yes&_).
destruct(Ye9K p P)as(_&Check&_).
pose proof(YaT _ _ Safe p s _ u C Check At);congruence.
Qed.
End Qasb.

Module Qasc.
Import Base Classical.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf Qao Qax Qck Qjn.
Local Abbreviation YhM:= (Yh guestFn_merge_tx_into_block).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qqu QU.
Import words.
Import asm.
Import QlO QU.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Definition union_header(p:prog 64):=match p with
|Dec k One(panLang.Load One(Op asm.Add[Var Local src;panLang.Const off])) (Dec i One _(Seq(While _ _)_)) =>
bool_decide(k=strlit "cap" /\src=strlit "src" /\off=n2w 24/\i=strlit "i")
|_=>false end.
Definition named_union f:=bool_decide(f=strlit "htab_union_into").


Local Opaque Yi evaluate guestAst.
End Qasc.

Module Qasd.
Import Base Classical.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf Qao Qax Qck Qjn.
Local Abbreviation YhM:= (Yh guestFn_merge_tx_into_block).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qqu QU.
Import words.
Import asm.
Import QlO QU.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import Qasc Qih Qac QbD.
Import list.
Import QOI QdT Qbl QWw QLL Qyw Qas QaH Qad QaI QU QY QG QQ Qae Qab QUi QDi QaO QMJ.
Definition Ye9M {F}(en:state 64 F)ts cell pins dst:=
exists(hp:word 64)r,Yx r=dst/\Yo en hp/\w2n hp<=w2n Yz/\Ybe en hp r/\
forall a,YER ts cell pins a ->YdhR hp r a.


Lemma Ye9N {F}(en z:state 64 F)ts cell pins dst key value ret:
mapped en ->Ye9M en ts cell pins dst ->
Ya en(strlit "t")dst ->Ya en(strlit "key")key ->Ya en(strlit "value")value ->
evaluate(setter,en)=(Some(panSem.Return ret),z) ->forall a,YER ts cell pins a ->memory z a=memory en a.
Proof.
intros M(hp&r& <- &H&Fit&Ready&Sep)T K V Run a Own.
exact(YGT en z hp r key value ret a Ready H Fit M T K V Run(Sep a Own)).
Qed.
End Qasd.

Module Qase.
Import Base Classical.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf Qao Qax Qck Qjn.
Local Abbreviation YhM:= (Yh guestFn_merge_tx_into_block).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qqu QU.
Import words.
Import asm.
Import QlO QU.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import Qasc Qih Qac QbD.
Import list.
Import QOI QdT Qbl QWw QLL Qyw Qas QaH Qad QaI QU QY QG QQ Qae Qab QUi QDi QaO QMJ Qasd Qbj Qa5 QZ Qaq.
Lemma Ye9O {F}(en:state 64 F)hp owns rows target ts cell pins:
Yo en hp ->w2n hp<=w2n Yz ->YcY en hp owns rows ->List.In target rows ->
(forall b n,owns b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) ->
owns ts 72 ->(exists b n,owns b n/\YB b n cell) ->
(forall off tab,List.In(off,tab)pins ->off+8<=72/\tab<>Yx target/\
exists peer,List.In peer rows/\Yx peer=tab) ->
Ye9M en ts cell pins(Yx target).
Proof.
intros Hp Fit(Ready&Apart)Member Bounds Tx(base&bytes&Prior&InCell)Pins.
destruct(Ready target Member)as(Live&Frame);exists hp,target;split;[reflexivity|split;[exact Hp|split;[exact Fit|split;[exact Live|]]]].
intros addr[->|[->|(off&tab&Pin& [->| ->])]].
- exists base,bytes;destruct(Bounds _ _ Prior)as(L&Size&Top);split;[exact L|split;[exact Size|split;[exact Top|split;[apply(proj1(Yfg _ _)Frame);exact Prior|exact InCell]]]].
- destruct(Bounds _ _ Tx)as(L&Size&Top);exact(YdhS hp target owns ts 72 16 Frame Tx L Size Top ltac:(lia)).
- destruct(Bounds _ _ Tx)as(L&Size&Top);destruct(Pins _ _ Pin)as(Slot&_);exact(YdhS hp target owns ts 72 off Frame Tx L Size Top Slot).
- destruct(Pins _ _ Pin)as(_&Ne&peer&In& <-).
pose proof(proj1(Ready peer In))as(L&Width&Wide&Content).
assert(Head:YZ peer(Yx peer)88)by(left;auto).
destruct(YcA en hp _ _ _ _ Content L Wide _ _ Head)as(Base&Size&Top).
exact(YdhS hp target(YZ peer)(Yx peer)88 24
(Apart target peer Member In ltac:(congruence))Head Base Size Top ltac:(lia)).
Qed.
End Qase.

Module QNM.
Import Base Classical.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf Qao Qax Qck Qjn.
Local Abbreviation YhM:= (Yh guestFn_merge_tx_into_block).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qqu QU.
Import words.
Import asm.
Import QlO QU.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import Qasc Qih Qac QbD.
Import list.
Import QOI QdT Qbl QWw QLL Qyw Qas QaH Qad QaI QU QY QG QQ Qae Qab QUi QDi QaO QMJ QUr Qasd Qbj Qa5 QZ Qaq Qase Qbt Qbb QaW QaQ Qbd.
Definition Ye9P {F}(en:state 64 F)base off:word 64:=
match Yj en base off with Word ptr=>ptr end.
Lemma Ye9Q {F}(en:state 64 F)base specs items:
List.Forall2(YaR en base)specs items ->
map(Ye9P en base)(map record_offset specs)=map Yx items.
Proof.
intros Rows;induction Rows as[|spec item rest more((Dom&Slot) &Width&Stride)Bind IH];[reflexivity|].
cbn[map];unfold Ye9P at 1;rewrite Slot,IH;reflexivity.
Qed.
Lemma Ye9R {A B:Type}(f:A->B)xs x y:List.NoDup(map f xs) ->List.In x xs ->List.In y xs ->
f x=f y ->x=y.
Proof.
induction xs as[|h tl IH];cbn;[tauto|].
intros ND X Y E;inversion ND as[|? ? Fresh Rest];subst.
destruct X as[<-|X],Y as[<-|Y];auto.
- exfalso;apply Fresh;rewrite E;apply in_map;exact Y.
- exfalso;apply Fresh;rewrite<-E;apply in_map;exact X.
Qed.
Definition Ye9S(pins:list(N*word 64)):=
forall off tab,List.In(off,tab)pins ->List.In off[24;32;48].

Lemma Ye9T pins:
map fst pins=[24;32;48] ->Ye9S pins.
Proof.
intros Offsets off tab Present;rewrite<-Offsets;exact(in_map fst pins(off,tab)Present).
Qed.

Lemma Ye9U pins:Ye9S pins ->Y1x pins.
Proof.
intros Peers off tab Present.
destruct(Peers off tab Present)as[<-|[<-|[<-|[]]]];vm_compute;tauto.
Qed.

Lemma Ye9V {F}(en:state 64 F)tx pins fresh:
List.Forall2(YaR en tx)tx_rows fresh ->List.NoDup(map Yx fresh) ->
Ye9S pins ->
(forall off tab,List.In(off,tab)pins ->Yj en tx off=Word tab) ->
forall off tab,List.In(off,tab)pins ->
off+8<=72/\tab<>Ye9P en tx 40/\exists peer,List.In peer fresh/\Yx peer=tab.
Proof.
intros Bind ND Offsets Slots off tab In.
pose proof(Ye9Q en tx _ _ Bind)as Rows.
pose proof(Offsets off tab In)as O.
assert(Here:List.In off(map record_offset tx_rows))by(destruct O as[<-|[<-|[<-|[]]]];vm_compute;tauto).
assert(Val:Ye9P en tx off=tab)by(unfold Ye9P;now rewrite(Slots _ _ In)).
split;[destruct O as[<-|[<-|[<-|[]]]];lia|split].
- intros Same;rewrite<-Rows in ND.
assert(E:off=40)by(apply(Ye9R(Ye9P en tx) (map record_offset tx_rows)off 40 ND Here ltac:(vm_compute;tauto));congruence).
destruct O as[<-|[<-|[<-|[]]]];discriminate E.
- assert(Mem:List.In tab(map Yx fresh))by(rewrite<-Rows,<-Val;apply in_map;exact Here).
apply in_map_iff in Mem as(peer&Eq&Peer);exists peer;auto.
Qed.
End QNM.

Module Qasf.
Import Base Classical.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf Qao Qax Qck Qjn.
Local Abbreviation YhM:= (Yh guestFn_merge_tx_into_block).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qqu QU.
Import words.
Import asm.
Import QlO QU.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import Qasc Qih Qac QbD.
Import list.
Import QOI QdT Qbl QWw QLL Qyw Qas QaH Qad QaI QU QY QG QQ Qae Qab QUi QDi QaO QMJ Qasd Qbj Qa5 QZ Qaq Qase Qbt Qbb QaW QaQ Qbd QNM Qb1 Qcl Qbs Qeb QFL.
Lemma Ye9W {A:Type}(xs ys:list A):List.NoDup(xs++ys) ->
List.NoDup ys/\(forall x,List.In x xs -> ~List.In x ys).
Proof.
induction xs as[|h tl IH];cbn;intros ND;[split;[exact ND|tauto]|].
inversion ND as[|? ? None Rest];subst;destruct(IH Rest)as(End&Disjoint).
split;[exact End|intros x[<-|In]Right;[apply None;apply in_or_app;auto|exact(Disjoint x In Right)]].
Qed.
Lemma Ye9X {F}(en:state 64 F)hp owns old fresh tx cell pins tab:
Yo en hp ->w2n hp<=w2n Yz ->YcY en hp owns(old++fresh) ->
List.NoDup(map Yx(old++fresh)) ->List.Forall2(YaR en tx)tx_rows fresh ->
(forall b n,owns b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) ->
owns tx 72 ->(exists b n,owns b n/\YB b n cell) ->
Ye9S pins ->(forall off p,List.In(off,p)pins ->Yj en tx off=Word p) ->
(List.In tab(map Yx old) \/tab=Ye9P en tx 40) ->
Ye9M en tx cell pins tab.
Proof.
intros Hp Fit G ND Rows Bounds Tx Prior Offsets Slots Dest.
rewrite map_app in ND;destruct(Ye9W _ _ ND)as(Fresh&Cross).
pose proof(Ye9V en tx pins fresh Rows Fresh Offsets Slots)as P.
assert(Bind:tab=Ye9P en tx 40 ->List.In tab(map Yx fresh)).
{ intros ->;rewrite<-(Ye9Q en tx _ _ Rows);apply in_map;vm_compute;tauto. }
assert(Any:List.In tab(map Yx(old++fresh))).
{ rewrite map_app;apply in_or_app;destruct Dest as[D|D];[left;exact D|right;exact(Bind D)]. }
apply in_map_iff in Any as(target&E&Mem);rewrite<-E.
refine(Ye9O en hp owns _ target tx cell pins Hp Fit G Mem Bounds Tx Prior _).
intros off p Pin;destruct(P off p Pin)as(Size&Ne&peer&In&Ptr).
split;[exact Size|split;[|exists peer;split;[apply in_or_app;auto|exact Ptr]]].
intros Same;destruct Dest as[OldPtr|Code];[|congruence].
apply(Cross tab OldPtr);rewrite<-E,<-Same,<-Ptr;apply in_map;exact In.
Qed.
End Qasf.

Module Qasg.
Import Qar.
Import Base Classical.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf Qao Qax Qck Qjn.
Local Abbreviation YhM:= (Yh guestFn_merge_tx_into_block).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qqu QU.
Import words.
Import asm.
Import QlO QU.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import Qasc Qih Qac QbD.
Import list.
Import QOI QdT Qbl QWw QLL Qyw Qas QaH Qad QaI QU QY QG QQ Qae Qab QUi QDi QaO QMJ Qasd Qbj Qa5 QZ Qaq Qase Qbt Qbb QaW QaQ Qbd QNM Qb1 Qcl Qbs Qeb QFL Qasf.
Definition Ye9Y {F}(en:state 64 F)bs tx cell:=
exists hp owns old fresh,Yo en hp/\w2n hp<=w2n Yz/\YcY en hp owns(old++fresh) /\
List.NoDup(map Yx(old++fresh)) /\List.Forall2(YaR en bs)(block_rows++[YaF])old/\
List.Forall2(YaR en tx)tx_rows fresh/\(forall b n,owns b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) /\
owns bs 80/\owns tx 72/\(exists b n,owns b n/\YB b n cell).
Theorem Ye9Z {F}(en:state 64 F)bs pl rows n bo arr tx log builder cell:
YaZ en bs pl rows n bo arr tx log builder ->88<=w2n cell ->w2n cell+8<=w2n bs ->
Ye9Y en bs tx cell.
Proof.
intros(hp&old&fresh&H&_&Hi&Order&_&_&_&B&T&Unique&Gr&Bounds)Low High.
exists hp, (Ydi(Ybq bs pl rows n log bo arr builder tx)tx),old,fresh.
split;[exact H|split;[exact Hi|split;[apply Y3Y;exact Gr|split;[exact Unique|split;[exact B|split;[exact T|split;[exact Bounds|split;[|split]]]]]]]].
- left;left;auto.
- right;auto.
- exists(n2w 88),(w2n bs+80-88);split;[left;unfold Ybq;right;right;right;right;right;auto|].
unfold YB;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
Theorem Ye9a {F}(en:state 64 F)bs tx cell pins tab:
Ye9Y en bs tx cell ->Ye9S pins ->
(forall off p,List.In(off,p)pins ->Yj en tx off=Word p) ->
((exists off,List.In off(map record_offset block_rows) /\Yj en bs off=Word tab) \/Yj en tx 40=Word tab) ->
Ye9M en tx cell pins tab.
Proof.
intros(hp&owns&old&fresh&H&Fit&Group&ND&B&T&Bounds&Bs&Tx&Cell)Offsets Slots D.
apply(Ye9X en hp owns old fresh tx cell pins tab H Fit Group ND T Bounds Tx Cell Offsets Slots).
destruct D as[(off&In&Field)|Field].
- left;rewrite<-(Ye9Q en bs _ _ B).
assert(Ptr:Ye9P en bs off=tab)by(unfold Ye9P;now rewrite Field).
rewrite<-Ptr;apply in_map;rewrite map_app;apply in_or_app;auto.
- right;unfold Ye9P;now rewrite Field.
Qed.
End Qasg.

Module Qash.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qeb QaB QU QZ QQ QaQ Qas QY Qac QbQ QaW Qa5 Qbt QNM Qb1 Qaz Qasg QMJ Qasd.
Open Scope N_scope.
Lemma Ye9b {F}(s t:state 64 F)bs pl rows n bo arr tx log builder cell pins:
mapped s ->YaZ s bs pl rows n bo arr tx log builder ->
88<=w2n cell ->w2n cell+8<=w2n bs ->Ye9S pins ->
(forall off tab,List.In(off,tab)pins ->Yj s tx off=Word tab) ->
let addr:=YE bs in w2n addr+64<=dimword 64 ->Ya s(strlit "k")addr ->evaluate(YdX 40 "k",s)=(None,t) ->
forall a,YER tx cell pins a ->memory t a=memory s a.
Proof.
intros M G Low High Offsets Bind addr FitKey Addr Run;pose proof G as(hp&old&fresh&H&Al&End&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Gr&Bounds).
set(row:=Build_record_table 40 52 56 8).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct(Ybl s tx tx_rows fresh row Tx Member)as(pre&item&post&_& (Slot&_)).
destruct(Yk9 s t 40 "k" tx(Yx item)addr(proj1 M)Ts Slot Addr Run)
as(en&fin&rv&T&K&V&Entry&Body&Exit).
assert(Ge:YaZ en bs pl rows n bo arr tx log builder)
by(change(YaZ(Yl en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(Se:Yj en tx(record_offset row)=Word(Yx item))
by(change(Yj(Yl en)tx(record_offset row)=Word(Yx item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Slots:forall off tab,List.In(off,tab)pins ->Yj en tx off=Word tab).
{ intros off tab In;change(Yj(Yl en)tx off=Word tab);rewrite Entry;exact(Bind off tab In). }
pose proof(Ye9Z en bs pl rows n bo arr tx log builder cell Ge Low High)as Group.
pose proof(Ye9a en bs tx cell pins(Yx item)Group Offsets Slots(or_intror Se))as Layout.
intros a Read;change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry.
exact(Ye9N en fin tx cell pins _ addr(n2w 1)rv Me Layout T K V Body a Read).
Qed.
End Qash.

Module Qasi.
Import Qar.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import QDi Qgm Qcr QaC QgO Qb1 Qdc Qbt QcF Qbd QaW Qae Qad QZ Qbs Qcl Qaq QY QaH.
Open Scope N_scope.
Import QbA QaQ Qas QaO Qbb Qa5 QbQ Qbt.
Import lemmas.
Lemma Ye9c {F}(en:state 64 F)bs pl rows n bo arr tx log builder(scratch:word 64)off tab hp:
let owns:=Ydi(Ybq bs pl rows n log bo arr builder tx)tx in
YaZ en bs pl rows n bo arr tx log builder ->Yo en hp ->
(exists b len,owns b len/\w2n b<=w2n scratch/\w2n scratch+64<=w2n b+len) ->
w2n scratch+64<=w2n tx ->List.In off(map record_offset tx_rows) ->off+8<=72 ->
Yj en tx off=Word tab ->
forall a,a=(tx+n2w off)%w \/a=(tab+n2w 24)%w ->w2n a+8<=w2n hp/\(w2n a+8<=w2n scratch \/w2n scratch+64<=w2n a).
Proof.
intros owns(h&old&fresh&H&A&Hi&BsFit&TxFit&Bs&Ts&B&T&Unique&Gr&Bounds)
Ptr0(b&len&Buf&Lo&E)High Row Off Slot a Sel.
unfold Yo in H;rewrite Ptr0 in H;injection H as<-;destruct Sel as[->| ->].
- rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- apply in_map_iff in Row as(spec& <- &In).
destruct(Ybl en tx _ _ spec T In)as(pre&peer&post&Eq& (_&Field) &Size&Stride).
rewrite Slot in Field;injection Field as Ptr.
assert(Member:List.In peer(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Gr peer Member)as(Ready&Apart).
assert(Head:YZ peer(Yx peer)88)by(left;auto).
destruct(Yda en hp peer _ _ Ready Head)as(Start&End).
destruct(Apart b len _ _ Buf Head)as[Left|Right].
all:rewrite<-Ptr in*;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qasi.

Module Qasj.
Import Qar.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import QDi Qgm Qcr QaC QgO Qb1 Qdc Qbt QcF Qbd QaW Qae Qad QZ Qbs Qcl Qaq QY QaH QUr.
Open Scope N_scope.
Import QbA QaQ Qas QaO Qbb Qa5 QbQ Qbt.
Import lemmas.
Import QMJ Qasi.
Lemma Ye9d {F}(en:state 64 F)bs pl rows n bo arr tx log builder(scratch:word 64)hp cell pins:
let owns:=Ydi(Ybq bs pl rows n log bo arr builder tx)tx in
YaZ en bs pl rows n bo arr tx log builder ->Yo en hp ->
(exists b len,owns b len/\w2n b<=w2n scratch/\w2n scratch+64<=w2n b+len) ->
w2n scratch+64<=w2n tx ->w2n cell+8<=w2n scratch ->Y1x pins ->
(forall off tab,List.In(off,tab)pins ->Yj en tx off=Word tab) ->
forall a,YER tx cell pins a ->w2n a+8<=w2n hp/\(w2n a+8<=w2n scratch \/w2n scratch+64<=w2n a).
Proof.
intros owns Gr H Buf Below Old Offsets Slots a[->|[->|(off&tab&Pin&Sel)]].
- destruct Buf as(b&len&O&L&R);destruct Gr as(h&_&_&P&_&_&_&E&_).
unfold Yo in P;rewrite H in P;injection P as<-;lia.
- destruct Gr as(h&_&_&P&_&_&_&E&_);unfold Yo in P;rewrite H in P;injection P as<-.
rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- pose proof(Offsets off tab Pin)as Row.
exact(Ye9c en bs pl rows n bo arr tx log builder scratch off tab hp Gr H Buf Below Row
(Ye6W off Row) (Slots off tab Pin)a Sel).
Qed.
End Qasj.

Module Qask.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import QDi Qgm Qcr QaC QgO Qb1 Qdc Qbt QcF Qbd QaW Qae Qad QZ Qbs Qcl Qaq QY QaH.
Open Scope N_scope.
Import QbA QaQ Qas QaO Qbb Qa5 QbQ Qbt.
Import lemmas.
Import QMJ Qasi QUr Qasj QgG Qaz.
Lemma Ye9e {F}(en:state 64 F)bs pl rows n bo arr tx log builder cell pins:
let buf:=YE bs in YaZ en bs pl rows n bo arr tx log builder ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->w2n cell+8<=w2n bs ->Y1x pins ->
(forall off p,List.In(off,p)pins ->Yj en tx off=Word p) ->
forall a,YER tx cell pins a ->w2n a+8<=w2n buf \/w2n buf+52<=w2n a.
Proof.
intros buf Gr Low High Before Offsets Slots a Pin;pose proof Gr as(hp&old&fresh&Ptr&Rest).
destruct(Ye9d en bs pl rows n bo arr tx log builder buf hp cell pins Gr Ptr
(ex_intro _ buf(ex_intro _ 64(conj(active_key_region bs pl rows n bo arr tx log builder)(conj(N.le_refl _)(N.le_refl _)))))
High ltac:(lia)Offsets Slots a Pin)as(_&Away);lia.
Qed.
End Qask.

Module Qasl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qeb QaB QU QY QQ Qb1 QAI QgG Qaz QMJ QNM Qash Qask Qbg Q0d Qab Qag QMt Qaw QbD QcI Qam Q5k QdI Qbf.
Local Opaque evaluate Yi.
Open Scope N_scope.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Theorem Ye9f {F}(s t:state 64 F)bs pl rows n bo arr tx log builder cell pins ret:
let buf:=YE bs in mapped s ->YaZ s bs pl rows n bo arr tx log builder ->
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
88<=w2n cell ->w2n cell+8<=w2n bs ->Ye9S pins ->
(forall off tab,List.In(off,tab)pins ->Yj s tx off=Word tab) ->
evaluate(getcode,s)=(Some(panSem.Return ret),t) ->forall a,YER tx cell pins a ->memory t a=memory s a.
Proof.
intros buf M G Buf Lo Floor Lc Hc Offsets Slots Run.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))as Byte.
destruct(YNO _(YbQ 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)
as[Data|(en&last&At&Body&Before&Final)].
- intros a _;now rewrite(f_equal fst Data:memory t=memory s).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s).
{ clear -At;induction At;[reflexivity|];rewrite<-IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end. }
pose proof(active_same_data s en bs pl rows n bo arr tx log builder G Before De Be)as Ge0.
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ya8 _ _ _ _ _ _ _ _ Body)as(vs&b&ls&rt&val&z&last' &A&L&Make&Tail&Close).
destruct(Ye9 val(Yo1 _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
pose proof(f_equal snd Before:globals en=globals s)as Ge.
lazymatch type of Make with evaluate(_,?entry)=_=>
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);
pose proof(YPP entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt tx);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id);
destruct(Yjp entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt tx);lia)Make)as(Gz&Around);
pose proof(Y4r entry z bs pl rows n bo arr tx log builder Ge0 Lo Floor Gz(proj1(evaluate_invariants _ _ _ _ Make)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Gz0 end.
assert(BeforeWords:forall a,YER tx cell pins a ->memory z a=memory s a).
{ intros a Pin;rewrite<-(f_equal fst Before:memory en=memory s);apply Around.
exact(Ye9e s bs pl rows n bo arr tx log builder cell pins G Lo Floor Hc(Ye9U pins Offsets)Slots a Pin). }
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in*end.
destruct(YaD(YdX 40 "k")_ _ _ _ eq_refl Tail)as(mid&Write&Last).
assert(Mu:mapped u)by exact(YQ _ _ _ _ Make Me).
assert(Key:Ya u(strlit "k")buf)by(rewrite<-EqualKey;unfold u;apply YaS).
assert(SlotsU:forall off tab,List.In(off,tab)pins ->Yj u tx off=Word tab).
{ intros off tab I;unfold Yj;change(memory z(tx+n2w off)%w=Word tab);rewrite BeforeWords;[exact(Slots off tab I)|right;right;exists off,tab;auto]. }
pose proof(Ye9b u mid bs pl rows n bo arr tx log builder cell pins Mu Gz0 Lc Hc Offsets SlotsU ltac:(change(w2n buf+64<=dimword 64);pose proof(w2n_lt tx);lia)Key Write)as W.
pose proof(YQ _ _ _ _ Write Mu)as Mm.
pose proof(Ydk _(YbQ 8)YId(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:Yy t=Yy mid)by(rewrite Final,Close;exact LastData).
intros a Pin;rewrite(f_equal fst All:memory t=memory mid),(W a Pin);exact(BeforeWords a Pin).
Qed.

Theorem Ye9g {F}(s t:state 64 F)bs pl rows n bo arr tx log builder cell pins ret:
let buf:=YE bs in mapped s ->YaZ s bs pl rows n bo arr tx log builder ->
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
88<=w2n cell ->w2n cell+8<=w2n bs ->map fst pins=[24;32;48] ->
(forall off tab,List.In(off,tab)pins ->Yj s tx off=Word tab) ->
evaluate(getcode,s)=(Some(panSem.Return ret),t) ->forall a,YER tx cell pins a ->memory t a=memory s a.
Proof.
intros buf M G Key Lo High C Before Offsets Slots Run.
exact(Ye9f s t bs pl rows n bo arr tx log builder cell pins ret M G Key Lo High C Before(Ye9T pins Offsets)Slots Run).
Qed.
End Qasl.

Module Qasm.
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
Import QN QT Qaf QJ Qbu QbX QaO QaT Qqu Qco QbO Qay Qap Qaa.

Import QdT QfF.
Local Opaque evaluate Yi.
Local Abbreviation YhM:= (Yh guestFn_merge_tx_into_block).

Import Qax.
Local Abbreviation YcSl:= (Yh guestFn_update_builder_from_tx).
Import Qjw QZY QUi QarY QDi Qas9 QI5 QhV QaZ QaB QLL Qaa QG QaH Qah Qvp QEt QMJ Qbi Qas7 Qas0 QQ Qab.
Definition Ye9h(ts cell:word 64)(pins:list(N*word 64)) (old:Yyy):heap_assertion.
Proof.
refine {|cells:=YER ts cell pins;holds:=fun m=>forall a,YER ts cell pins a ->m a=old a|}.
intros m m' Same H a P;exact(eq_trans(Same a P)(H a P)).
Defined.
Import Qasl Qb1 Qaz QY.
Open Scope N_scope.
End Qasm.

Module Qasn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT Qaw Qae Qad QQ QU Qbf QBb QsS Qfo Qam.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

Import Qxo QzF Qc5 QbL QaB Qdo QaS QaBS QaBL QIH QgM QaBQ Qoe QaG Qa6 QaP QJ Qac QaMV QaCL Q8z QgP QaH Quy Qn8 QaZ QYL QaBO QaMW Qsp Qdj QaO QjO Qej QY.
Import alignment byte.
Definition Ye9i(tab keys stride nodes leaf key:word 64)(a:word 64):Prop:=
(exists i,In i[0;8;32;40;56] /\a=(tab+n2w i)%w) \/a=YbO nodes leaf(n2w 24) \/
exists i,i<20/\(a=byte_align(YcMZ keys stride leaf+n2w i)%w \/a=byte_align(key+n2w i)%w).
Definition Ye9j {F}(s:state 64 F)tab keys stride nodes leaf key:=
Yan s tab 0(n2w 20) /\Yan s tab 8 stride/\Yan s tab 32 keys/\
Yan s tab 40 nodes/\Yan s tab 56 leaf/\YkI s nodes leaf 24(n2w 160) /\
leaf<>n2w 0/\~Y60 s(YcMZ keys stride leaf)key 20.
Lemma Ye9k {F}(s:state 64 F)tab keys stride nodes leaf key accept:
Ye9j s tab keys stride nodes leaf key ->accept nodes leaf ->YcMa s tab key accept.
Proof.
intros(Size&Stride&Keys&Ns&Root&Tag&NZ&Same)Allowed.
exists keys,stride,nodes,leaf,(fun i=>i=leaf),(fun _:word 64=>n2w 160).
split;[exact Size|split;[exact Stride|split;[exact Keys|split;[exact Ns|split;[exact Root|split]]]]].
- intros i ->;split;[exact Tag|split;[lia|contradiction]].
- split;[reflexivity|intros i ->_;auto].
Qed.
Lemma Ye9l {F}(s t:state 64 F)tab keys stride nodes leaf key:
memaddrs t=memaddrs s ->be t=be s ->
(forall a,Ye9i tab keys stride nodes leaf key a ->memory t a=memory s a) ->
Ye9j s tab keys stride nodes leaf key ->Ye9j t tab keys stride nodes leaf key.
Proof.
intros Dom Endian Keep(Size&Stride&Keys&Ns&Root& [Tag InDom] &NZ&Equal).
assert(Header:forall i v,In i[0;8;32;40;56] ->Yan s tab i v ->Yan t tab i v).
{ intros i v Listed[D W];split;[rewrite Dom;exact D|unfold Yj;rewrite Keep;[exact W|left;exists i;auto]]. }
unfold Ye9j;split;[apply Header;[cbn;tauto|exact Size]|split;[apply Header;[cbn;tauto|exact Stride]|split;[apply Header;[cbn;tauto|exact Keys]|split;[apply Header;[cbn;tauto|exact Ns]|split;[apply Header;[cbn;tauto|exact Root]|split]]]]].
- split;[unfold Yfq;rewrite Keep;[exact Tag|right;left;reflexivity]|rewrite Dom;exact InDom].
- split;[exact NZ|];intros(i&x&y&Bound&X&Y&D);apply Equal;exists i,x,y;split;[exact Bound|].
unfold Yhn,mem_load_byte in*;rewrite Dom,Endian,Keep in X by(right;right;exists i;auto).
rewrite Dom,Endian,Keep in Y by(right;right;exists i;auto);auto.
Qed.
Definition Y56(read:footprint)(old:Yyy):heap_assertion.
Proof.
refine {|cells:=read;holds:=fun m=>forall a,read a ->m a=old a|}.
intros m m' Same H a R;exact(eq_trans(Same a R)(H a R)).
Defined.
End Qasn.

Module Qaso.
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
Import QN QT QU Qc5 Qgv QZ QaK QaZ QaB Qay QaG QqY Qbc QbL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q6F QcK QfU Qa0 Q5d Qac Qoe QdY QsC Qaqg Qak QY Qll Qsx QaO Qf0 QQ Qae Qaa Qad QaG Qaw Qbf Q4i Qfd Qam QJ Qaf Qdd Q65 QaP Qdt Qbu Qacn Qaqi QNZ Qbo Qab Qaqj QeG QdT Q57.
Definition index_pre_reader f:=List.In f[strlit "htab_get";strlit "get_pre_tx_account";strlit "get_pre_tx_storage"].
Import Qars Qxb.
Theorem Ye9m {F}(storage:bool)root(start s t:state 64 F)a buf hp rv:
mapped start ->w2n buf+64<=dimword 64 ->(w2n a+8<=w2n buf \/w2n buf+64<=w2n a) ->
Yo s hp ->w2n a+8<=w2n hp ->w2n hp<=w2n Yz ->
(forall(vs:list(panSem.v 64))body ls rt en u val,
lookup_code Yi(strlit "htab_set")vs=Some(body,(ls,rt)) ->reached root start body en ->
evaluate(body,en)=(Some(panSem.Return val),u) ->memory u a=memory en a) ->
reached root start(YhF storage)s ->Ya s(strlit "kb")buf ->
evaluate(YhF storage,s)=(Some(panSem.Return rv),t) ->memory t a=memory s a.
Proof.
intros M Buffer Away H Old High Setter At K Run.
destruct(YeN _ _ _ _ _ _ _ _ _ _ At Run)as(vs&b&ls&rt&ptr&mid&last&Args&Look&Enter&Get&Post&Tail&End&_).
cbn[extra.OPT_MMAP eval]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(YP _ _(proj1 M)_ _ At),Yew in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
destruct(YdT _ mid(n2w(Ye2N storage))ptr(YP _ _(proj1 M)_ _ Enter)eq_refl Get)as(base&Ptr&Grow&Hi& -> &Mem&G).
change(Yo s base)in Ptr;unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
specialize(Grow High);assert(Fit:w2n hp+Ye2N storage<=dimword 64)by(destruct storage;cbn[Ye2N]in*;change(w2n(n2w 32:word 64))with 32 in* ||change(w2n(n2w 80:word 64))with 80 in*;pose proof(w2n_lt Yz);lia).
rewrite(f_equal(fun x=>memory x a)End:memory t a=memory last a).
transitivity(memory mid a);[|rewrite Mem;reflexivity].
refine(Ye7C storage root start a buf hp M Buffer Away Old Fit Setter _ _ rv Post _(YaS _ _ _)Tail).
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K.
Qed.
End Qaso.

Module QRp.
Import Base.
Import words.
Import lemmas.
Import Qbs QZ.
Open Scope N_scope.

Import Qar.
Definition Ye9n bs pl rows n log bo arr region tx:=
Ybq bs pl rows n log bo arr(Ypi region)(YpU region tx).
Lemma active_key_region bs pl rows n log bo arr region tx buf:
YczH region buf ->w2n buf+64<=w2n tx ->
exists b len,Ye9n bs pl rows n log bo arr region tx b len/\w2n b<=w2n buf/\w2n buf+64<=w2n b+len.
Proof.
intros Bind End;destruct(YczI region tx buf Bind End)as(L&H).
exists(Ypi region),(w2n(YpU region tx)-w2n(Ypi region));split;[|lia].
unfold Ye9n,Ybq;tauto.
Qed.
End QRp.

Module QW1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qar QAz QfZ Qas QbA Qa5 Qaq QaH Qad QZ Qcl Qbs QaW Qbb QcF Qbt QaQ Qbd Qwm Qb1 QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdv QoK QRp QUr.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import alignment.
Import QgK Qdc.
Import Parameters.
Import QarS QMJ Qas7 QdT Qasb Qasm QaO QbN Qft Qah Qdy QfQ Qao Qcv Qcq Qcs Qav QG QaM Qan QfO Qco QrW Qvp Qax Qa9 Qeq Qas0 Qasn Qag Qaso Qxb QbR QLb Qasj QUr Qyw QaI Qars Qaqi.
Local Abbreviation YgP:=(YhF false).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Definition Ye9o {F}(s:state 64 F)bs pl rows n bo arr tx log builder cell pins:=
forall hp old fresh,Yo s hp ->List.Forall2(YaR s bs)(block_rows++[YaF])old ->
List.Forall2(YaR s tx)tx_rows fresh ->YdP s hp(Ydi(Ybq bs pl rows n log bo arr builder tx)tx)(old++fresh) ->
forall en tab,reached YgP s setter en ->FLOOKUP(globals en)(Yag false)=Some(ValWord tab) ->
exists h r,Yo en h/\w2n h<=w2n Yz/\Yx r=tab/\Ybe en h r/\
forall a,(active_record_cells bs tx(old++fresh)a \/YER tx cell pins a) ->YdhR h r a.
Theorem Ye9p {F}(start s t:state 64 F)bs pl rows n bo arr tx log builder buf cell pins rv:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YgP s ->
w2n YG<=w2n cell ->w2n cell+8<=w2n bs ->w2n bs+80<=w2n buf ->YczH builder buf ->w2n buf+64<=w2n tx ->
Ya s(strlit "kb")buf ->Y1x pins ->YaZ s bs pl rows n bo arr tx log builder ->
Ywb s tx pins ->Ye9o s bs pl rows n bo arr tx log builder cell pins ->
evaluate(YgP,s)=(Some(panSem.Return rv),t) ->
YaZ t bs pl rows n bo arr tx log builder/\forall a,YER tx cell pins a ->memory t a=memory s a.
Proof.
intros M Base At Floor Prior Low Lo Hi K Off Group Pins Sites Run.
pose proof(path_mapped _ _ _ _ M At)as Ms;pose proof(proj1 Ms)as C.
pose proof Group as(hp&old&fresh&H&A&Max&BL&TL&_&_&B&T&_&Gr&_).
destruct(Yho YgP s t(w2n hp)rv C eq_refl eq_refl eq_refl
(ex_intro _ hp(conj H(conj(N.le_refl _)Max)))Run)as(stop&Ptr&Grow).
assert(Range:Ygd s).
{ exists hp;split;[exact H|unfold Ytn;change(w2n hp<=scratchStart)in Max;assert(sourceBase<=w2n YG)by(vm_compute;discriminate);split;[lia|exact(conj Max A)]]. }
destruct(Yv5 QG.entry_call start 0(proj1 M)Base(Yvo start M Base)(YgP,s)
At eq_refl _ _ Run Logic.I(N.le_0_l _)Range)as(h&P&_&_&Align).
rewrite Ptr in P;injection P as<-;destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
destruct(active_key_region bs pl rows n log bo arr builder tx buf Lo Hi)as(base0&size0&Cover&Bl&Bh).
assert(Region:Ydi(Ybq bs pl rows n log bo arr builder tx)tx base0 size0)by(left;exact Cover).
assert(Keep:forall xs ys,List.Forall2(YaR s bs)(block_rows++[YaF])xs ->
List.Forall2(YaR s tx)tx_rows ys ->YdP s hp(Ydi(Ybq bs pl rows n log bo arr builder tx)tx)(xs++ys) ->
forall a,(active_record_cells bs tx(xs++ys)a \/YER tx cell pins a) ->memory t a=memory s a).
{ intros xs ys X Y All a Owned.
assert(Geo:w2n a+8<=w2n hp/\(w2n a+8<=w2n buf \/w2n buf+64<=w2n a)).
{ destruct Owned as[[Bound|[Bound|(r&b&len&R&Seg&Cell)]]|Pin].
- unfold YB in Bound;lia.
- unfold YB in Bound;lia.
- destruct(proj1 All r R)as(Ready&Apart);pose proof(Yda s hp r b len Ready Seg)as Span.
pose proof(Apart _ _ _ _ Region Seg)as Away;unfold YU in Away;unfold YB in Cell;lia.
- refine(Ye9d s bs pl rows n bo arr tx log builder buf hp cell pins Group H _ Hi ltac:(lia)Off
(fun off tab I=>proj2(proj1(Pins off tab I)))a Pin).
exists base0,size0;split;[exact Region|lia]. }
refine(Ye9m false YgP s s t a buf hp rv Ms ltac:(pose proof(w2n_lt tx);lia) (proj2 Geo)H(proj1 Geo)Max _(reached_root _ _)K Run).
intros vs cmd ls rt en fin val Look Site Do;lookup_merge_table_body Look(Yh guestFn_htab_set).
destruct(Ye2S false s en C Site)as(tab&key&value&Name&Tab&Key&Val).
destruct(Sites hp xs ys H X Y All en tab Site Name)as(top&r&Hp&Lim& <- &Ready&Sep).
exact(YGT en fin top r key value val a Ready Hp Lim(path_mapped _ _ _ _ Ms Site)Tab Key Val Do(Sep a Owned)). }
split.
- refine(Ye6E s t bs pl rows n bo arr tx log builder hp stop Group H Ptr Align Grow _ _ Dom Byte _).
+exact(Yap _ _(proj1 block_pointer_after_init)(YgP,s)C eq_refl _ _ Run).
+exact(Yap _ _(proj1 message_transaction_pointer)(YgP,s)C eq_refl _ _ Run).
+intros xs ys X Y All a Owned;exact(Keep xs ys X Y All a(or_introl Owned)).
- intros a Owned;exact(Keep old fresh B T Gr a(or_intror Owned)).
Qed.
End QW1.

Module Qasp.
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
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import alignment.
Import QgK Qdc.
Import Parameters.
Import QarS QMJ Qas7 QdT Qasb Qasm QaO QbN Qft Qah Qdy QfQ Qao Qcv Qcq Qcs Qav QG QaM Qan QfO Qco QrW Qvp Qax Qa9 Qeq Qas0 Qasn Qag Qaso Qxb QbR QLb Qasj QUr Qyw QaI Qars Qaqi.
Local Abbreviation YgP:=(YhF false).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QkX QW1 QlC QcU.
Definition Ye9q {F}(s:state 64 F)bs pl rows n bo arr tx log builder:=
forall hp old fresh,Yo s hp ->List.Forall2(YaR s bs)(block_rows++[YaF])old ->
List.Forall2(YaR s tx)tx_rows fresh ->YdP s hp(Ydi(Ybq bs pl rows n log bo arr builder tx)tx)(old++fresh) ->
forall en tab h,reached YgP s setter en ->FLOOKUP(globals en)(Yag false)=Some(ValWord tab) ->
Yo en h ->exists r,Yx r=tab/\Ybe en h r/\Yav(YL8 bs tx(old++fresh))r.
Theorem Ye9r {F}(s:state 64 F)bs pl rows n bo arr tx log builder cell pins:
code s=Yi ->88<=w2n cell ->w2n cell+8<=w2n bs ->Y1x pins ->
YaZ s bs pl rows n bo arr tx log builder ->Ywb s tx pins ->
Ye9q s bs pl rows n bo arr tx log builder ->Ye9o s bs pl rows n bo arr tx log builder cell pins.
Proof.
intros C Low Before Off G Pin Dest hp old fresh H Bl Tx Gr en tab At Name.
destruct G as(h&xs&ys&P&Al&Max&BFit&TFit&_).
unfold Yo in P;rewrite H in P;injection P as<-.
destruct(Yo9 YbjI YgP s en setter(w2n hp)
setter_floor_checked C ltac:(vm_compute;reflexivity) (ex_intro _ hp(conj H(conj(N.le_refl _)Max)))At eq_refl)as(next&Heap&Grow&Limit).
destruct(Dest hp old fresh H Bl Tx Gr en tab next At Name Heap)as(r&Key&Ready&Apart).
exists next,r;split;[exact Heap|split;[exact Limit|split;[exact Key|split;[exact Ready|]]]].
exact(Ye6a s bs tx cell pins old fresh hp _ next r Low Before BFit TFit Off Pin Tx Gr Grow Apart).
Qed.
End Qasp.

Module Qasq.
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
Import QN QT QU Qc5 Qgv QZ QaK QaZ QaB Qay QaG QqY Qbc QbL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q6F QcK QfU Qa0 Q5d Qac Qoe QdY QsC Qaqg Qak QY Qll Qsx QaO Qf0 QQ Qae Qaa Qad QaG Qaw Qbf Q4i Qfd Qam QJ Qaf Qdd Q65 QaP Qdt Qbu Qacn Qaqi QNZ Qbo Qab Qaqj QeG QdT Q57.
Definition index_pre_reader f:=List.In f[strlit "htab_get";strlit "get_pre_tx_account";strlit "get_pre_tx_storage"].
Import Qars Qxb QbR Qih Qax Qbl Qaf.
Definition Ye9s(p:prog 64):=match p with
|Call _ f _|DecCall _ _ f _ _=>YIz f|_=>false end.
Example fill_routines_no_setter:
forallb(YaG Ye9s YNa)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Section BeforeSet.
Context {F:Type}(root:prog 64)(start:state 64 F)(a buf rec:word 64).
Hypothesis M:mapped start.
Definition Ye9t p:=forall(s en:state 64 F)site,reached root start p s ->
Ya s(strlit "kb")buf ->Ya s(strlit "rec")rec ->
reached p s site en ->Ye9s site=true ->memory en a=memory s a.
Lemma Ye9u p q:
excludes_site Ye9s YNa p=true ->
framed(strlit "kb")p=true ->framed(strlit "rec")p=true ->
Ye2B root start a buf rec p ->Ye9t q ->Ye9t(Seq p q).
Proof.
intros No K R P Q s en site Visit KB Rec At Mark.
destruct(Ya2 _ _ _ _ At)as[(<- &_)|(sub&mid&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst.
- pose proof(YaT _ _ fill_routines_no_setter _ _ _ _(YP _ _(proj1 M)_ _ Visit)No Tail)as Bad;congruence.
- lazymatch goal with Run:evaluate(p,s)=(None,_)|-_=>
rewrite<- (P _ _(reached_child _ _ _ _ _ _ Visit(seq_left_run _ _ _))KB Rec Run);
apply(Q mid en site(reached_child _ _ _ _ _ _ Visit Edge));[unfold Ya;rewrite(Ybk _ _ K _ _ _ Run Logic.I);exact KB|
unfold Ya;rewrite(Ybk _ _ R _ _ _ Run Logic.I);exact Rec|exact Tail|exact Mark]end.
Qed.
Lemma Ye9v args e:Ye9t(Seq(Call(Some(None,None))(strlit "htab_set")args)(panLang.Return e)).
Proof.
intros s en site Visit KB Rec At Mark;pose proof(YP _ _(proj1 M)_ _ Visit)as C.
destruct(Ya2 _ _ _ _ At)as[(<- &_)|(sub&mid&Edge&Tail)];[discriminate Mark|];inversion Edge;subst.
- destruct(Ya2 _ _ _ _ Tail)as[(_& <-)|(body&u&E&Next)];[reflexivity|];inversion E;subst.
lazymatch goal with H:QJ.entry_call _ _ _ _ _ _|-_=>
pose proof(Yeq _ _ fill_routines_no_setter _ _ _ _ _ _ C H eq_refl)as No end.
pose proof(YaT _ _ fill_routines_no_setter _ _ _ _(YP _ _ C _ _(reached_child _ _ _ _ _ _(reached_root _ _)E))No Next)as Bad;congruence.
- destruct(Ya2 _ _ _ _ Tail)as[(<- &_)|(p&u&E&_)];[discriminate Mark|inversion E].
Qed.
End BeforeSet.
Theorem Ye9w {F} storage root(start:state 64 F)a buf rec:
mapped start ->w2n buf+64<=dimword 64 ->(w2n a+8<=w2n buf \/w2n buf+64<=w2n a) ->
w2n a+8<=w2n rec ->w2n rec+Ye2N storage<=dimword 64 ->Ye9t root start a buf rec(Ye2M storage).
Proof.
intros M Fit Away Old Room;destruct storage;cbn[Ye2N]in Room;
cbn[Ye2M Ye2L Yh guestFn_idx_start_account guestFn_idx_start_storage body].
all:repeat first[apply Ye9v;exact M|apply Ye9u;[exact M|reflexivity|reflexivity|reflexivity| |]|
apply Ye2G;[reflexivity|reflexivity| |]|apply Ye2H|
solve[apply(Ye7B root start a buf rec _ M Fit Away);unfold YBB;auto 6]|
solve[eapply(Ye2C root start a buf rec _ M Old Room 0);lia]|
solve[eapply(Ye2C root start a buf rec _ M Old Room 8);lia]|
solve[eapply(Ye2C root start a buf rec _ M Old Room 16);lia]].
all:intros st t At K R Run.
all:first[exact(Ye2A st t rec a(YP _ _(proj1 M)_ _ At)R Room Old Run)|
eapply(Ye28 st t rec _ a(YP _ _(proj1 M)_ _ At)R Room Old);exact Run].
Qed.
End Qasq.

Module Qasr.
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
Import QN QT QU Qc5 Qgv QZ QaK QaZ QaB Qay QaG QqY Qbc QbL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q6F QcK QfU Qa0 Q5d Qac Qoe QdY QsC Qaqg Qak QY Qll Qsx QaO Qf0 QQ Qae Qaa Qad QaG Qaw Qbf Q4i Qfd Qam QJ Qaf Qdd Q65 QaP Qdt Qbu Qacn Qaqi QNZ Qbo Qab Qaqj QeG QdT Q57.
Definition index_pre_reader f:=List.In f[strlit "htab_get";strlit "get_pre_tx_account";strlit "get_pre_tx_storage"].
Import Qars Qxb QbR Qih Qax Qbl Qasq Qao Qck Qaf.
Local Abbreviation YgP:=(YhF false).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Theorem Ye9x {F}storage(s en:state 64 F)hp buf:
let allocation:=YhF storage in
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->Ya s(strlit "kb")buf ->
w2n buf+64<=dimword 64 ->reached allocation s setter en ->
forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n buf \/w2n buf+64<=w2n a) ->memory en a=memory s a.
Proof.
intros allocation M Hp Max KB Fit At a Old Away;pose proof(proj1 M)as C.
destruct setter_incoming_checked as(Decl&Parents).
destruct(Yf8 YFF(fun _=>false)YIz Decl Parents allocation s en setter C ltac:(destruct storage;reflexivity)ltac:(destruct storage;reflexivity)At eq_refl)
as(site&caller&Site&_& [Bad|(fn&args&ls&rt&Name&Here&Enter& ->)]);[discriminate|].
assert(Mark:Ye9s site=true)by(destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];exact Name).
change(memory caller a=memory s a).
destruct(Ya2 _ _ _ _ Site)as[(<- & <-)|(sub&y&E&Next)];[discriminate Mark|].
pose proof(reached_child _ _ _ _ _ _(reached_root _ _)E)as Visit.
change(child_run(DecCall(strlit "rec")One(strlit "alloc")[Const(n2w(Ye2N storage))](Ye2M storage))s sub y)in E;inversion E;subst.
- lazymatch goal with H:QJ.entry_call _ _ _ _ _ _|-_=>
pose proof(Yeq _ _ fill_routines_no_setter _ _ _ _ _ _ C H eq_refl)as No end.
pose proof(YaT _ _ fill_routines_no_setter _ _ _ _(YP _ _ C _ _ Visit)No Next)as Bad;congruence.
- lazymatch goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&Args&Look&Tick)end.
cbn[extra.OPT_MMAP eval]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite C,Yew in Look;destruct(_&&_)%bool in Look;[injection Look as Ebody Els Eshape;rewrite<-Ebody,<-Els in*|discriminate Look].
lazymatch goal with Run:evaluate(?p,?st)=(Some(panSem.Return ?v),?mid)|-_=>
destruct(YdT st mid(n2w(Ye2N storage))v(eq_trans eq_refl C)eq_refl Run)as(base&Ptr&Grow&Hi& -> &Mem&G)end.
change(Yo s base)in Ptr;unfold Yo in Ptr;rewrite Hp in Ptr;injection Ptr as<-.
specialize(Grow Max).
assert(Width:w2n(n2w(Ye2N storage):word 64)=Ye2N storage)by(destruct storage;reflexivity).
rewrite Width in Grow.
lazymatch type of Next with reached _ ?st _ _=>
transitivity(memory st a);[refine(Ye9w storage allocation s a buf hp M Fit Away Old ltac:(pose proof(w2n_lt Yz);lia)
st caller site Visit _(YaS _ _ _)Next Mark);unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact KB|
change(memory u a=memory s a);rewrite Mem;reflexivity]end.
Qed.


Theorem Ye9y {F}(s en:state 64 F)hp buf:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->Ya s(strlit "kb")buf ->
w2n buf+64<=dimword 64 ->reached YgP s setter en ->
forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n buf \/w2n buf+64<=w2n a) ->memory en a=memory s a.
Proof. exact(Ye9x false s en hp buf). Qed.
End Qasr.

Module Qass.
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
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import alignment.
Import QgK Qdc.
Import Parameters.
Import QarS QMJ Qas7 QdT Qasb Qasm QaO QbN Qft Qah Qdy QfQ Qao Qcv Qcq Qcs Qav QG QaM Qan QfO Qco QrW Qvp Qax Qa9 Qeq Qas0 Qasn Qag Qaso Qxb QbR QLb Qasj QUr Qyw QaI Qars Qaqi.
Local Abbreviation YgP:=(YhF false).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QkX QW1 QlC QcU Qasp Qasr Qbj QlS Qbh Qbi Qaq Qah.
Definition Ye9z {F}(s:state 64 F)bs pl rows n bo arr tx log builder buf:=
forall hp old fresh,Yo s hp ->List.Forall2(YaR s bs)(block_rows++[YaF])old ->
List.Forall2(YaR s tx)tx_rows fresh ->YdP s hp(Ydi(Ybq bs pl rows n log bo arr builder tx)tx)(old++fresh) ->
exists r,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx r)) /\Ybe s hp r/\
Yav(YL8 bs tx(old++fresh))r/\
Yav(fun b len=>b=buf/\len=64)r.
Example fill_preserves_builder_index:
forallb(Qah.entry_ok(Yag false)YNa)(functions guestAst)=true/\
keeps_key(Yag false)YNa YgP=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YeA0 {F}(s:state 64 F)bs pl rows n bo arr tx log builder buf:
mapped s ->Ya s(strlit "kb")buf ->w2n buf+64<=dimword 64 ->
YaZ s bs pl rows n bo arr tx log builder ->
Ye9z s bs pl rows n bo arr tx log builder buf ->
Ye9q s bs pl rows n bo arr tx log builder.
Proof.
intros M KB Fit G Layout hp old fresh H Bl Tx Gr en tab h At Name Heap.
destruct G as(h0&xs&ys&P&Al&Max&_);unfold Yo in P;rewrite H in P;injection P as<-.
destruct(Layout hp old fresh H Bl Tx Gr)as(r&Global&Ready&Apart&Scratch).
rewrite(proj2(Yak _ _(proj1 fill_preserves_builder_index)_ _ _ _(proj1 M)(proj2 fill_preserves_builder_index)At)),Global in Name;injection Name as<-.
exists r;split;[reflexivity|split;[|exact Apart]].
destruct(Yo9 YbjI YgP s en setter(w2n hp)
setter_floor_checked(proj1 M)ltac:(vm_compute;reflexivity) (ex_intro _ hp(conj H(conj(N.le_refl _)Max)))At eq_refl)as(next&P&Grow&Limit).
unfold Yo in P;rewrite Heap in P;injection P as<-.
destruct Ready as(Base&Width&Wide&Content);split;[exact Base|split;[exact Width|split;[exact Wide|]]].
refine(Yly s en hp h _ _ _(table_lanes r)_ Content Grow Width eq_refl
(YbD _ _ _ _ At)(reached_byte_order _ _ _ _ At)_).
intros b len a Seg Cell;destruct(YcA s hp _ _ _ _ Content Base Wide b len Seg)as(L&Size&End).
pose proof(Scratch buf 64 b len(conj eq_refl eq_refl)Seg)as Away.
apply(Ye9y s en hp buf M H Max KB Fit At a);unfold YB in Cell;unfold YU in Away;lia.
Qed.
End Qass.

Module QGN.
Import QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qar Qbs Qcl QjY QdS Qa5 QcF.
Import alignment.
Import QFL QIk Qb1 Qes QeR Qaq Qdv Qic Qcj Qass QkX Qnl Qbh QbR.
Definition YDX {F}(s:state 64 F)bs pl rows n bo arr tx log region buf:=
forall hp old fresh,Yo s hp ->List.Forall2(YaR s bs)(block_rows++[YaF])old ->
List.Forall2(YaR s tx)tx_rows fresh ->YdP s hp(Ydi(Ybq bs pl rows n log bo arr region tx)tx)(old++fresh) ->
exists r,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx r)) /\Yau r=28/\w2n arr+128<=w2n(Yx r) /\
YaB s hp r/\Yav(YL8 bs tx(old++fresh))r/\Yav(fun b len=>b=buf/\len=64)r.
Lemma YeA1 {F}(s:state 64 F)bs pl rows n bo arr tx log region buf:
YDX s bs pl rows n bo arr tx log region buf ->Ye9z s bs pl rows n bo arr tx log region buf.
Proof.
intros Active hp old fresh H Bl Tx Gr;destruct(Active hp old fresh H Bl Tx Gr)as(r&Name&Width&Order&Ready&Apart&Scratch).
exists r;exact(conj Name(conj(YaQ s hp r Ready)(conj Apart Scratch))).
Qed.
Definition YeA2:=Eval vm_compute in call_closure 5000[] [strlit "state_fresh_tx"].
Definition YeA3 f:=existsb(fun k=>bool_decide(k=f))YeA2.
Example fresh_keeps_index_global:
forallb(Qah.entry_ok(Yag false)YeA3)(functions guestAst)=true/\
keeps_key(Yag false)YeA3 Qc1.fresh_tx_call=true.
Proof. vm_compute;split;reflexivity. Qed.
End QGN.

Module Qast.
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
Import QN QT QU Qak QY QaZ QaG QaK Qll Qa6 QjK.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qsx QLF Qaw QQ Qad Qae Qgv Qbc Qo0 QZ Qay QaD QPL QaB QUK QU1 QaO Qf0 QsC QyP QSQ Qtv QgV QFT QaG Qak QY QvF QRL QJ Qbo Qac.
Import alignment.
Import Parameters.
Import QgS QaQ QbQ QaH Qgv QZ QUq Qdu QT2 QR6 QVq.

Import QarK Quz Qaq Qzz Qb2 Ql2 QcC Qfj.
Theorem YeA4 {F}(s t:state 64 F)ad heap tab key ret(owns:state 64 F->word 64->Prop)segments:
mapped s ->Yo s heap ->aligned 3 heap ->w2n heap<=w2n Yz ->sourceBase<=w2n tab ->
Ya s(strlit "ad")ad ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord tab) ->Ya s(strlit "addr")key ->
Yno s heap tab 20 24 segments(fun u=>owns(Yl u)) ->
Ye5N s segments(fun u=>owns(Yl u))ad ->
(forall b len,segments b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n heap) ->
(forall a,Ycy key 20 a ->exists b len,segments b len/\YB b len a) ->w2n key+20<=dimword 64 ->
evaluate(YXg,s)=(Some(panSem.Return ret),t) ->
ret=ValWord ad/\exists stop,Yo t stop/\aligned 3 stop/\w2n heap<=w2n stop<=w2n Yz/\
Yno t stop tab 20 24 segments(fun u=>owns(Yl u)) /\Ysv t tab(owns(Yl t)) /\owns(Yl t)ad/\Y6I s t segments.
Proof.
intros M H Al High Base Ad Tab Key Table New Bounds Query Fit Run.
destruct(YaD(Call(Some(None,None))_ _)_ _ _ _ eq_refl Run)as(mid&Call&Back).
destruct(Yc1 s mid None _ _ Call)as(b&ls&sh&v&z&Entry&E&Frame&Loc).
destruct Entry as(vs&Args&Look&Tick).
change(extra.OPT_MMAP(eval s)[Var Global(strlit "bal_accounts");Var Local(strlit "addr");Var Local(strlit "ad")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Tab,Key,Ad in Args;injection Args as<-.
assert(Decl:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of E with evaluate(_,?en)=_=>set(entry:=en)in*end.
rewrite evaluate_eqn in Back;cbn[evaluate_body eval]in Back;rewrite Loc in Back;change(FLOOKUP(YDN s None(v)) (strlit "ad"))with(FLOOKUP(locals s)(strlit "ad"))in Back;rewrite Ad in Back;injection Back as<- <-.
destruct(Ye5O entry z tab heap key ad v 20 24 3 segments(fun u=>owns(Yl u))Table New Bounds Query Fit H Al High Base(or_introl(or_introl eq_refl))eq_refl M eq_refl eq_refl eq_refl E)
as(stop&Ptr&Align&Space&Index&Rows).
assert(Kept:Y6I entry z segments).
{ destruct Table as[Empty|(Live&_)].
- exact(proj2(proj2(Ybln entry z tab heap 20 24 segments key ad v Empty Bounds H High M eq_refl eq_refl eq_refl E))).
- exact(proj2(Ybli entry z tab heap key ad v 20 24 3 segments Live Bounds Query Fit H Al High Base(or_introl(or_introl eq_refl))eq_refl M eq_refl eq_refl eq_refl E)). }
split;[reflexivity|exists stop;split;[change(Yo(Yl mid)stop);rewrite Frame;exact Ptr|split;[exact Align|split;[exact Space|]]]].
change(Yno(Yl mid)stop tab 20 24 segments(fun u=>owns(Yl u)) /\Ysv(Yl mid)tab(owns(Yl mid)) /\owns(Yl mid)ad/\Y6I s(Yl mid)segments);rewrite Frame;exact(conj Index(conj Rows(conj(New z Kept)Kept))).
Qed.
End Qast.

Module Qasu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qaw QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QnF QaZ Qim QbJ Qdo QbK QQ QT Qgh QaD QlM Qh6 Qj9 Qna QiQ QJ Qnj Qh1 QnC QlY Qk9 Qli Qei Qat QbW.
Local Opaque evaluate.
Import Qip Qay QeJ.
Import Ast.
Import QdU Qhu Qm3.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbL Qk7 QoE Qnb QaK QfR Qdl.
Import asm.
Import QnD Qak QaG Qap Qbc QpE Qp9 QfI Qa0 Qa1 Qj9 QdY QcX Ql8 Qag Qjm Qa6 QZ Qfu Qo5 QoZ Qn3.
Import Parameters.
Import Qoj QpY QpX QqI Qp0 Qp6.
Local Opaque Yi.
Import Qpr Qp2 QjG Qqq.
Local Opaque Yi.
Import Qpg QmB Qfw Qa3 Qp5 Qpi Qjr QnG Qot QpZ Qo1 QaN QlX QoD Qav Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qax Qbl Qan Qj2 Qcb QjX QmN QG QcT Qaj Qau QbN Qla Qlm QiY Qao QaM Qcv Qcs QfQ QfM Qsh Qbv.
Import QN QJ QbX Qaf Qbu ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah Qcv.
Import Parameters.
Import Qcs Qqh QaM Qor QqD Qao QbN Qla Qlm Qax Qaa Qad Qae QvE QMm QiO Qft QyH QqZ.
Import alignment.
Import Qql Qan Qj2 QcT Qcb QuX Qf8 Qwz QbE QaT Qaw.
Import panLang.
Import QR6.
Definition YeA5(p:prog 64):=match p with
|Seq(Call _ f[Var Global tab;Var Local addr;Var Local ad])(panLang.Return(Var Local x))=>
bool_decide(f=strlit "htab_set" /\tab=strlit "bal_accounts" /\addr=strlit "addr" /\ad=strlit "ad" /\x=strlit "ad")
|_=>false end.
Example account_publish_observer:forallb(YaG YeA5 writer_family)(functions guestAst)=true/\
forallb(YaG YeA5 Yje)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YeA6 {F}(start s:state 64 F)hp:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YXg s ->
Yo s hp ->aligned 3 hp.
Proof.
intros M Base At H;destruct(YBN YeA5(proj1 account_publish_observer)(proj2 account_publish_observer)
eq_refl eq_refl eq_refl start s YXg M Base eq_refl At)as(p&Ptr&_&_&Al).
unfold Yo in H;rewrite H in Ptr;injection Ptr as<-;exact Al.
Qed.
End Qasu.

Module Qasv.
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
Import QN QT QU Qak QY QaZ QaG QaK Qll Qa6 QjK.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qsx QLF Qaw QQ Qad Qae Qgv Qbc Qo0 QZ Qay QaD QPL QaB QUK QU1 QaO Qf0 QsC QyP QSQ Qtv QgV QFT QaG Qak QY QvF QRL QJ Qbo Qac.
Import alignment.
Import Parameters.
Import QgS QaQ QbQ QaH Qgv QZ QUq Qdu QT2.

Import Qdz QcC Qgb Qlb Qio Qaq QfK QQ Qab Qaa Qaf QXo QR6 Qsk Q1d QVq QeG Qah.
Import list.
Import QAy Qbf.
Local Opaque guestAst.
Import Qfd Qc5.
Theorem YeA7 {F}(s t:state 64 F)ad accounts key rv:
mapped s ->Yo s ad ->sourceBase<=w2n ad ->w2n ad<=w2n Yz ->
FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord accounts) ->Ya s(strlit "addr")key ->
evaluate(YOf,s)=(Some(panSem.Return rv),t) ->
exists entry fin tab1,reached YOf s Y43 entry/\evaluate(Y43,entry)=(Some(panSem.Return rv),fin) /\
Yl t=Yl fin/\mapped entry/\Yo entry tab1/\sourceBase<=w2n tab1<=w2n Yz/\aligned 3 tab1/\
Ya entry(strlit "ad")ad/\w2n ad+40<=w2n tab1/\FLOOKUP(globals entry)(strlit "bal_accounts")=Some(ValWord accounts) /\
Ya entry(strlit "addr")key/\memory entry=memory s/\memaddrs entry=memaddrs s/\be entry=be s.
Proof.
intros M H Low High Table Key Run.
destruct(YeN _ _ _ _ _ _ _ _ _ _(reached_root YOf s)Run)as(vs&b&ls&rt&val&z&u&Args&Look&GetAt&Call&At&Tail&Exit&Tick).
cbn[extra.OPT_MMAP eval]in Args;injection Args as<-.
assert(Decl:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(YdT en z(n2w 40)val(proj1 M)eq_refl Call)as(p&Ptr&Grow&Limit& -> &Mem&G)end.
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord p))in Ptr;unfold Yo in H;rewrite H in Ptr;injection Ptr as<-.
set(tab1:=Yab ad(n2w 40)).
specialize(Grow High);change(w2n ad+40<=w2n tab1)in Grow.
lazymatch type of Tail with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(Me:mapped entry)by exact(YQ _ _ _ _ Call M).
assert(He:Yo entry tab1)by(change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord tab1));rewrite G,FLOOKUP_UPDATE;reflexivity).
assert(Te:FLOOKUP(globals entry)(strlit "bal_accounts")=Some(ValWord accounts))by(change(FLOOKUP(globals z)(strlit "bal_accounts")=Some(ValWord accounts));rewrite G,FLOOKUP_UPDATE;exact Table).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Endian&_).
exists entry,u,tab1;split;[exact At|split;[exact Tail|split;[exact Exit|split;[exact Me|split;[exact He|]]]]].
split;[split;[lia|exact Limit]|split;[apply aligned_align|split;[exact(YaS _ _ _)|split;[exact Grow|split;[exact Te|]]]]].
split;[unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Key|exact(conj Mem(conj Dom Endian))].
Qed.
End Qasv.

Module Qasw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qaw QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QnF QaZ Qim QbJ Qdo QbK QQ QT Qgh QaD QlM Qh6 Qj9 Qna QiQ QJ Qnj Qh1 QnC QlY Qk9 Qli Qei Qat QbW.
Local Opaque evaluate.
Import Qip Qay QeJ.
Import Ast.
Import QdU Qhu Qm3.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbL Qk7 QoE Qnb QaK QfR Qdl.
Import asm.
Import QnD Qak QaG Qap Qbc QpE Qp9 QfI Qa0 Qa1 Qj9 QdY QcX Ql8 Qag Qjm Qa6 QZ Qfu Qo5 QoZ Qn3.
Import Parameters.
Import Qoj QpY QpX QqI Qp0 Qp6.
Local Opaque Yi.
Import Qpr Qp2 QjG Qqq.
Local Opaque Yi.
Import Qpg QmB Qfw Qa3 Qp5 Qpi Qjr QnG Qot QpZ Qo1 QaN QlX QoD Qav Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qax Qbl Qan Qj2 Qcb QjX QmN QG QcT Qaj Qau QbN Qla Qlm QiY Qao QaM Qcv Qcs QfQ QfM Qsh Qbv.
Import QN QJ QbX Qaf Qbu ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah Qcv.
Import Parameters.
Import Qcs Qqh QaM Qor QqD Qao QbN Qla Qlm Qax Qaa Qad Qae QvE QMm QiO Qft QyH QqZ.
Import alignment.
Import Qql Qan Qj2 QcT Qcb QuX Qf8 Qwz QbE QaT Qaw.
Import panLang.
Import QR6 Qasu Qbl QaP QVq QjD.
Definition YeA8:=Eval vm_compute in grow_preparation 12[strlit "htab_new";strlit "lst_new";strlit "htab_set"].
Definition YeA9 f:=existsb(fun k=>bool_decide(f=k))YeA8.
Example no_nested_account_publish:forallb(YaG YeA5 YeA9)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition YeAA(p:prog 64):=forall F(s t:state 64 F),code s=Yi ->reached p s YXg t ->
FLOOKUP(locals t)(strlit "addr")=FLOOKUP(locals s)(strlit "addr").
Lemma YeAB p:excludes_site YeA5 YeA9 p=true ->YeAA p.
Proof.
intros Ex F s t C At;discriminate(YaT YeA5 YeA9 no_nested_account_publish _ _ _ _ C Ex At).
Qed.
Lemma YeAC a p:excludes_site YeA5 YeA9 a=true ->
framed(strlit "addr")a=true ->YeAA p ->YeAA(Seq a p).
Proof.
intros Ex Frame Tail F s t C At;destruct(Ya2 _ _ _ _ At)as[(_& ->)|(b&u&Edge&More)];[reflexivity|].
inversion Edge;subst.
- exact(YeAB _ Ex F _ _ C More).
- match goal with Run:evaluate(_,_)=_|- _=>rewrite(Tail F _ _(eq_trans(evaluate_code_invariant _ _ _ _ Run)C)More);exact(Ybk _ _ Frame _ _ _ Run Logic.I)end.
Qed.
Lemma YeAD k sh f args p:YeA9 f=true ->k<>strlit "addr" ->
YeAA p ->YeAA(DecCall k sh f args p).
Proof.
intros Allowed Other Tail F s t C At;destruct(Ya2 _ _ _ _ At)as[(_& ->)|(b&u&Edge&More)];[reflexivity|].
inversion Edge;subst.
- match goal with Enter:QJ.entry_call _ _ _ _ _ _|-_=>
pose proof(Yeq YeA5 YeA9 no_nested_account_publish _ _ _ _ _ _ C Enter Allowed)as Ex;
pose proof(YaT YeA5 YeA9 no_nested_account_publish _(set_locals ls(dec_clock s))_ _ C Ex More)as Bad;discriminate Bad end.
- lazymatch type of More with reached _ ?u _ _=>assert(Cu:code u=Yi)by(match goal with Run:evaluate(_,_)=_|- _=>exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)C)end);rewrite(Tail F u t Cu More)end.
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Theorem YeAE:YeAA Y43.
Proof.
unfold Y43,YOf,Ye5F;cbn[Yh guestFn_bal_ensure_account body].
repeat first[apply YeAC;[vm_compute;reflexivity|reflexivity|]|
apply YeAD;[vm_compute;reflexivity|discriminate|]|apply YeAB;vm_compute;reflexivity].
Qed.
End Qasw.

Module Q4z.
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
Import QN QT QU Qak QY QaZ QaG QaK Qll Qa6 QjK.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qsx QLF Qaw QQ Qad Qae Qgv Qbc Qo0 QZ Qay QaD QPL QaB QUK QU1 QaO Qf0 QsC QyP QSQ Qtv QgV QFT QaG Qak QY QvF QRL QJ Qbo Qac.
Import alignment.
Import Parameters.
Import QgS QaQ QbQ QcC QaH Qgv QZ QUq Qdu QT2 QR6 QVq.

Import QarK Quz Qlb QAy QXo Qaa Qsk QeG Qah.
Local Opaque guestAst.
Import QA2 Qast Qzz Qasu QG Qb2 Qaq Qab Qasv Qasw QeR QnQ QaY1 Qbs.
Definition Y41(tab last hp base:word 64)len:=
88<=w2n base/\24<=len/\w2n base+len<=w2n hp/\
(w2n base+len<=w2n tab \/w2n last<=w2n base).
Theorem YeAF {F}(s:state 64 F)tab buf hp:
initialized_builder_tables s tab buf YvL ->w2n buf<=w2n hp ->
exists last,FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord tab) /\FLOOKUP(globals s)(strlit "bal_idx_accts")=Some(ValWord last) /\w2n tab+88<=w2n last/\w2n last<=w2n buf/\
Yzt s hp tab 20 24(Y41 tab last hp).
Proof.
intros(last&Name&Size&Empty&Rest)Fit.
assert(Index:FLOOKUP(globals s)(strlit "bal_idx_accts")=Some(ValWord last))by(destruct Rest as(b&Index&_);exact Index).
assert(Low:w2n last<=w2n buf)by(destruct Rest as(b&_&S&_&c&_&T&_&U);cbn in U;lia).
exists last;split;[exact Name|split;[exact Index|split;[exact Size|split;[exact Low|]]]].
destruct Empty as(ks&ns&ord&half&Layout&Header&Root&Min&Ak&An&Ao&End&_).
exists ks,ns,ord,half;split;[exact Layout|split;[exact Header|split;[exact Root|split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[lia|]]]]]]]].
intros base len(_&_&_&Away);destruct Layout as((TN&NO&_) &TK&KN&_).
unfold YnB,YU;destruct Away;[repeat split;left;lia|repeat split;right;lia].
Qed.
End Q4z.

Module Qasx.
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
Import QN QT QU Qak QY QaZ QaG QaK Qll Qa6 QjK.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qsx QLF Qaw QQ Qad Qae Qgv Qbc Qo0 QZ Qay QaD QPL QaB QUK QU1 QaO Qf0 QsC QyP.
Theorem YeAG {F}(s t:state 64 F)l data hp count cap width frame rv:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->Ya s(strlit "l")l ->Ya s(strlit "esz")(n2w width) ->
YBv s l data hp count cap width frame ->
evaluate(Yh guestFn_lst_push,s)=(Some(panSem.Return rv),t) ->
let spare:=count<?cap in let base:=if spare then data else hp in let slots:=if spare then cap else cap*2 in
rv=ValWord(base+n2w count*n2w width)%w/\forall later:word 64,w2n hp<=w2n later ->
YBv t l base later(count+1)slots width frame.
Proof.
intros M H Limit L W((D&Nn&K) &Size&Cap&Width&Span&Apart)Run;cbn zeta.
assert(Fit:cap<dimword 64/\width*cap*2<dimword 64).
{ change(w2n Yz)with 2952790016 in Span;change(dimword 64)with 18446744073709551616;nia. }
destruct(count<?cap)eqn:Room.
- apply N.ltb_lt in Room.
assert(Lt:w2n(n2w count:word 64)<w2n(n2w cap:word 64))by(rewrite !w2n_n2w,!N.mod_small by lia;exact Room).
destruct(YcMk s t l data(n2w count)(n2w cap)(n2w width)rv L W D Nn K Lt Run)as(-> &Count&Keep).
split;[reflexivity|intros later High;split].
+unfold Yfa;rewrite<-word_add_n2w;split;[|split;[exact Count|]];
unfold Yj;rewrite Keep;[exact D|intro E;apply WORD_EQ_ADD_LCANCEL in E;discriminate|exact K|intro E;apply WORD_EQ_ADD_LCANCEL in E;discriminate].
+split;[lia|split;[exact Cap|split;[exact Width|split;[exact Span|]]]].
intros a Own;destruct(Apart a Own)as(Old&Range&Header);split;[lia|exact(conj Range Header)].
- apply N.ltb_ge in Room;assert(Eq:count=cap)by lia;subst count.
destruct(Ye1u s t l hp cap width rv M H Limit(proj2 Fit)L W Nn K Run)as(-> &Base&Number&Capacity&End&Keep).
split;[reflexivity|intros later High;split;[exact(conj Base(conj Number Capacity))|]].
split;[lia|split;[lia|split;[exact Width|split;[nia|]]]].
intros a Own;destruct(Apart a Own)as(Old&Range&Header);split;[lia|split;[left;exact Old|exact Header]].
Qed.
End Qasx.

Module Qasy.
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
Import QN QT QU Qc5 Qgv QZ QaK QaZ QaB Qay QaG QqY Qbc QbL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q6F QcK QfU Qa0 Q5d QaP Qac Qoe QdY QsC Qaqg Qak QY Qll Qsx QaO Qf0 QQ Qae Qbo Qaa Qad QaG Qaw Qasx Qaqh.
Theorem YeAH {F}(s t:state 64 F)l data hp count cap width frame idx rv:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->Ya s(strlit "l")l ->Ya s(strlit "esz")(n2w width) ->Ya s(strlit "idx")idx ->
w2n l+24<=w2n data ->w2n l+24<=w2n hp ->YBv s l data hp count cap width frame ->
evaluate(Ye20,s)=(Some(panSem.Return rv),t) ->
let base:=if count<?cap then data else hp in let slots:=if count<?cap then cap else cap*2 in
rv=ValWord(base+n2w count*n2w width)%w/\ w2n l+24<=w2n base/\
forall later:word 64,w2n hp<=w2n later ->YBv t l base later(count+1)slots width frame.
Proof.
intros M H High L W Id BeforeData BeforeHeap Layout E;cbn zeta.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs&body&ls&rt&slot&z&last&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP loc eval]in Args;rewrite L,W in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "lst_push")=Some([(strlit "l",One);(strlit "esz",One)],(Yh guestFn_lst_push,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(En:YBv entry l data hp count cap width frame)by exact Layout.
destruct(YeAG entry z l data hp count cap width frame slot M H High eq_refl eq_refl En Call)as(-> &After).
set(base:=if count<?cap then data else hp)in*;set(slots:=if count<?cap then cap else cap*2)in*.
set(ptr:=(base+n2w count*n2w width)%w)in*.
assert(Below:w2n l+24<=w2n base)by(unfold base;destruct(count<?cap);assumption).
destruct(YcO _ _ _ _ _ _ Tail)as(u&Put&Back).
lazymatch type of Put with evaluate(_,?st)=_=>set(writer:=st)in*end.
assert(S:Ya writer(strlit "e")ptr)by(unfold writer,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Ix:Ya writer(strlit "idx")idx)by(unfold writer,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Id).
destruct(YbH writer u(loc "e")(loc "idx")ptr idx S Ix Put)as(_&_&Cells).
pose proof(proj1(Ybj _ _ _ _ Put))as LU.
rewrite evaluate_eqn in Back;cbn[evaluate_body loc eval]in Back;rewrite LU,S in Back;injection Back as<- <-.
split;[reflexivity|split;[exact Below|]];intros later HighLater.
destruct(After later HighLater)as(Words&Max&Capacity&Width&Span&Rest).
assert(Addr:w2n ptr=w2n base+count*width).
{ unfold ptr;rewrite word_mul_n2w;apply Yq;pose proof(w2n_lt Yz);nia. }
assert(Keep:forall off,off<=16 ->Yj u l off=Yj z l off).
{ intros off Bound;unfold Yj;rewrite Cells;[reflexivity|].
intro Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(w2n_lt base);lia);lia. }
split;[|exact(conj Max(conj Capacity(conj Width(conj Span Rest))))].
change(Yfa u l base(count+1)slots);unfold Yfa;rewrite !Keep by lia;exact Words.
Qed.
End Qasy.

Module Qasz.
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
Import QN QT QU Qc5 Qgv QZ QaK QaZ QaB Qay QaG QqY Qbc QbL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q6F QcK QfU Qa0 Q5d QaP Qac Qoe QdY QsC Qaqg Qak QY Qll Qsx QaO Qf0 QQ Qae Qbo Qaa Qad QaG Qaw Qaqh QqY Qasy.
Theorem YeAI {F}(s t:state 64 F)l data hp count cap width frame idx rv:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->Ya s(strlit "l")l ->Ya s(strlit "esz")(n2w width) ->Ya s(strlit "idx")idx ->
w2n l+24<=w2n data ->w2n l+24<=w2n hp ->YBv s l data hp count cap width frame ->
evaluate(Yh guestFn_lst_upsert_idx,s)=(Some(panSem.Return rv),t) ->
exists ptr base used slots,rv=ValWord ptr/\w2n l+24<=w2n base/\ w2n base<=w2n ptr/\w2n ptr+width<=w2n base+slots*width/\
((base=data/\slots=cap) \/(base=hp/\slots=cap*2)) /\ (used=count \/used=count+1) /\forall later:word 64,w2n hp<=w2n later ->YBv t l base later used slots width frame.
Proof.
intros M H High L W Id BelowL BelowH Layout Run;pose proof Layout as((D&Nn&K) &Count&Cap&Width&Span&Apart).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&u&Read&Tail& ->).
pose proof(YsZ s _ l 8 _ _ L Nn Read)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(p&v&ReadP&Rest& ->).
assert(L1:Ya(set_var(strlit "n")(ValWord(n2w count))s)(strlit "l")l)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact L).
pose proof(YsZ _ _ l 0 _ _ L1 D ReadP)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(i&z&ReadI&Final& ->);injection ReadI as<-.
lazymatch type of Final with evaluate(_,?st)=_=>set(start:=st)in*end.
change(evaluate(Seq YIX Ye20,start)=(Some(panSem.Return rv),z))in Final.
assert(At:Ya start(strlit "p")data/\Ya start(strlit "i")(n2w 0) /\Ya start(strlit "n")(n2w count) /\Ya start(strlit "esz")(n2w width) /\Ya start(strlit "l")l/\Ya start(strlit "idx")idx).
{ unfold start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8. }
destruct At as(P&J&N&Sz&Ll&Ix).
rewrite evaluate_eqn in Final;cbn[evaluate_body]in Final;rewrite fix_clock_evaluate in Final.
destruct(evaluate(YIX,start))as[[res|]q]eqn:R in Final.
- injection Final as -> ->.
destruct(Ye1z data count width 0 start z rv ltac:(lia)P J N Sz R)as(j&Lt& ->).
pose proof(YHX YIX eq_refl start z _(proj1 M)R)as Fr.
assert(End:j*width+width<=cap*width)by nia.
assert(Addr:w2n(data+n2w(j*width))%w=w2n data+j*width)by(apply Yq;pose proof(w2n_lt Yz);lia).
exists(data+n2w(j*width))%w,data,count,cap;split;[reflexivity|split;[exact BelowL|]].
rewrite Addr;split;[lia|split;[lia|split;[left;auto|split;[now left|]]]];intros later HighLater.
assert(Mem:memory z=memory s)by exact(f_equal(@memory 64 F)Fr).
split;[change(Yfa z l data count cap);unfold Yfa,Yj;rewrite Mem;exact(proj1 Layout)|].
split;[exact Count|split;[exact Cap|split;[exact Width|split;[exact Span|]]]].
intros a A;destruct(Apart a A)as(Old&Range&Header);split;[lia|exact(conj Range Header)].
- pose proof(YHX YIX eq_refl start q _(proj1 M)R)as Fr.
assert(Mem:memory q=memory s)by exact(f_equal(@memory 64 F)Fr).
assert(G:globals q=globals s)by exact(f_equal(@globals 64 F)Fr).
assert(Lq:Ya q(strlit "l")l)by(unfold Ya;rewrite(Ybk(strlit "l")YIX eq_refl _ _ _ R Logic.I);exact Ll).
assert(Wq:Ya q(strlit "esz")(n2w width))by(unfold Ya;rewrite(Ybk(strlit "esz")YIX eq_refl _ _ _ R Logic.I);exact Sz).
assert(Iq:Ya q(strlit "idx")idx)by(unfold Ya;rewrite(Ybk(strlit "idx")YIX eq_refl _ _ _ R Logic.I);exact Ix).
assert(Hq:Yo q hp)by(unfold Yo;rewrite G;exact H).
assert(Aq:YBv q l data hp count cap width frame)by(unfold YBv,Yfa,Yj;rewrite Mem;exact Layout).
destruct(YeAH q z l data hp count cap width frame idx rv(YQ _ _ _ _ R M)Hq High Lq Wq Iq BelowL BelowH Aq Final)as(-> &Below&Post).
set(base:=if count<?cap then data else hp)in*;set(slots:=if count<?cap then cap else cap*2)in*.
destruct(Post hp(N.le_refl _))as(_&Size&_&_&Limit&_).
assert(Addr:w2n(base+n2w count*n2w width)%w=w2n base+count*width)by(rewrite word_mul_n2w;apply Yq;pose proof(w2n_lt Yz);nia).
exists(base+n2w count*n2w width)%w,base,(count+1),slots;split;[reflexivity|split;[exact Below|]].
rewrite Addr;split;[lia|split;[nia|split;[unfold base,slots;destruct(count<?cap);auto|split;[now right|exact Post]]]].
Qed.
End Qasz.

Module Qat0.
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
Import QN QT QU Qc5 Qgv QZ QaK QaZ QaB Qay QaG QqY Qbc QbL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q6F QcK QfU Qa0 Q5d QaP Qac Qoe QdY QsC Qaqg Qak QY Qll Qsx QaO Qf0 QQ Qae Qbo Qaa Qad QaG Qaw Qbf Q4i Qfd Qam QJ Qaf Qasz QarL QarM.
Definition indexed_row_tail width arg body:=DecCall(strlit "e")One(strlit "lst_upsert_idx")[arg;Const(n2w width);loc "idx"]body.
End Qat0.

Module Qat1.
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
Import QN QT QU Qc5 Qgv QZ QaK QaZ QaB Qay QaG QqY Qbc QbL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q6F QcK QfU Qa0 Q5d QaP Qac Qoe QdY QsC Qaqg Qak QY Qll Qsx QaO Qf0 QQ Qae Qbo Qaa Qad QaG Qaw Qbf Q4i Qfd Qam QJ Qaf Qasz QarL QarM Qat0 Qas5 QcS.
Inductive builder_row_kind:=BalanceRow|CodeRow|StorageRow.
Definition YeAJ kind:=match kind with BalanceRow=>guestFn_add_balance_change|CodeRow=>guestFn_add_code_change|StorageRow=>guestFn_add_storage_write end.
Definition YeAK kind:N:=match kind with CodeRow=>24|_=>40 end.
Definition YeAL kind:exp 64:=match kind with BalanceRow=>panLang.Load One(increment(strlit "ad")(n2w 16))|CodeRow=>panLang.Load One(increment(strlit "ad")(n2w 32))|StorageRow=>loc "l" end.
Definition row_fields kind:=match kind with BalanceRow=>Ye5d|CodeRow=>Ye5X|StorageRow=>Ye7a end.
Definition Y3S kind:=indexed_row_tail(YeAK kind)(YeAL kind)(row_fields kind).


Definition row_values {F}kind(s:state 64 F):=match kind with CodeRow=>exists c len,Ya s(strlit "code")c/\Ya s(strlit "code_len")len
|_=>exists payload,FLOOKUP(locals s)(strlit(match kind with BalanceRow=>"post_balance"|_=>"new_value"end))=Some payload/\shape_of payload=Comb[One;One;One;One]end.
End Qat1.

Module Qat2.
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
Import QN QT QU Qc5 Qgv QZ QaK QaZ QaB Qay QaG QqY Qbc QbL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q6F QcK QfU Qa0 Q5d QaP Qac Qoe QdY QsC Qaqg Qak QY Qll Qsx QaO Qf0 QQ Qae Qbo Qaa Qad QaG Qaw Qbf Q4i Qfd Qam QJ Qaf Qasz QarL QarM Qat0 Qas5 QcS Qao Qat1 Qdn QaT Qax Qck QbO QcU.
Definition YeAM(p:prog 64):=match p with
|Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq(While _ _) (DecCall _ _ f _(Seq(Store _ _) (panLang.Return(Var Local k)))))))=>
bool_decide(f=strlit "lst_push") &&bool_decide(k=strlit "e")|_=>false end.
Definition YeAN(f:funname):=bool_decide(f=strlit "lst_upsert_idx").
Example upsert_entry_checked:
forallb(YqF YeAM YeAN)(functions guestAst)=true/\
forallb(YaG(YhU YeAM(fun _=>false))(fun _=>true))(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Example upsert_calls_checked:
List.Forall(fun p=>exists kind,p=Y3S kind)(YeZ(Qdn.invokes_name(strlit "lst_upsert_idx"))Ybo).
Proof. assert(Sites:YeZ(Qdn.invokes_name(strlit "lst_upsert_idx"))Ybo=
[Y3S StorageRow;Y3S BalanceRow;Y3S CodeRow])by(vm_compute;reflexivity).
rewrite Sites;constructor;[exists StorageRow;reflexivity|constructor;[exists BalanceRow;reflexivity|constructor;[exists CodeRow;reflexivity|constructor]]]. Qed.
End Qat2.

Module Qat3.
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
Import QN QT QU Qc5 Qgv QZ QaK QaZ QaB Qay QaG QqY Qbc QbL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q6F QcK QfU Qa0 Q5d QaP Qac Qoe QdY QsC Qaqg Qak QY Qll Qsx QaO Qf0 QQ Qae Qbo Qaa Qad QaG Qaw Qbf Q4i Qfd Qam QJ Qaf Qasz QarL QarM Qat0 Qas5 QcS Qao Qat1 Qdn QaT Qax Qck QbO QcU Qat2 QgV QFT QdR.
Definition YeAO {F}(kind:builder_row_kind)(s:state 64 F)l:=match kind with
|StorageRow=>Ya s(strlit "l")l
|BalanceRow=>exists ad,Ya s(strlit "ad")ad/\Yj s ad 16=panSem.Word l
|CodeRow=>exists ad,Ya s(strlit "ad")ad/\Yj s ad 32=panSem.Word l end.
Lemma YeAP {F}kind(s:state 64 F)l:eval s(YeAL kind)=Some(ValWord l) ->YeAO kind s l.
Proof. destruct kind;intros E;[exact(YKK s _ 16 l E)|exact(YKK s _ 32 l E)|exact E]. Qed.
End Qat3.

Module Qat4.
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
Import QN QT QU Qak QY QaZ QaG QaK Qll Qa6 QjK.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qsx QLF Qaw QQ Qad Qae Qgv Qbc Qo0 QZ Qay QaD QPL QaB QUK QU1 QaO Qf0 QsC QyP QSQ Qtv QgV QFT QaG Qak QY QvF QRL QJ Qbo Qac.
Import alignment.
Import Parameters.
Import QgS QaQ QbQ QaH Qgv QZ QUq Qdu QT2.

Import Qdz QcC Qgb Qlb Qio Qaq QfK QQ Qab Qaa Qaf QXo QR6 Qsk Q1d QVq QeG Qah.
Import list.
Import QAy Qbf.
Local Opaque guestAst.
Import QXl QcN QdT QjD Quz QF2 Qat3 Qat2 Qck Qax Qao Qat1 QbO QcU.
Definition YeAQ(p:prog 64):=match p with
|DecCall _ _ f[panLang.Load _ _;_;_]_=>bool_decide(f=strlit "lst_upsert_idx")|_=>false end.
Definition YeAR(p:prog 64):=match p with
|DecCall k One f[Var Local x]_=>bool_decide(k=strlit "ad") &&bool_decide(f=strlit "bal_ensure_account") &&bool_decide(x=strlit "addr")|_=>false end.
Example account_row_origins:
forallb(YqF YeAQ(fun _=>false))(functions guestAst)=true/\
forallb(YaG(YhU YeAQ YeAR)(fun _=>true))(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YeAS p:YeAR p=true ->exists tail,p=DecCall(strlit "ad")One(strlit "bal_ensure_account")[Var Local(strlit "addr")]tail.
Proof.
destruct p;try discriminate;match goal with|-context[DecCall ?k ?sh ?f ?args ?tail]=>destruct sh,args as[|a rest];try discriminate;destruct rest;try discriminate;destruct a;try discriminate end.
all:match goal with|-context[Var ?vk _]=>destruct vk;try discriminate end.
cbn[YeAR];intro E;repeat rewrite Bool.andb_true_iff in E;destruct E as((K&Name) &X);apply bool_decide_spec in K,Name,X;subst;eauto.
Qed.
Lemma YeAT {F} root(start caller:state 64 F)q:
code start=Yi ->excludes_site(YhU YeAQ YeAR)(fun _=>true)root=true ->YeAQ root=false ->
reached root start q caller ->YeAQ q=true ->
exists en fin ptr,reached root start(Yh guestFn_bal_ensure_account)en/\
evaluate(Yh guestFn_bal_ensure_account,en)=(Some(panSem.Return(ValWord ptr)),fin) /\
Ya caller(strlit "ad")ptr/\Yl caller=Yl fin.
Proof.
intros C Safe Off At Mark;destruct account_row_origins as(D&Parents).
destruct(Yf8 YeAQ YeAR(fun _=>false)D Parents root start caller q C Safe Off At Mark)
as(p&u&Visit&Edge& [Parent|(f&args&ls&rt&Bad&_)]);[|discriminate Bad].
destruct(YeAS p Parent)as(tail& ->).
assert(Decl:FLOOKUP Yi(strlit "bal_ensure_account")=Some([(strlit "addr",One)],(Yh guestFn_bal_ensure_account,One)))by(vm_compute;reflexivity).
inversion Edge;subst.
all:match goal with Enter:QJ.entry_call _ _ _ _ _ _|- _=>pose proof Enter as(vs&Args&Look&Tick);unfold lookup_code in Look;rewrite(YP _ _ C _ _ Visit),Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- _ RetShape|discriminate Look]end.
- discriminate Mark.
- destruct val as[[ptr]| |];try discriminate RetShape.
eexists _,_,_;split;[eapply reached_child;[exact Visit|eapply bound_run;eassumption]|split;[eassumption|split;[apply YaS|reflexivity]]].
Qed.
End Qat4.

Module QFj.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QN QQ QU QJ Qaf Qao Qcs QcY Qdx Ql3 Qax Qq2 Qft Qeq Qfh Qe0 Qbv QdN Qdu QzJ QDm QEd QDC QmA QbH Qai QG QY Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import string.
Import Ast.
Import QbO QcG QaM Qae Qaa QcU QlC QT QaD0 Qad Q64 QfW.
Definition YeAU(p:prog 64):=YbjI p||YbiZ p||
match p with
|DecCall k _ f[Const n]_=>bool_decide(k=strlit "ad") &&bool_decide(f=strlit "alloc") &&(w2n n=?40)
|Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq(While _ _) (DecCall _ _ f _ _))))=>bool_decide(f=strlit "lst_push")
|_=>false end.
Example builder_list_observed:forallb(YaG YeAU QcG.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
End QFj.

Module Qat5.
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
Import QN QT QU Qak QY QaZ QaG QaK Qll Qa6 QjK.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qsx QLF Qaw QQ Qad Qae Qgv Qbc Qo0 QZ Qay QaD QPL QaB QUK QU1 QaO Qf0 QsC QyP QSQ Qtv QgV QFT QaG Qak QY QvF QRL QJ Qbo Qac.
Import alignment.
Import Parameters.
Import QgS QaQ QbQ QaH Qgv QZ QUq Qdu QT2.

Import Qdz QcC Qgb Qlb Qio Qaq QfK QQ Qab Qaa Qaf QXo QR6 Qsk Q1d QVq QeG Qah.
Import list.
Import QAy Qbf.
Local Opaque guestAst.
Import QXl QcN QdT QjD Quz QF2 Qat3 Qat2 Qck Qax Qao Qat1 QbO QcU Qat4 Qit QFj Qdj Qn8.
Lemma YeAV {F}(s:state 64 F)tab ks ns ord pos size stride cap(hp:word 64):
mapped s ->YdE s tab ks ns ord pos size stride cap ->w2n ord+(cap+1)*8<=w2n hp ->sourceBase<=w2n hp.
Proof.
intros M((TN&NO&_) &_&_&_&_& (Dom&_) &_)Bound.
rewrite(proj2 M),(proj1 WORD_ADD_0)in Dom;pose proof(YB5 _ Dom);lia.
Qed.
Lemma YeAW {F}(s:state 64 F)tab hp:mapped s ->Ye5K s tab hp ->sourceBase<=w2n hp.
Proof.
intros M[(ks&ns&ord&half&Layout&_&_&_&_&_&_&End&_)|
(ks&ns&ord&half&pos&next&_& ((Layout&_) &_) &_&_&_&_&_&_&End)];
eapply YeAV;eassumption.
Qed.
End Qat5.

Module Qat6.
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
Import QN QT QU Qak QY QaZ QaG QaK Qll Qa6 QjK.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qsx QLF Qaw QQ Qad Qae Qgv Qbc Qo0 QZ Qay QaD QPL QaB QUK QU1 QaO Qf0 QsC QyP QSQ Qtv QgV QFT QaG Qak QY QvF QRL QJ Qbo Qac.
Import alignment.
Import Parameters.
Import QgS QaQ QbQ QcC QaH Qgv QZ QUq Qdu QT2 QR6 QVq.

Import QarK Quz Qlb QAy QXo Qaa Qsk QeG Qah.
Local Opaque guestAst.
Import Qab QA2 Qast Qzz Qasu QG Qb2 Qaq QnQ.
Theorem YeAX {F}(start s t:state 64 F)ad tab1 accounts rv segments residents:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Y43 s ->
Yo s tab1 ->sourceBase<=w2n tab1 ->w2n tab1<=w2n Yz ->aligned 3 tab1 ->Ya s(strlit "ad")ad ->
96<=w2n ad ->w2n ad+40<=w2n tab1 ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord accounts) ->sourceBase<=w2n accounts ->
Yno s ad accounts 20 24 segments(fun u=>YFA u residents) ->
(forall b len,segments b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n ad) ->
(forall caller key,reached Y43 s YXg caller ->Ya caller(strlit "addr")key ->
w2n key+20<=dimword 64/\forall a,Ycy key 20 a ->exists b len,segments b len/\YB b len a) ->
evaluate(Y43,s)=(Some(panSem.Return rv),t) ->
rv=ValWord ad/\exists end_fields hp,Yo t hp/\aligned 3 hp/\w2n ad+40<=w2n end_fields/\w2n end_fields<=w2n hp<=w2n Yz/\
Yno t hp accounts 20 24(Ypf segments ad end_fields) (fun u=>YFA u(Ypf residents ad end_fields)) /\Ysv t accounts(YFA t(Ypf residents ad end_fields)) /\YFA t(Ypf residents ad end_fields)ad/\Y6I s t segments.
Proof.
intros M Base Enter H Low High Al A Older Old Tab Floor In Bounds Query Run.
pose proof(path_mapped _ _ _ _ M Enter)as Ms.
destruct(Ye5J s t ad tab1 rv Ms H Low High Al A Old Run)
as(caller&fin&tab2&l1&l2&l3&d1&d2&d3&stop&At&Publish&Exit&Mc&AdC&Hc&S1&S2&L1&D1&L2&D2&L3&D3&Before&New).
destruct(Ye5M caller fin rv(proj1 Mc)Publish)as(tab&key&Table&Key).
destruct accounts_key_preserved as(Entries&Good).
assert(Tc:FLOOKUP(globals caller)(strlit "bal_accounts")=Some(ValWord accounts))by(rewrite(proj2(Yak _ _ Entries _ _ _ _(proj1 Ms)Good At));exact Tab).
rewrite Tc in Table;injection Table as<-.
assert(Dom:memaddrs caller=memaddrs s)by(rewrite(proj2 Ms);exact(proj2 Mc)).
pose proof(Ye5Q s caller ad stop accounts 20 24 3 segments(fun u=>YFA u residents)In ltac:(lia)Dom(reached_byte_order _ _ _ _ At)eq_refl(or_introl(or_introl eq_refl)) (fun b len Own=>proj2(proj2(Bounds b len Own)))Before)as Index.
pose proof(Ye5z caller(n2w 0)ad tab1 tab2 l1 l2 l3 d1 d2 d3 stop segments residents(New(n2w 0)ltac:(right;change(w2n(n2w 0:word 64))with 0;lia))ltac:(lia)L1 D1 L2 D2 L3(proj1 D3))as Member.
destruct(Query caller key At Key)as(Fit&Covered).
assert(Space:forall b len,Ypf segments ad stop b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n stop).
{ intros b len[B|(-> & ->)];[specialize(Bounds b len B)|];lia. }
destruct(YeA4 caller fin ad stop accounts key rv(fun u=>YFA u(Ypf residents ad stop)) (Ypf segments ad stop)Mc Hc
(YeA6 start caller stop M Base(Yn _ _ _ _ _ _ Enter At)Hc) (proj2 D3)Floor AdC Tc Key(Ye61 caller stop accounts _ residents ad stop Index)Member Space
ltac:(intros a W;destruct(Covered a W)as(b&len&B&Cell);exists b,len;split;[left;exact B|exact Cell])Fit Publish)
as(Result&hp&Ptr&Align&Room&Next&Values&Resident&Kept).
split;[exact Result|exists stop,hp;split;[change(Yo(Yl t)hp);rewrite Exit;exact Ptr|split;[exact Align|split;[lia|split;[exact Room|]]]]].
change(Yno(Yl t)hp accounts 20 24(Ypf segments ad stop)(fun u=>YFA u(Ypf residents ad stop)) /\Ysv(Yl t)accounts(YFA(Yl t)(Ypf residents ad stop)) /\YFA(Yl t)(Ypf residents ad stop)ad/\Y6I s(Yl t)segments);rewrite Exit;split;[exact Next|split;[exact Values|split;[exact Resident|]]].
intros b len a OldSeg Cell;change(memory fin a=memory s a);rewrite(Kept b len a(or_introl OldSeg)Cell);apply Before;specialize(Bounds b len OldSeg);unfold YB in Cell;lia.
Qed.
End Qat6.

Module Qat7.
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
Import QN QT QU Qak QY QaZ QaG QaK Qll Qa6 QjK.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qsx QLF Qaw QQ Qad Qae Qgv Qbc Qo0 QZ Qay QaD QPL QaB QUK QU1 QaO Qf0 QsC QyP QSQ Qtv QgV QFT QaG Qak QY QvF QRL QJ Qbo Qac.
Import alignment.
Import Parameters.
Import QgS QaQ QbQ QcC QaH Qgv QZ QUq Qdu QT2 QR6 QVq.

Import QarK Quz Qlb QAy QXo Qaa Qsk QeG Qah.
Local Opaque guestAst.
Import QA2 Qast Qzz Qasu QG Qb2 Qaq Qab Qasv Qasw.
Lemma builder_index_transport {F}(s t:state 64 F)hp tab size stride segments owns:
memory t=memory s ->memaddrs t=memaddrs s ->be t=be s ->Yno s hp tab size stride segments owns ->Yno t hp tab size stride segments owns.
Proof. destruct s,t;cbn[panSem.memory panSem.memaddrs panSem.be];intros Mem Dom Endian;subst;exact(fun I=>I). Qed.
Import Qat6 QnQ.
Theorem YeAY {F}(start s t:state 64 F)ad accounts key rv segments residents:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YOf s ->
Yo s ad ->sourceBase<=w2n ad<=w2n Yz ->96<=w2n ad ->
FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord accounts) ->sourceBase<=w2n accounts ->Ya s(strlit "addr")key ->
Yno s ad accounts 20 24 segments(fun u=>YFA u residents) ->
(forall b len,segments b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n ad) ->
(forall a,Ycy key 20 a ->exists b len,segments b len/\YB b len a) ->w2n key+20<=dimword 64 ->
evaluate(YOf,s)=(Some(panSem.Return rv),t) ->
rv=ValWord ad/\exists end_fields hp,Yo t hp/\aligned 3 hp/\w2n ad+40<=w2n end_fields/\w2n end_fields<=w2n hp<=w2n Yz/\
Yno t hp accounts 20 24(Ypf segments ad end_fields) (fun u=>YFA u(Ypf residents ad end_fields)) /\Ysv t accounts(YFA t(Ypf residents ad end_fields)) /\YFA t(Ypf residents ad end_fields)ad/\Y6I s t segments.
Proof.
intros M B Enter H(Low&High)Older Tab Base Key In Bounds Query Fit Run.
pose proof(path_mapped _ _ _ _ M Enter)as Ms.
destruct(YeA7 s t ad accounts key rv Ms H Low High Tab Key Run)
as(entry&fin&tab1&At&Fill&Exit&Me&He& (Lo&Hi) &Al&Ad&Old&G&Ke&Mem&Dom&Endian).
destruct(YeAX start entry fin ad tab1 accounts rv segments residents M B(Yn _ _ _ _ _ _ Enter At)He Lo Hi Al Ad Older Old G Base
(builder_index_transport s entry ad accounts 20 24 segments(fun u=>YFA u residents)Mem Dom Endian In)Bounds
ltac:(intros caller k Here K;unfold Ya in K,Ke;rewrite(YeAE F entry caller(proj1 Me)Here),Ke in K;injection K as<-;exact(conj Fit Query))Fill)
as(Result&end_fields&hp&Ptr&Align&Size&Room&Next&Values&Resident&Kept).
split;[exact Result|exists end_fields,hp;split;[change(Yo(Yl t)hp);rewrite Exit;exact Ptr|split;[exact Align|split;[exact Size|split;[exact Room|]]]]].
change(Yno(Yl t)hp accounts 20 24(Ypf segments ad end_fields)(fun u=>YFA u(Ypf residents ad end_fields)) /\Ysv(Yl t)accounts(YFA(Yl t)(Ypf residents ad end_fields)) /\YFA(Yl t)(Ypf residents ad end_fields)ad/\Y6I s(Yl t)segments);rewrite Exit;split;[exact Next|split;[exact Values|split;[exact Resident|]]].
intros b len a OldSeg Cell;change(memory fin a=memory s a);rewrite(Kept b len a OldSeg Cell),Mem;reflexivity.
Qed.
End Qat7.

Module Qat8.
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
Import QN QT QU Qak QY QaZ QaG QaK Qll Qa6 QjK.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qsx QLF Qaw QQ Qad Qae Qgv Qbc Qo0 QZ Qay QaD QPL QaB QUK QU1 QaO Qf0 QsC QyP QSQ Qtv QgV QFT QaG Qak QY QvF QRL QJ Qbo Qac.
Import alignment.
Import Parameters.
Import QgS QaQ QbQ QaH Qgv QZ QUq Qdu QT2.

Import Qdz QcC Qgb Qlb Qio Qaq QfK QQ Qab Qaa Qaf QXo QR6 Qsk Q1d QVq QeG Qah.
Import list.
Import QAy Qbf.
Local Opaque guestAst.
Import QXl QcN QdT QjD Quz QF2 Qfd Qc5.
Theorem YeAZ {F}(s t:state 64 F)accounts key ptr(owns:word 64->Prop):
mapped s ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord accounts) ->Ya s(strlit "addr")key ->
Ysv s accounts owns ->evaluate(Yh guestFn_bal_ensure_account,s)=(Some(panSem.Return(ValWord ptr)),t) ->
(owns ptr/\Yl t=Yl s) \/exists entry fin,
reached(Yh guestFn_bal_ensure_account)s YOf entry/\evaluate(YOf,entry)=(Some(panSem.Return(ValWord ptr)),fin) /\
Yl entry=Yl s/\Ya entry(strlit "addr")key/\Yl t=Yl fin.
Proof.
intros M Table Key Owned Run.
destruct(YeN _ _ _ _ _ _ _ _ _ _(reached_root(Yh guestFn_bal_ensure_account)s)Run)
as(vs&b&ls&rt&val&z&u&Args&Look&GetAt&Call&At&Tail&Exit&Tick).
cbn[extra.OPT_MMAP eval]in Args;rewrite Table,Key in Args;injection Args as<-.
assert(Decl:FLOOKUP Yi(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>set(get:=en)in*end.
pose proof(Yyj get z _(proj1 M)Call)as Fr.
destruct(YLz _ _ _ Call)as[Missing|(st&v&Site&Read&Hit)].
- subst val;right.
lazymatch type of Tail with evaluate(_,?en)=_=>set(entry:=en)in*end.
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Tail.
assert(Row:FLOOKUP(locals entry)(strlit "m")=Some(panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0)]))by(unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
cbn[evaluate_body eval]in Tail;rewrite Row in Tail;change(evaluate(YOf,entry)=(Some(panSem.Return(ValWord ptr)),u))in Tail.
exists entry,u;split.
+eapply reached_child;[exact At|apply seq_right_run].
rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite Row;change(evaluate(Skip,entry)=(None,entry));rewrite evaluate_eqn;reflexivity.
+split;[exact Tail|split;[exact Fr|split;[unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Key|exact Exit]]].
- left;subst val.
lazymatch type of Tail with evaluate(_,?en)=_=>set(entry:=en)in*end.
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Tail.
assert(Row:FLOOKUP(locals entry)(strlit "m")=Some(panSem.RStruct[ValWord(n2w 1);v]))by(unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
cbn[evaluate_body eval]in Tail;rewrite Row in Tail.
change(match evaluate(panLang.Return(RField 1(Var Local(strlit "m"))),entry)with
|(Some _ as res,mid)=>(res,mid)|(None,mid)=>evaluate(YOf,mid)end=(Some(panSem.Return(ValWord ptr)),u))in Tail.
rewrite(evaluate_eqn(panLang.Return _))in Tail;cbn[evaluate_body eval]in Tail;rewrite Row in Tail.
cbn in Tail;destruct(_<=?_)in Tail;inversion Tail;subst.
split;[exact(YND get z accounts key ptr owns(proj1 M)eq_refl eq_refl Owned Call)|rewrite Exit;exact Fr].
Qed.
End Qat8.

Module Qat9.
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
Import QN QT QU Qak QY QaZ QaG QaK Qll Qa6 QjK.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qsx QLF Qaw QQ Qad Qae Qgv Qbc Qo0 QZ Qay QaD QPL QaB QUK QU1 QaO Qf0 QsC QyP QSQ Qtv QgV QFT QaG Qak QY QvF QRL QJ Qbo Qac.
Import alignment.
Import Parameters.
Import QgS QaQ QbQ QaH Qgv QZ QUq Qdu QT2.

Import Qdz QcC Qgb Qlb Qio Qaq QfK QQ Qab Qaa Qaf QXo QR6 Qsk Q1d QVq QeG Qah.
Import list.
Import QAy Qbf.
Local Opaque guestAst.
Import QXl QcN QdT QjD Quz QF2 Qat3 Qat2 Qck Qax Qao Qat1 QbO QcU Qat4 Qit QFj Qdj Qn8 Qzz QarK QpT Qn9.
Theorem YeAa {F}(s:state 64 F)hp tab size stride segments owns:
Yno s hp tab size stride segments owns ->Ye5G s tab hp size stride/\Ysv s tab(owns s).
Proof.
intros[Empty|(Live&Rows)].
- destruct Empty as(ks&ns&ord&half&Layout&Header&Root&Min&Ak&An&Ao&End&_).
split;[left;exists ks,ns,ord,half;split;[exact Layout|split;[exact Header|split;[exact Root|split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|]]]]]]]];intros b len Bad;contradiction|left;exact Root].
- split.
+right;destruct Live as(ks&ns&ord&half&pos&next&_&Rest);exists ks,ns,ord,half,pos,next;split;[exact I|exact Rest].
+eapply Ybma;[exact Live|eapply Ybmc;[|exact Rows]].
intros v H;exact(H s(fun _ _ _ _ _=>eq_refl)).
Qed.
Lemma YeAb {F}(s:state 64 F)hp tab size stride:mapped s ->Ye5G s tab hp size stride ->sourceBase<=w2n tab.
Proof.
intros M[(ks&ns&ord&half&Layout&_)|(ks&ns&ord&half&pos&next&_& ((Layout&_) &_) &_)];
destruct Layout as(_&_&_&_&_& (Dom&_) &_);rewrite(proj2 M),(proj1 WORD_ADD_0)in Dom;exact(proj1(YB5 _ Dom)).
Qed.
End Qat9.

Module QatA.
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
Import QN QT QU Qak QY QaZ QaG QaK Qll Qa6 QjK.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qsx QLF Qaw QQ Qad Qae Qgv Qbc Qo0 QZ Qay QaD QPL QaB QUK QU1 QaO Qf0 QsC QyP QSQ Qtv QgV QFT QaG Qak QY QvF QRL QJ Qbo Qac.
Import alignment.
Import Parameters.
Import QgS QaQ QbQ QcC QaH Qgv QZ QUq Qdu QT2 QR6 QVq.

Import QarK Quz Qlb QAy QXo Qaa Qsk QeG Qah.
Local Opaque guestAst.
Import QA2 Qast Qzz Qasu QG Qb2 Qaq Qab Qasv Qasw Qat5 Qat7 QnQ Qat8 Qat9 Qit.
Theorem YeAc {F}(start s t:state 64 F)hp accounts key ptr segments residents:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_bal_ensure_account)s ->
Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->96<=w2n hp ->
FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord accounts) ->Ya s(strlit "addr")key ->
Yno s hp accounts 20 24 segments(fun u=>YFA u residents) ->
(forall b len,segments b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->
(forall a,Ycy key 20 a ->exists b len,segments b len/\YB b len a) ->w2n key+20<=dimword 64 ->
evaluate(Yh guestFn_bal_ensure_account,s)=(Some(panSem.Return(ValWord ptr)),t) ->
exists next more resident',Yo t next/\aligned 3 next/\w2n hp<=w2n next<=w2n Yz/\
(forall b len,segments b len ->more b len) /\(forall b len,more b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n next) /\
Yno t next accounts 20 24 more(fun u=>YFA u resident') /\YFA t resident' ptr/\
Y6I s t segments/\(resident'=residents \/exists stop,w2n hp+40<=w2n stop<=w2n next/\resident'=Ypf residents hp stop).
Proof.
intros M B Enter H Al High Older Table Key In Bounds Query Fit Run.
pose proof(path_mapped _ _ _ _ M Enter)as Ms.
destruct(YeAa s hp accounts 20 24 segments(fun u=>YFA u residents)In)as(Layout&Values).
pose proof(YeAb s hp accounts 20 24 Ms Layout)as Base.
pose proof(YeAW s accounts hp Ms Layout)as Low.
destruct(YeAZ s t accounts key ptr(YFA s residents)Ms Table Key Values Run)as[(Member&Fr)|(entry&fin&At&Tail&Pre&K&Exit)].
- exists hp,segments,residents;split;[change(Yo(Yl t)hp);rewrite Fr;exact H|split;[exact Al|split;[lia|split;[auto|split;[exact Bounds|]]]]].
split;[change(Yno(Yl t)hp accounts 20 24 segments(fun u=>YFA u residents));rewrite Fr;exact In|split;[change(YFA(Yl t)residents ptr);rewrite Fr;exact Member|split;[intros b len a Seg Cell;change(memory(Yl t)a=memory s a);rewrite Fr;reflexivity|left;reflexivity]]].
- assert(He:Yo entry hp)by(change(Yo(Yl entry)hp);rewrite Pre;exact H).
assert(Te:FLOOKUP(globals entry)(strlit "bal_accounts")=Some(ValWord accounts))by(change(FLOOKUP(globals(Yl entry))(strlit "bal_accounts")=Some(ValWord accounts));rewrite Pre;exact Table).
assert(Ie:Yno entry hp accounts 20 24 segments(fun u=>YFA u residents))by(change(Yno(Yl entry)hp accounts 20 24 segments(fun u=>YFA u residents));rewrite Pre;exact In).
destruct(YeAY start entry fin hp accounts key(ValWord ptr)segments residents M B(Yn _ _ _ _ _ _ Enter At)He(conj Low High)Older Te Base K Ie Bounds Query Fit Tail)
as(Result&end_fields&next&Ptr&Align&Size&Room&Next&Rows&Member&Kept).
injection Result as Eq;subst ptr.
exists next,(Ypf segments hp end_fields),(Ypf residents hp end_fields);split;[change(Yo(Yl t)next);rewrite Exit;exact Ptr|split;[exact Align|split;[lia|split;[intros;left;assumption|split]]]].
+intros b len[Old|(-> & ->)];[specialize(Bounds b len Old)|];lia.
+split;[change(Yno(Yl t)next accounts 20 24(Ypf segments hp end_fields)(fun u=>YFA u(Ypf residents hp end_fields)));rewrite Exit;exact Next|split].
*change(YFA(Yl t)(Ypf residents hp end_fields)hp);rewrite Exit;exact Member.
*split.
-- intros b len a Seg Cell;change(memory(Yl t)a=memory s a);rewrite Exit;change(memory fin a=memory s a);rewrite(Kept b len a Seg Cell);change(memory(Yl entry)a=memory s a);rewrite Pre;reflexivity.
-- right;exists end_fields;split;[lia|reflexivity].
Qed.

Theorem YeAd {F}(start s t:state 64 F)hp accounts key ptr segments residents:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_bal_ensure_account)s ->
Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->96<=w2n hp ->
FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord accounts) ->Ya s(strlit "addr")key ->
Yno s hp accounts 20 24 segments(fun u=>YFA u residents) ->
(forall b len,segments b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->
(forall a,Ycy key 20 a ->exists b len,segments b len/\YB b len a) ->w2n key+20<=dimword 64 ->
evaluate(Yh guestFn_bal_ensure_account,s)=(Some(panSem.Return(ValWord ptr)),t) ->
exists next more resident',Yo t next/\aligned 3 next/\w2n hp<=w2n next<=w2n Yz/\
(forall b len,segments b len ->more b len) /\(forall b len,more b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n next) /\
Yno t next accounts 20 24 more(fun u=>YFA u resident') /\YFA t resident' ptr/\
(resident'=residents \/exists stop,w2n hp+40<=w2n stop<=w2n next/\resident'=Ypf residents hp stop).
Proof.
intros M B Enter H Al High Older Table Key In Bounds Query Fit Run.
destruct(YeAc start s t hp accounts key ptr segments residents M B Enter H Al High Older Table Key In Bounds Query Fit Run)
as(next&more&regions&Ptr&A&Grow&Ext&Sized&Index&Lists&Kept&Shape).
exists next,more,regions;exact(conj Ptr(conj A(conj Grow(conj Ext(conj Sized(conj Index(conj Lists Shape))))))).
Qed.
End QatA.

Module QatB.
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
Import QN QT QU Qak QY QaZ QaG QaK Qll Qa6 QjK.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qsx QLF Qaw QQ Qad Qae Qgv Qbc Qo0 QZ Qay QaD QPL QaB QUK QU1 QaO Qf0 QsC QyP QSQ Qtv QgV QFT QaG Qak QY QvF QRL QJ Qbo Qac.
Import alignment.
Import Parameters.
Import QgS QaQ QbQ QaH Qgv QZ QUq Qdu QT2.

Import Qdz QcC Qgb Qlb Qio Qaq QfK QQ Qab Qaa Qaf QXo QR6 Qsk Q1d QVq QeG Qah.
Import list.
Import QAy Qbf.
Local Opaque guestAst.
Import QXl QcN QdT QjD Quz QF2 Qfd Qc5.
Theorem YeAe {F}(s t:state 64 F)accounts key rv:
mapped s ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord accounts) ->Ya s(strlit "addr")key ->
evaluate(Yh guestFn_bal_ensure_account,s)=(Some(panSem.Return rv),t) ->
Yl t=Yl s \/exists entry fin,
reached(Yh guestFn_bal_ensure_account)s YOf entry/\evaluate(YOf,entry)=(Some(panSem.Return rv),fin) /\
Yl entry=Yl s/\Ya entry(strlit "addr")key/\Yl t=Yl fin.
Proof.
intros M Table Key Run.
destruct(YeN _ _ _ _ _ _ _ _ _ _(reached_root(Yh guestFn_bal_ensure_account)s)Run)
as(vs&b&ls&rt&val&z&u&Args&Look&GetAt&Call&At&Tail&Exit&Tick).
cbn[extra.OPT_MMAP eval]in Args;rewrite Table,Key in Args;injection Args as<-.
assert(Decl:FLOOKUP Yi(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>set(get:=en)in*end.
pose proof(Yyj get z _(proj1 M)Call)as Fr.
destruct(YLz _ _ _ Call)as[Missing|(st&v&Site&Read&Hit)].
- subst val;right.
lazymatch type of Tail with evaluate(_,?en)=_=>set(entry:=en)in*end.
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Tail.
assert(Row:FLOOKUP(locals entry)(strlit "m")=Some(panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0)]))by(unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
cbn[evaluate_body eval]in Tail;rewrite Row in Tail;change(evaluate(YOf,entry)=(Some(panSem.Return rv),u))in Tail.
exists entry,u;split.
+eapply reached_child;[exact At|apply seq_right_run].
rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite Row;change(evaluate(Skip,entry)=(None,entry));rewrite evaluate_eqn;reflexivity.
+split;[exact Tail|split;[exact Fr|split;[unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Key|exact Exit]]].
- left;subst val.
lazymatch type of Tail with evaluate(_,?en)=_=>set(entry:=en)in*end.
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Tail.
assert(Row:FLOOKUP(locals entry)(strlit "m")=Some(panSem.RStruct[ValWord(n2w 1);v]))by(unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
cbn[evaluate_body eval]in Tail;rewrite Row in Tail.
change(match evaluate(panLang.Return(RField 1(Var Local(strlit "m"))),entry)with
|(Some _ as res,mid)=>(res,mid)|(None,mid)=>evaluate(YOf,mid)end=(Some(panSem.Return rv),u))in Tail.
rewrite(evaluate_eqn(panLang.Return _))in Tail;cbn[evaluate_body eval]in Tail;rewrite Row in Tail.
cbn in Tail;destruct(_<=?_)in Tail;inversion Tail;subst.
rewrite Exit;exact Fr.
Qed.
End QatB.

Module QatC.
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
Import QN QT QU Qak QY QaZ QaG QaK Qll Qa6 QjK.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qsx QLF Qaw QQ Qad Qae Qgv Qbc Qo0 QZ Qay QaD QPL QaB QUK QU1 QaO Qf0 QsC QyP QSQ Qtv QgV QFT QaG Qak QY QvF QRL QJ Qbo Qac.
Import alignment.
Import Parameters.
Import QgS QaQ QbQ QcC QaH Qgv QZ QUq Qdu QT2 QR6 QVq.

Import QarK Quz Qlb QAy QXo Qaa Qsk QeG Qah.
Local Opaque guestAst.
Import QA2 Qast Qzz Qasu QG Qb2 Qaq Qab Qasv Qasw Qat5 Qat7 QnQ Qat8 Qat9 Qit QatA Qat4 Qax Qck QaO QsC.
Definition YeAf {F}(en:state 64 F)frame:=
exists hp accounts key segments residents,
Yo en hp/\ aligned 3 hp/\ w2n hp<=w2n Yz/\ 96<=w2n hp/\
FLOOKUP(globals en)(strlit "bal_accounts")=Some(ValWord accounts) /\ Ya en(strlit "addr")key/\
Yno en hp accounts 20 24 segments(fun u=>YFA u residents) /\
(forall b len,segments b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) /\
(forall a,Ycy key 20 a ->exists b len,segments b len/\YB b len a) /\w2n key+20<=dimword 64/\
owned_below frame hp/\(forall x,cells frame x ->forall b len,residents b len ->QsC.outside_bytes x b len).
Theorem YeAg {F} root(start before caller:state 64 F)q frame ad off width l:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start root before ->
excludes_site(YhU YeAQ YeAR)(fun _=>true)root=true ->YeAQ root=false ->
(forall en,reached root before(Yh guestFn_bal_ensure_account)en ->YeAf en frame) ->
reached root before q caller ->YeAQ q=true ->Ya caller(strlit "ad")ad ->
(off=16/\width=40 \/off=32/\width=24) ->Yj caller ad off=Word l ->
exists hp data n cap,Yo caller hp/\w2n l+24<=w2n data/\YBv caller l data hp n cap width frame.
Proof.
intros M B Enter Safe Outside Directory At Mark Ad Field Slot.
destruct(YeAT root before caller q(proj1(path_mapped _ _ _ _ M Enter))Safe Outside At Mark)
as(en&fin&ptr&Here&Run&Local&Eq).
unfold Ya in Ad,Local;rewrite Ad in Local;injection Local as<-.
destruct(Directory en Here)as(hp&accounts&key&segments&residents&H&A&Hi&Lo&Table&Key&I&Bounds&Query&Fit&Bound&Away).
destruct(YeAd start en fin hp accounts key ad segments residents M B(Yn _ _ _ _ _ _ Enter Here)
H A Hi Lo Table Key I Bounds Query Fit Run)as(next&more&regions&Ptr&Align&Room&Ext&Sized&Index&Lists&G).
assert(Post:YFA caller regions ad)by(change(YFA(Yl caller)regions ad);rewrite Eq;exact Lists).
assert(One:YKe caller regions ad off width)by(destruct Post as(Bal&Nonce&Code);destruct Field as[(-> & ->)|(-> & ->)];assumption).
destruct(Ye5x caller regions ad off width l next frame One Slot)as(data&n&cap&Before&Layout).
- intros x X;specialize(Bound x X);lia.
- intros x X b len R;destruct G as[->|(stop&Size& ->)];[exact(Away x X b len R)|].
destruct R as[R|(-> & ->)];[exact(Away x X b len R)|left;exact(Bound x X)].
- exists next,data,n,cap;split;[change(Yo(Yl caller)next);rewrite Eq;exact Ptr|auto].
Qed.
End QatC.

Module QatD.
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
Import QN QT QU Qak QY QaZ QaG QaK Qll Qa6 QjK.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qsx QLF Qaw QQ Qad Qae Qgv Qbc Qo0 QZ Qay QaD QPL QaB QUK QU1 QaO Qf0 QsC QyP QSQ Qtv QgV QFT QaG Qak QY QvF QRL QJ Qbo Qac.
Import alignment.
Import Parameters.
Import QgS QaQ QbQ QcC QaH Qgv QZ QUq Qdu QT2 QR6 QVq.

Import QarK Quz Qlb QAy QXo Qaa Qsk QeG Qah.
Local Opaque guestAst.
Import QA2 Qast Qzz Qasu QG Qb2 Qaq Qab Qasv Qasw Qat5 Qat7 QnQ Qat8 Qat9 Qit QatA Qat4 Qax Qck QaO QsC QatB QatC.
Definition YeAh {F}(en:state 64 F)frame:=
exists hp accounts key segments residents,
Yo en hp/\ aligned 3 hp/\ w2n hp<=w2n Yz/\ 96<=w2n hp/\
FLOOKUP(globals en)(strlit "bal_accounts")=Some(ValWord accounts) /\ Ya en(strlit "addr")key/\
Yno en hp accounts 20 24 segments(fun u=>YFA u residents) /\
(forall b len,segments b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) /\
(forall a,Ycy key 20 a ->exists b len,segments b len/\YB b len a) /\w2n key+20<=dimword 64/\
owned_below frame hp/\(forall x,cells frame x ->forall b len,residents b len ->QsC.outside_bytes x b len) /\(forall x,cells frame x ->exists b len,segments b len/\YB b len x).
Lemma YeAi {F}(en:state 64 F)frame:YeAh en frame ->YeAf en frame.
Proof.
intros(hp&accounts&key&segments&residents&H&A&Hi&Lo&Table&Key&I&Bounds&Query&Fit&Bound&Away&Coverage).
exists hp,accounts,key,segments,residents;exact(conj H(conj A(conj Hi(conj Lo(conj Table(conj Key(conj I(conj Bounds(conj Query(conj Fit(conj Bound Away))))))))))).
Qed.
Theorem YeAj {F}(start s t:state 64 F)frame rv:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_bal_ensure_account)s ->
YeAh s frame ->evaluate(Yh guestFn_bal_ensure_account,s)=(Some(panSem.Return rv),t) ->
forall a,cells frame a ->memory t a=memory s a.
Proof.
intros M B Enter(hp&accounts&key&segments&residents&H&A&Hi&Lo&Table&Key&I&Bounds&Query&Fit&Bound&Away&Coverage)Run a Own.
pose proof(path_mapped _ _ _ _ M Enter)as Ms.
destruct(YeAe s t accounts key rv Ms Table Key Run)as[Fr|(entry&fin&At&Tail&Pre&K&Exit)].
- change(memory(Yl t)a=memory s a);rewrite Fr;reflexivity.
- destruct(YeAa s hp accounts 20 24 segments(fun u=>YFA u residents)I)as(Layout&Values).
pose proof(YeAb s hp accounts 20 24 Ms Layout)as Base.
pose proof(YeAW s accounts hp Ms Layout)as Low.
assert(He:Yo entry hp)by(change(Yo(Yl entry)hp);rewrite Pre;exact H).
assert(Te:FLOOKUP(globals entry)(strlit "bal_accounts")=Some(ValWord accounts))by(change(FLOOKUP(globals(Yl entry))(strlit "bal_accounts")=Some(ValWord accounts));rewrite Pre;exact Table).
assert(Ie:Yno entry hp accounts 20 24 segments(fun u=>YFA u residents))by(change(Yno(Yl entry)hp accounts 20 24 segments(fun u=>YFA u residents));rewrite Pre;exact I).
destruct(YeAY start entry fin hp accounts key rv segments residents M B(Yn _ _ _ _ _ _ Enter At)He(conj Low Hi)Lo Te Base K Ie Bounds Query Fit Tail)
as(_&last&next&Ptr&Align&Size&Room&Next&Rows&Member&Kept).
destruct(Coverage a Own)as(b&len&Seg&Cell);change(memory(Yl t)a=memory s a);rewrite Exit;change(memory fin a=memory s a);rewrite(Kept b len a Seg Cell);change(memory(Yl entry)a=memory s a);rewrite Pre;reflexivity.
Qed.
End QatD.

Module Q6u.
Import QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qbs Qcl QjY QdS Qa5 QcF.
Import alignment.
Import QFL QIk Qb1 Qes QeR Qdv Qic Qcj Qass QkX Qnl Qbh QbR QGN Q4z QA2 QnQ Qzz QatD Qaq.
Definition YeAk {F}(s:state 64 F)hp tab segments regions:=
Yo s hp/\FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord tab) /\88<=w2n tab/\
Yno s hp tab 20 24 segments(fun u=>YFA u regions) /\
(forall b len,segments b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) /\
(forall b len,regions b len ->w2n b+len<=w2n hp).


Example fresh_keeps_directory:
forallb(Qah.entry_ok(strlit "bal_accounts")YeA3)(functions guestAst)=true/\
keeps_key(strlit "bal_accounts")YeA3 Qc1.fresh_tx_call=true.
Proof. vm_compute;split;reflexivity. Qed.
End Q6u.
