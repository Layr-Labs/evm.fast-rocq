From Candidate Require Import ProofBatch0000 ProofBatch0006 ProofBatch0009 ProofBatch0004 ProofBatch0014 ProofBatch0005 ProofBatch0045 ProofBatch0047 ProofBatch0013 ProofBatch0012 ProofBatch0060 ProofBatch0022 ProofBatch0067 ProofBatch0030 ProofBatch0059 ProofBatch0042 ProofBatch0043 ProofBatch0015 ProofBatch0018 ProofBatch0068 ProofBatch0044 ProofBatch0011 ProofBatch0001 ProofBatch0003 ProofBatch0051 ProofBatch0036 ProofBatch0055 ProofBatch0023 ProofBatch0029 ProofBatch0049 ProofBatch0038 ProofBatch0026 ProofBatch0034 ProofBatch0046 ProofBatch0037 ProofBatch0024 ProofBatch0035 ProofBatch0039 ProofBatch0050 ProofBatch0040 ProofBatch0052 ProofBatch0016 ProofBatch0053 ProofBatch0054 ProofBatch0028 ProofBatch0057 ProofBatch0007 ProofBatch0056 ProofBatch0064 ProofBatch0063 ProofBatch0025.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.HOL.src.list.src Require list.

Module QgC.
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
Import QN QT QU Qak QY QaX QaF QaJ Qkr Qa7 QiG.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qqq QIJ Qat QQ Qad Qae QfZ Qbc QnG QZ Qav QaC.
Import QNn QaB.
Import QSp.
Import QSB QaL QfB.
Import QrJ QwR.
Import QQq QrA Qg0.
Import QDS QaF Qak QY.
Import Qti QO7 QJ Qbs Qac.
Import alignment.
Import Parameters.
Import Qg7 QaO QbI Qco QaI QfZ QZ.
Import QRU Qde.
Import QRf QPj QS5.

Import QacZ Qs5.
Import QkA QxM QUT Qaa Qr1 Qew Qah.
Local Opaque guestAst.
Import Qx1 QPj QO7 Qaq.
Import QzI QXW.
Import Qnd Q2m Q9d.
Import QmA Qxe.
Import QaiO Q2K.
Import Qc4.
Import Qal8 Qa4a.
Definition YchI(hp:word 64)(old new:word 64->N->Prop):=
forall b len,new b len ->old b len \/w2n hp<=w2n b.
Lemma YkCn hp(mid:word 64)old next final:
w2n hp<=w2n mid ->YchI hp old next ->YchI mid next final ->YchI hp old final.
Proof. intros G A B b len F;destruct(B b len F)as[X|L];[exact(A b len X)|right;lia]. Qed.


Lemma YgQq(hp stop:word 64)records(zones:YzA)ad k(updated:word 64->N->Prop):
(updated=zones ad k \/updated=YoK(zones ad k)hp stop) ->
YchI hp(YJH records zones)(YJH records(Ya8h zones ad k updated)).
Proof.
intros Shape b len(p & j & P & S);unfold Ya8h in S;destruct(decide _)as[(-> & ->)|N].
- destruct Shape as[->| ->];[left;exists ad,k;auto|];destruct S as[S|(-> & ->)];[left;exists ad,k;auto|right;lia].
- left;exists p,j;auto.
Qed.
Lemma YgQp(hp:word 64)records zones(fresh:account_list_kind->word 64->N->Prop):
(forall k b len,fresh k b len ->w2n hp<=w2n b) ->
YchI hp(YJH records zones)(YJH(Y69 records hp)(Yazz zones hp fresh)).
Proof.
intros Low b len(p & k & A & S);unfold Yazz in S;destruct(decide(p=hp))as[->|N];[right;exact(Low k b len S)|].
left;exists p,k;destruct A as[Eq|A];[contradiction|auto].
Qed.
Definition YoA(hp:word 64)(segments:word 64->N->Prop)records zones(more:word 64->N->Prop)rs zs:=
(forall b len,segments b len ->more b len) /\(forall p,rs p ->records p \/w2n hp<=w2n p) /\YchI hp(YJH records zones)(YJH rs zs).
Lemma Y0Z hp segments records zones:YoA hp segments records zones segments records zones.
Proof. split;[auto|split;[auto|intros b len R;left;exact R]]. Qed.
Lemma YbFM hp(mid:word 64)seg records zones next rs zs more final fs:
w2n hp<=w2n mid ->YoA hp seg records zones next rs zs ->YoA mid next rs zs more final fs ->
YoA hp seg records zones more final fs.
Proof. intros G[E[R P]] [E' [R' P']];split;[auto|split;[|exact(YkCn hp mid _ _ _ G P P')]].
intros p F;destruct(R' p F)as[X|L];[exact(R p X)|right;lia]. Qed.
End QgC.

Module Qdoq.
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
Import QN QT QU Qak QY QaX QaF QaJ Qkr Qa7 QiG.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qqq QIJ Qat QQ Qad Qae QfZ Qbc QnG QZ Qav QaC.
Import QNn QaB.
Import QSp.
Import QSB QaL QfB.
Import QrJ QwR.
Import QQq QrA Qg0.
Import QDS QaF Qak QY.
Import Qti QO7 QJ Qbs Qac.
Import alignment.
Import Parameters.
Import Qg7 QaO QbI Qco QaI QfZ QZ.
Import QRU Qde.
Import QRf QPj QS5.

Import QacZ Qs5.
Import QkA QxM QUT Qaa Qr1 Qew Qah.
Local Opaque guestAst.
Import Qx1 QPj QO7 Qaq.
Import QzI QXW.
Import Qnd Q2m Q9d.
Import QmA Qxe.
Import QaiO Q2K.
Import Qc4.
Import Qagt Q7m.
Import Qak8 QagK Qak9.
Import Qane QamI Qal8 Qanf.
Import QgC.
Theorem YhWY {F}kind(s t:state 64 F)hp segments records zones ad k l idx rv:
account_list_catalog s hp segments records zones ->(forall b len,segments b len ->w2n b+len<=w2n hp) ->
records ad ->Yj s ad(Yvm k)=Word l ->Yatv kind=Ywv k ->
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->eval s(Yala kind)=Some(ValWord l) ->Ya s(strlit "idx")idx ->row_values kind s ->
evaluate(Y17 kind,s)=(Some(panSem.Return rv),t) ->
exists stop more zones',Yo t stop /\w2n hp<=w2n stop<=w2n Yy /\(more=segments \/(more=YoK segments hp stop /\w2n hp+24<=w2n stop)) /\YoA hp segments records zones more records zones' /\account_list_catalog t stop more records zones'.
Proof.
intros Cat B A Slot W M H High Arg Id V Run.
pose proof Cat as[Lists Rows Cover Apart Pairs Limit].
pose proof(Lists ad A k)as Live;rewrite <- W in Live.
destruct(YlTh kind s t(zones ad k)ad(Yvm k)l hp idx rv M H High Arg Id V Live Slot ltac:(destruct k;cbn;lia) (fun b len Own=>Limit ad k b len A Own)Run)
as(stop & updated & Ptr & Grow & Shape & Bounded & Slot' & Post).
rewrite W in Post.
destruct(YfAv s t hp stop segments records zones ad k updated Cat A(proj1 Grow)B Shape Post
(fun peer j Reg Dist=>YhWX kind s t hp segments records zones ad peer k j l idx rv Cat B A Reg Dist Slot W M H High Arg Id V Run))
as(more & Same & Final).
exists stop,more,(Ya8h zones ad k updated);split;[exact Ptr|split;[exact Grow|split;[exact Same|split;[|exact Final]]]].
split;[intros b len S;destruct Same as[->|(-> & _)];[exact S|left;exact S]|].
split;[auto|]. apply(YgQq hp stop records zones ad k updated);destruct Shape as[(S & _)|(S & _)];auto.
Qed.
End Qdoq.

Module QanV.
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
Import QN QT QU Qak QY QaX QaF QaJ Qkr Qa7 QiG.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qqq QIJ Qat QQ Qad Qae QfZ Qbc QnG QZ Qav QaC.
Import QNn QaB.
Import QSp.
Import QSB QaL QfB.
Import QrJ QwR.
Import QQq QrA Qg0.
Import QDS QaF Qak QY.
Import Qti QO7 QJ Qbs Qac.
Import alignment.
Import Parameters.
Import Qg7 QaO QbI Qco QaI QfZ QZ.
Import QRU Qde.
Import QRf QPj QS5.

Import QacZ Qs5.
Import QkA QxM QUT Qaa Qr1 Qew Qah.
Local Opaque guestAst.
Import Qx1 QPj QO7 Qaq.
Import QzI QXW.
Import Qnd Q2m Q9d.
Import QmA Qxe.
Import QaiO Q2K.
Import Qc4.
Import Qagt Q7m.
Import Qak8 QagK Qak9.
Import Qane QamI Qal8 Qanf.
Import Qdoq QcEK Qav7.
Import QgC.
Theorem YiuW {F}kind(s t:state 64 F)hp segments records zones tab ad k l idx rv:
Ym3 s hp tab 20 24 segments(fun _ p=>records p) ->
account_list_catalog s hp segments records zones ->(forall b len,segments b len ->w2n b+len<=w2n hp) ->
records ad ->Yj s ad(Yvm k)=Word l ->Yatv kind=Ywv k ->
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->eval s(Yala kind)=Some(ValWord l) ->Ya s(strlit "idx")idx ->row_values kind s ->
evaluate(Y17 kind,s)=(Some(panSem.Return rv),t) ->
exists stop more zones',Yo t stop /\w2n hp<=w2n stop<=w2n Yy /\(more=segments \/(more=YoK segments hp stop /\w2n hp+24<=w2n stop)) /\YoA hp segments records zones more records zones' /\Ym3 t stop tab 20 24 more(fun _ p=>records p) /\account_list_catalog t stop more records zones'.
Proof.
intros Index Cat B A Slot W M H High Arg Id V Run.
destruct(YhWY kind s t hp segments records zones ad k l idx rv Cat B A Slot W M H High Arg Id V Run)as(stop & more & new & Ptr & Grow & Shape & Progress & Final).
destruct(Yegu s hp segments records zones ad k l Cat A Slot)as(data & n & cap & Before & Layout);rewrite <-W in Layout.
pose proof(Yejd kind s t l data hp n cap _ idx rv M H High Arg Id V Layout Run)as Keep.
exists stop,more,new;split;[exact Ptr|split;[exact Grow|split;[exact Shape|split;[exact Progress|split;[|exact Final]]]]].
eapply(Ydn4 s t hp stop tab 20 24 3 segments more records Index(proj1 Grow));[rewrite(proj2 M);exact(proj2(YP _ _ _ _ Run M))|exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))|reflexivity|left;left;reflexivity|destruct Shape as[S|(S & _)];auto|exact Keep].
Qed.
End QanV.

Module Qchq.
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
Import QN QT QU Qc2 QfZ QZ QaJ QaX QaB Qav QaF Qpi Qbc QbN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q5e QcE Qf2 QaY.
Import Q3T QaP Qac QmM Qd3.
Import QrJ Q94 Qak QY Qkr Qqq QaL QfB QQ Qae Qbs Qaa Qad QaF Qat.
Import Q23 Qe4 Qam QJ Qaf.
Import list.
Import QaNi QdS Q8d.
Import QaOA.
Import Qbd.
Import QcrU QbXc.
Lemma YjNx {F}(s t:state 64 F)l data hp count cap frame idx val ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->Ya s(strlit "l")l ->
w2n l+24<=w2n data ->w2n l+24<=w2n hp ->YAE s l data hp count cap 16 frame ->Ya s(strlit "idx")idx ->Ya s(strlit "new_nonce")val ->
evaluate(Ya6C,s)=(Some(panSem.Return ret),t) ->
let base:=if count<?cap then data else hp in let slots:=if count<?cap then cap else cap*2 in
w2n l+24<=w2n base /\forall later:word 64,w2n hp<=w2n later ->YAE t l base later(count+1)slots 16 frame.
Proof.
intros M H High L BelowD BelowH Layout Id Value Run;cbn zeta.
destruct(YeE _ _ _ _ _ _ _ _ _ _(reached_root Ya6C s)Run)as(vs & b & ls & rt & slot & z & last & Args & Look & Enter & Get & Post & Tail & End & _).
assert(Fn:FLOOKUP Yi(strlit "lst_push")=Some([(strlit "l",One);(strlit "esz",One)],(Yh guestFn_lst_push,One)))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP loc eval]in Args;rewrite L in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?en)=_=>set(entry:=en)in * end.
destruct(YgI3 entry z l data hp count cap 16 frame slot M H High eq_refl eq_refl Layout Get)as(-> & After).
set(base:=if count<?cap then data else hp)in *;set(slots:=if count<?cap then cap else cap*2)in *.
set(ptr:=(base+n2w count*n2w 16)%w)in *.
assert(Below:w2n l+24<=w2n base)by(unfold base;destruct(count<?cap);assumption).
destruct(YaB(Store(loc "e")(loc "idx"))_ _ _ _ eq_refl Tail)as(u & Put & Next).
lazymatch type of Put with evaluate(_,?st)=_=>set(writer:=st)in * end.
assert(S:Ya writer(strlit "e")ptr)by(apply YaS).
assert(Ix:Ya writer(strlit "idx")idx)by(unfold writer,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Id).
assert(Nv:Ya writer(strlit "new_nonce")val)by(unfold writer,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Value).
destruct(YbE writer u(loc "e")(loc "idx")ptr idx S Ix Put)as(_ & _ & Cells).
pose proof(proj1(Ybi _ _ _ _ Put))as LU.
assert(Su:Ya u(strlit "e")ptr)by(unfold Ya;rewrite LU;exact S).
assert(Vu:Ya u(strlit "new_nonce")val)by(unfold Ya;rewrite LU;exact Nv).
destruct(YcM _ _ _ _ _ _ Next)as(v & PutN & Exit);pose proof(return_state _ _ _ _ Exit)as ->.
destruct(YbE u v _(loc "new_nonce")_ _(Ybc u _ _(n2w 8)Su)Vu PutN)as(_ & _ & CellsN).
split;[exact Below|intros later HighLater].
destruct(After later HighLater)as(Words & Max & Capacity & Width & Span & Rest).
assert(Addr:w2n ptr=w2n base+count*16)by(unfold ptr;rewrite word_mul_n2w;apply Yq;pose proof(w2n_lt Yy);lia).
assert(Header:forall off,off<=16 ->Yj t l off=Yj z l off).
{ intros off Bound;unfold Yj;rewrite(f_equal(fun x=>memory x(l+n2w off)%w)End:memory t _=memory v _),CellsN,Cells;[reflexivity| |];
intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(pose proof(w2n_lt Yy);lia);lia. }
split;[|exact(conj Max(conj Capacity(conj Width(conj Span Rest))))];unfold YfF;rewrite !Header by lia;exact Words.
Qed.
End Qchq.

Module Qchr.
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
Import QN QT QU Qc2 QfZ QZ QaJ QaX QaB Qav QaF Qpi Qbc QbN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q5e QcE Qf2 QaY.
Import Q3T QaP Qac QmM Qd3.
Import QrJ Q94 Qak QY Qkr Qqq QaL QfB QQ Qae Qbs Qaa Qad QaF Qat.
Import Q23 Qe4 Qam QJ Qaf.
Import list.
Import QaNi QdS Q8d.
Import QaOA.
Import Qbd.
Import QcrU QbXc.
Import QM6 Qb2B Qah QbNH.
Lemma YjNw {F}(s t:state 64 F)l data hp count cap frame ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->Ya s(strlit "l")l ->
YAE s l data hp count cap 16 frame ->evaluate(Ya6C,s)=(Some(panSem.Return ret),t) ->
Yo t(pushed_end hp count cap 16) /\w2n hp+(if count<?cap then 0 else 16*cap*2)<=w2n(pushed_end hp count cap 16)<=w2n Yy.
Proof.
intros M H High L((D & Nn & K) & Count & Cap & Width & Span & Apart)Run.
destruct(YeE _ _ _ _ _ _ _ _ _ _(reached_root Ya6C s)Run)as(vs & b & ls & rt & slot & z & last & Args & Look & Enter & Get & Post & Tail & End & _).
assert(Fn:FLOOKUP Yi(strlit "lst_push")=Some([(strlit "l",One);(strlit "esz",One)],(Yh guestFn_lst_push,One)))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP loc eval]in Args;rewrite L in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(Fit:cap<dimword 64 /\16*cap*2<dimword 64)by(change(w2n Yy)with 2952790016 in Span;change(dimword 64)with 18446744073709551616;lia).
destruct(YbiO entry z l hp count cap 16 slot M H High(proj1 Fit)Count(proj2 Fit)eq_refl eq_refl Nn K Get)as(Ptr & Room).
split;[|exact Room];change(Yo(Yl t)(pushed_end hp count cap 16));rewrite End;change(Yo last(pushed_end hp count cap 16)).
lazymatch type of Tail with evaluate(?p,?en)=_=>unfold Yo;rewrite(Yao _ _ growth_copy_heap_closed(p,en) (proj1(YP _ _ _ _ Get M))eq_refl _ _ Tail);exact Ptr end.
Qed.
End Qchr.

Module QcW5.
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
Import QN QT QU Qc2 QfZ QZ QaJ QaX QaB Qav QaF Qpi Qbc QbN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q5e QcE Qf2 QaY.
Import Q3T QaP Qac QmM Qd3.
Import QrJ Q94 Qak QY Qkr Qqq QaL QfB QQ Qae Qbs Qaa Qad QaF Qat.
Import Q23 Qe4 Qam QJ Qaf.
Import list.
Import QaNi QdS Q8d.
Import QaOA.
Import Qbd.
Import Qb9f QbXc Qab Q21 Qak QY QPi QcJ QdB QaP Qac.
Import Qchq Q9d.
Import QmA QbSp Qchr Qb2B QbNH Qah QzI.
Import Qagt Q7m.
Import Qak8 QagK Qak9.
Import Qxe Qc4 QaiO.
Theorem YhWC {F}(s t:state 64 F)hp segments records zones ad peer j l idx val ret:
account_list_catalog s hp segments records zones ->(forall b len,segments b len ->w2n b+len<=w2n hp) ->
records ad ->records peer ->(ad<>peer \/NonceList<>j) ->Yj s ad 24=Word l ->
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->Ya s(strlit "l")l ->Ya s(strlit "idx")idx ->Ya s(strlit "new_nonce")val ->
evaluate(YawW,s)=(Some(panSem.Return ret),t) ->
YJv t(zones peer j)peer(Yvm j)(Ywv j).
Proof.
intros Cat Bounds A Reg Dist Slot M H High L Id Value Run.
destruct(YegG s hp segments records zones ad peer NonceList j l Cat Bounds A Reg Dist Slot)as(data & count & cap & BeforeData & Layout).
set(frame:=Y4p(YcGv peer j(zones peer j))(memory s))in *.
change(YAE s l data hp count cap 16 frame)in Layout.
refine(Ycza s t(zones peer j)peer j _ _);[destruct Cat as[Lists Rows Cover SeparatedRanges Pairs Limit];exact(Lists peer Reg j)|].
intros a Owned;change(cells frame a)in Owned.
pose proof Layout as((D & Nn & K) & Size & Cap & Width & Span & Apart).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & u & Read & Tail & ->).
pose proof(Yaeb s l 8(n2w count)v L Nn Read)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(p & v & ReadP & Rest & ->).
assert(L1:Ya(set_var(strlit "n")(ValWord(n2w count))s)(strlit "l")l)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact L).
pose proof(Yaeb _ l 0 data p L1 D ReadP)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(i & z & ReadI & Final & ->);injection ReadI as <-.
lazymatch type of Final with evaluate(_,?st)=_=>set(scan:=st)in * end.
change(evaluate(Seq(While remove_guard nonce_step)Ya6C,scan)=(Some(panSem.Return ret),z))in Final.
assert(At:Ya scan(strlit "p")data /\Ya scan(strlit "i")(n2w 0) /\Ya scan(strlit "n")(n2w count) /\Ya scan(strlit "new_nonce")val /\Ya scan(strlit "idx")idx /\Ya scan(strlit "l")l).
{ unfold scan,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8. }
destruct At as(P & J & N & V & I & ListPtr).
rewrite evaluate_eqn in Final;cbn[evaluate_body]in Final;rewrite fix_clock_evaluate in Final.
destruct(evaluate(While remove_guard nonce_step,scan))as[[res|]q]eqn:R in Final.
- injection Final as -> ->.
exact(YcY3 data count val a ltac:(pose proof(w2n_lt Yy);lia)
ltac:(destruct(Apart a Owned)as(_ & Away & _);unfold QrJ.outside_bytes in *;unfold outside_bytes;lia)
0 scan z _ ltac:(lia)P J N V R(or_intror(ex_intro _ ret eq_refl))).
- pose proof(YdHT 0 scan q J R)as Same.
assert(Lq:Ya q(strlit "l")l /\Ya q(strlit "idx")idx /\Ya q(strlit "new_nonce")val).
{ repeat split;unfold Ya;lazymatch goal with |- FLOOKUP _ ?key=_=>rewrite(Ybl key(While remove_guard nonce_step)eq_refl _ _ _ R Logic.I);assumption end. }
destruct Lq as(Lq & Iq & Vq).
assert(Hq:Yo q hp)by(change(Yo(Yl q)hp);rewrite Same;exact H).
assert(Layq:YAE q l data hp count cap 16 frame)by(change(YAE(Yl q)l data hp count cap 16 frame);rewrite Same;exact Layout).
change(memory z a=memory s a);rewrite(YdHO q z l data hp count cap frame idx val ret(YP _ scan _ _ R M)Hq High Lq Layq Iq Vq Final a Owned).
change(memory(Yl q)a=memory s a);rewrite Same;reflexivity.
Qed.
End QcW5.

Module QcW6.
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
Import QN QT QU Qc2 QfZ QZ QaJ QaX QaB Qav QaF Qpi Qbc QbN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q5e QcE Qf2 QaY.
Import Q3T QaP Qac QmM Qd3.
Import QrJ Q94 Qak QY Qkr Qqq QaL QfB QQ Qae Qbs Qaa Qad QaF Qat.
Import Q23 Qe4 Qam QJ Qaf.
Import list.
Import QaNi QdS Q8d.
Import QaOA.
Import Qbd.
Import Qb9f QbXc Qab Q21 Qak QY QPi QcJ QdB QaP Qac.
Import Qchq Q9d.
Import QmA QbSp Qchr Qb2B QbNH Qah QzI.
Theorem YlTi {F}(s t:state 64 F)regions ad l hp idx val ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->Ya s(strlit "l")l ->Ya s(strlit "idx")idx ->Ya s(strlit "new_nonce")val ->
YJv s regions ad 24 16 ->Yj s ad 24=Word l ->(forall b len,regions b len ->w2n b+len<=w2n hp) ->
evaluate(YawW,s)=(Some(panSem.Return ret),t) ->
exists stop more,Yo t stop /\w2n hp<=w2n stop<=w2n Yy /\((more=regions /\stop=hp) \/(more=YoK regions hp stop /\w2n hp+24<=w2n stop)) /\
(forall b len,more b len ->w2n b+len<=w2n stop) /\Yj t ad 24=Word l /\YJv t more ad 24 16.
Proof.
intros M H High L Id Value Resident Cell Regions Run.
destruct(Yc5Z s regions ad 24 16 l hp Resident Cell ltac:(lia)Regions)as(data & count & cap & Order & BeforeData & Old & Head & Buf & Layout).
set(a:=(ad+n2w 24)%w)in *;set(frame:=Yij a(Word l))in *.
assert(BeforeHeap:w2n l+24<=w2n hp)by lia.
pose proof Layout as((D & Nn & K) & Size & Cap & Width & Span & Apart).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & u & Read & Tail & ->).
pose proof(Yaeb s l 8(n2w count)v L Nn Read)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(p & v & ReadP & Rest & ->).
assert(L1:Ya(set_var(strlit "n")(ValWord(n2w count))s)(strlit "l")l)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact L).
pose proof(Yaeb _ l 0 data p L1 D ReadP)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(i & z & ReadI & Final & ->);injection ReadI as <-.
lazymatch type of Final with evaluate(_,?st)=_=>set(scan:=st)in * end.
change(evaluate(Seq(While remove_guard nonce_step)Ya6C,scan)=(Some(panSem.Return ret),z))in Final.
assert(At:Ya scan(strlit "p")data /\Ya scan(strlit "i")(n2w 0) /\Ya scan(strlit "n")(n2w count) /\Ya scan(strlit "new_nonce")val /\Ya scan(strlit "idx")idx /\Ya scan(strlit "l")l).
{ unfold scan,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8. }
destruct At as(P & J & N & V & I & ListPtr).
rewrite evaluate_eqn in Final;cbn[evaluate_body]in Final;rewrite fix_clock_evaluate in Final.
destruct(evaluate(While remove_guard nonce_step,scan))as[[res|]q]eqn:R in Final.
- injection Final as -> ->.
assert(Header:forall off,off<=16 ->Yj z l off=Yj s l off).
{ intros off Bound;refine(YcY3 data count val(l+n2w off)%w ltac:(pose proof(w2n_lt Yy);lia)_ 0 scan z _ ltac:(lia)P J N V R(or_intror(ex_intro _ ret eq_refl))).
left;rewrite Yq by(pose proof(w2n_lt data);lia);lia. }
assert(Field:Yj z ad 24=Word l).
{ change(memory z a=Word l);rewrite(YcY3 data count val a ltac:(pose proof(w2n_lt Yy);lia)
ltac:(left;unfold a;rewrite Yq by(pose proof(w2n_lt l);lia);lia)0 scan z _ ltac:(lia)P J N V R(or_intror(ex_intro _ ret eq_refl)));exact Cell. }
assert(Ptr:Yo z hp)by(unfold Yo;rewrite(Yao _ _ growth_copy_heap_closed(While remove_guard nonce_step,scan) (proj1 M)eq_refl _ _ R);exact H).
exists hp,regions;split;[exact Ptr|split;[lia|split;[left;auto|split;[exact Regions|split;[exact Field|]]]]].
exists l,data,count,cap;split;[exact Field|split;[change(YfF z l data count cap);unfold YfF;rewrite !Header by lia;exact(proj1 Layout)|]].
exact(conj Size(conj Cap(conj Width(conj Order(conj BeforeData(conj Span(conj Head Buf))))))).
- pose proof(YdHT 0 scan q J R)as Same.
assert(Lq:Ya q(strlit "l")l /\Ya q(strlit "idx")idx /\Ya q(strlit "new_nonce")val).
{ repeat split;unfold Ya;lazymatch goal with |- FLOOKUP _ ?key=_=>rewrite(Ybl key(While remove_guard nonce_step)eq_refl _ _ _ R Logic.I);assumption end. }
destruct Lq as(Lq & Iq & Vq).
assert(Hq:Yo q hp)by(change(Yo(Yl q)hp);rewrite Same;exact H).
assert(Layq:YAE q l data hp count cap 16 frame)by(change(YAE(Yl q)l data hp count cap 16 frame);rewrite Same;exact Layout).
destruct(YjNx q z l data hp count cap frame idx val ret(YP _ scan _ _ R M)Hq High Lq BeforeData BeforeHeap Layq Iq Vq Final)as(Below & Post).
pose proof(YP _ scan _ _ R M)as Mq.
destruct(YjNw q z l data hp count cap frame ret Mq Hq High Lq Layq Final)as(Ptr & Room).
assert(Field:Yj z ad 24=Word l).
{ change(memory z a=Word l);rewrite(YdHO q z l data hp count cap frame idx val ret Mq Hq High Lq Layq Iq Vq Final a eq_refl).
change(memory(Yl q)a=Word l);rewrite Same;exact Cell. }
unfold pushed_end in *;destruct(count<?cap).
+ exists hp,regions;split;[exact Ptr|split;[lia|split;[left;auto|split;[exact Regions|split;[exact Field|]]]]].
destruct(Post hp(N.le_refl _))as(Words & NewCount & _);exists l,data,(count+1),cap;split;[exact Field|exact(conj Words(conj NewCount(conj Cap(conj Width(conj Order(conj Below(conj Span(conj Head Buf))))))))].
+ set(stop:=Yaa hp(n2w(16*cap*2)))in *;exists stop,(YoK regions hp stop);split;[exact Ptr|split;[lia|split;[right;split;[reflexivity|lia]|split]]].
* intros b len[S|(-> & ->)];[specialize(Regions b len S)|];lia.
* split;[exact Field|]. destruct(Post stop ltac:(lia))as(Words & NewCount & NewCap & _ & NewSpan & _).
exists l,hp,(count+1),(cap*2);split;[exact Field|split;[exact Words|split;[exact NewCount|split;[exact NewCap|split;[exact Width|split;[exact Order|split;[exact Below|split;[exact NewSpan|split]]]]]]]].
-- destruct Head as(b & len & Rb & Low & End);exists b,len;split;[left;exact Rb|auto].
-- exists hp,(w2n stop-w2n hp);split;[right;auto|lia].
Qed.
End QcW6.

Module Qdor.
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
Import QN QT QU Qc2 QfZ QZ QaJ QaX QaB Qav QaF Qpi Qbc QbN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q5e QcE Qf2 QaY.
Import Q3T QaP Qac QmM Qd3.
Import QrJ Q94 Qak QY Qkr Qqq QaL QfB QQ Qae Qbs Qaa Qad QaF Qat.
Import Q23 Qe4 Qam QJ Qaf.
Import list.
Import QaNi QdS Q8d.
Import QaOA.
Import Qbd.
Import Qb9f QbXc Qab Q21 Qak QY QPi QcJ QdB QaP Qac.
Import Qchq Q9d.
Import QmA QbSp Qchr Qb2B QbNH Qah QzI.
Import Qagt Q7m.
Import Qak8 QagK Qak9.
Import Qxe Qc4 QaiO.
Import QcW5 QamI Qal8 QcW6.
Import QgC.
Theorem YhWD {F}(s t:state 64 F)hp segments records zones ad l idx val ret:
account_list_catalog s hp segments records zones ->(forall b len,segments b len ->w2n b+len<=w2n hp) ->
records ad ->Yj s ad 24=Word l ->mapped s ->Yo s hp ->w2n hp<=w2n Yy ->
Ya s(strlit "l")l ->Ya s(strlit "idx")idx ->Ya s(strlit "new_nonce")val ->
evaluate(YawW,s)=(Some(panSem.Return ret),t) ->
exists stop more zones',Yo t stop /\w2n hp<=w2n stop<=w2n Yy /\(more=segments \/(more=YoK segments hp stop /\w2n hp+24<=w2n stop)) /\YoA hp segments records zones more records zones' /\account_list_catalog t stop more records zones'.
Proof.
intros Cat B A Slot M H High L I V Run.
pose proof Cat as[Lists Rows Cover Apart Pairs Limit].
destruct(YlTi s t(zones ad NonceList)ad l hp idx val ret M H High L I V(Lists ad A NonceList)Slot(fun b len Own=>Limit ad NonceList b len A Own)Run)
as(stop & updated & Ptr & Grow & Shape & Bounded & Slot' & Post).
destruct(YfAv s t hp stop segments records zones ad NonceList updated Cat A(proj1 Grow)B Shape Post
(fun peer j Reg Dist=>YhWC s t hp segments records zones ad peer j l idx val ret Cat B A Reg Dist Slot M H High L I V Run))
as(more & Same & Final).
exists stop,more,(Ya8h zones ad NonceList updated);split;[exact Ptr|split;[exact Grow|split;[exact Same|split;[|exact Final]]]].
split;[intros b len S;destruct Same as[->|(-> & _)];[exact S|left;exact S]|].
split;[auto|]. apply(YgQq hp stop records zones ad NonceList updated);destruct Shape as[(S & _)|(S & _)];auto.
Qed.
End Qdor.

Module QcW7.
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
Import QN QT QU Qc2 QfZ QZ QaJ QaX QaB Qav QaF Qpi Qbc QbN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q5e QcE Qf2 QaY.
Import Q3T QaP Qac QmM Qd3.
Import QrJ Q94 Qak QY Qkr Qqq QaL QfB QQ Qae Qbs Qaa Qad QaF Qat.
Import Q23 Qe4 Qam QJ Qaf.
Import list.
Import QaNi QdS Q8d.
Import QaOA.
Import Qbd.
Import Qb9f QbXc Qab Q21 Qak QY QPi QcJ QdB QaP Qac.
Import Qchq Q9d.
Import QmA QbSp Qchr Qb2B QbNH Qah QzI.
Import Qagt Q7m.
Import Qak8 QagK Qak9.
Import Qxe Qc4 QaiO.
Theorem Ygr8 {F}(s t:state 64 F)hp l idx val ret data count cap frame:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->Ya s(strlit "l")l ->Ya s(strlit "idx")idx ->Ya s(strlit "new_nonce")val ->
YAE s l data hp count cap 16 frame ->evaluate(YawW,s)=(Some(panSem.Return ret),t) ->
forall a,cells frame a ->memory t a=memory s a.
Proof.
intros M H High L Id Value Layout Run a Owned.
pose proof Layout as((D & Nn & K) & Size & Cap & Width & Span & Apart).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & u & Read & Tail & ->).
pose proof(Yaeb s l 8(n2w count)v L Nn Read)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(p & v & ReadP & Rest & ->).
assert(L1:Ya(set_var(strlit "n")(ValWord(n2w count))s)(strlit "l")l)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact L).
pose proof(Yaeb _ l 0 data p L1 D ReadP)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(i & z & ReadI & Final & ->);injection ReadI as <-.
lazymatch type of Final with evaluate(_,?st)=_=>set(scan:=st)in * end.
change(evaluate(Seq(While remove_guard nonce_step)Ya6C,scan)=(Some(panSem.Return ret),z))in Final.
assert(At:Ya scan(strlit "p")data /\Ya scan(strlit "i")(n2w 0) /\Ya scan(strlit "n")(n2w count) /\Ya scan(strlit "new_nonce")val /\Ya scan(strlit "idx")idx /\Ya scan(strlit "l")l).
{ unfold scan,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8. }
destruct At as(P & J & N & V & I & ListPtr).
rewrite evaluate_eqn in Final;cbn[evaluate_body]in Final;rewrite fix_clock_evaluate in Final.
destruct(evaluate(While remove_guard nonce_step,scan))as[[res|]q]eqn:R in Final.
- injection Final as -> ->.
exact(YcY3 data count val a ltac:(pose proof(w2n_lt Yy);lia)
ltac:(destruct(Apart a Owned)as(_ & Away & _);unfold QrJ.outside_bytes in *;unfold outside_bytes;lia)
0 scan z _ ltac:(lia)P J N V R(or_intror(ex_intro _ ret eq_refl))).
- pose proof(YdHT 0 scan q J R)as Same.
assert(Lq:Ya q(strlit "l")l /\Ya q(strlit "idx")idx /\Ya q(strlit "new_nonce")val).
{ repeat split;unfold Ya;lazymatch goal with |- FLOOKUP _ ?key=_=>rewrite(Ybl key(While remove_guard nonce_step)eq_refl _ _ _ R Logic.I);assumption end. }
destruct Lq as(Lq & Iq & Vq).
assert(Hq:Yo q hp)by(change(Yo(Yl q)hp);rewrite Same;exact H).
assert(Layq:YAE q l data hp count cap 16 frame)by(change(YAE(Yl q)l data hp count cap 16 frame);rewrite Same;exact Layout).
change(memory z a=memory s a);rewrite(YdHO q z l data hp count cap frame idx val ret(YP _ scan _ _ R M)Hq High Lq Layq Iq Vq Final a Owned).
change(memory(Yl q)a=memory s a);rewrite Same;reflexivity.
Qed.
End QcW7.

Module QanW.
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
Import QN QT QU Qc2 QfZ QZ QaJ QaX QaB Qav QaF Qpi Qbc QbN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q5e QcE Qf2 QaY.
Import Q3T QaP Qac QmM Qd3.
Import QrJ Q94 Qak QY Qkr Qqq QaL QfB QQ Qae Qbs Qaa Qad QaF Qat.
Import Q23 Qe4 Qam QJ Qaf.
Import list.
Import QaNi QdS Q8d.
Import QaOA.
Import Qbd.
Import Qb9f QbXc Qab Q21 Qak QY QPi QcJ QdB QaP Qac.
Import Qchq Q9d.
Import QmA QbSp Qchr Qb2B QbNH Qah QzI.
Import Qagt Q7m.
Import Qak8 QagK Qak9.
Import Qxe Qc4 QaiO.
Import QcW5 QamI Qal8 QcW6.
Import Qdor QcEK QcW7 Qav7 Qx1.
Import QgC.
Theorem YiuS {F}(s t:state 64 F)hp segments records zones tab ad l idx val ret:
Ym3 s hp tab 20 24 segments(fun _ p=>records p) ->
account_list_catalog s hp segments records zones ->(forall b len,segments b len ->w2n b+len<=w2n hp) ->
records ad ->Yj s ad 24=Word l ->mapped s ->Yo s hp ->w2n hp<=w2n Yy ->
Ya s(strlit "l")l ->Ya s(strlit "idx")idx ->Ya s(strlit "new_nonce")val ->
evaluate(YawW,s)=(Some(panSem.Return ret),t) ->
exists stop more zones',Yo t stop /\w2n hp<=w2n stop<=w2n Yy /\(more=segments \/(more=YoK segments hp stop /\w2n hp+24<=w2n stop)) /\YoA hp segments records zones more records zones' /\Ym3 t stop tab 20 24 more(fun _ p=>records p) /\account_list_catalog t stop more records zones'.
Proof.
intros Index Cat B A Slot M H High L I V Run.
destruct(YhWD s t hp segments records zones ad l idx val ret Cat B A Slot M H High L I V Run)as(stop & more & new & Ptr & Grow & Shape & Progress & Final).
destruct(Yegu s hp segments records zones ad NonceList l Cat A Slot)as(data & n & cap & Before & Layout).
pose proof(Ygr8 s t hp l idx val ret data n cap _ M H High L I V Layout Run)as Keep.
exists stop,more,new;split;[exact Ptr|split;[exact Grow|split;[exact Shape|split;[exact Progress|split;[|exact Final]]]]].
eapply(Ydn4 s t hp stop tab 20 24 3 segments more records Index(proj1 Grow));[rewrite(proj2 M);exact(proj2(YP _ _ _ _ Run M))|exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))|reflexivity|left;left;reflexivity|destruct Shape as[S|(S & _)];auto|exact Keep].
Qed.
End QanW.

Module Qang.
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
Import QN QT QU Qak QY QaX QaF QaJ Qkr Qa7 QiG.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qqq QIJ Qat QQ Qad Qae QfZ Qbc QnG QZ Qav QaC.
Import QNn QaB.
Import QSp.
Import QSB QaL QfB.
Import QrJ QwR.
Import QQq QrA Qg0.
Import QDS QaF Qak QY.
Import Qti QO7 QJ Qbs Qac.
Import alignment.
Import Parameters.
Import Qg7 QaO QbI Qco QaI QfZ QZ.
Import QRU Qde.
Import QRf QPj QS5.

Import QacZ Qs5.
Import QkA QxM QUT Qaa Qr1 Qew Qah.
Local Opaque guestAst.
Import Qx1 QPj QO7 Qaq.
Import QzI QXW.
Import Qnd Q2m Q9d.
Import QmA Qxe.
Import QaiO Q2K.
Import Qc4.
Import Qagt Q7m.
Import Qak8 QagK Qak9.
Import Qane QamI Qal8 Qanf.
Import QanC QanU QanV QanW QxM Qew Qah.
Lemma YdRx {F}(s t:state 64 F)hp(stop:word 64)tab segments more records oldzones newzones:
YcF s hp tab segments records oldzones ->Yo t stop ->88<=w2n hp ->w2n hp<=w2n stop ->
(more=segments \/(more=YoK segments hp stop /\w2n hp+24<=w2n stop)) ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
Ym3 t stop tab 20 24 more(fun _ p=>records p) ->account_list_catalog t stop more records newzones ->
YcF t stop tab more records newzones.
Proof.
intros(_ & Name & Floor & Bounds & _ & _)H Lower G Shape Tab Index Cat;split;[exact H|split;[rewrite Tab;exact Name|split;[exact Floor|split;[|auto]]]].
intros b len Seg;destruct Shape as[->|(-> & Room)];[specialize(Bounds b len Seg);lia|].
destruct Seg as[S|(-> & ->)];[specialize(Bounds b len S);lia|].
lia.
Qed.
End Qang.

Module QcEL.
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
Import QN QT QU Qak QY QaX QaF QaJ Qkr Qa7 QiG.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qqq QIJ Qat QQ Qad Qae QfZ Qbc QnG QZ Qav QaC.
Import QNn QaB.
Import QSp.
Import QSB QaL QfB.
Import QrJ QwR.
Import QQq QrA Qg0.
Import QDS QaF Qak QY.
Import Qti QO7 QJ Qbs Qac.
Import alignment.
Import Parameters.
Import Qg7 QaO QbI Qco QaI QfZ QZ.
Import QRU Qde.
Import QRf QPj QS5.

Import QacZ Qs5.
Import QkA QxM QUT Qaa Qr1 Qew Qah.
Local Opaque guestAst.
Import Qab QzI QaWJ QaVZ QG QbT Qaq.
Import QmA.
Import Qxe Qc4 Qagt Qa4a Qx1 Qnd.
Import QgC.
Theorem YiJ4 {F}(start s t:state 64 F)ad tab1 accounts rv segments records zones:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Y3h s ->
Yo s tab1 ->sourceBase<=w2n tab1 ->w2n tab1<=w2n Yy ->aligned 3 tab1 ->Ya s(strlit "ad")ad ->
96<=w2n ad ->w2n ad+40<=w2n tab1 ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord accounts) ->sourceBase<=w2n accounts ->
Ym3 s ad accounts 20 24 segments(fun _ p=>records p) ->account_list_catalog s ad segments records zones ->
(forall b len,segments b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n ad) ->
(forall caller key,reached Y3h s YVS caller ->Ya caller(strlit "addr")key ->
w2n key+20<=dimword 64 /\forall a,Yct key 20 a ->exists b len,segments b len /\YA b len a) ->
evaluate(Y3h,s)=(Some(panSem.Return rv),t) ->
rv=ValWord ad /\exists end_fields hp fresh,Yo t hp /\aligned 3 hp /\w2n ad+40<=w2n end_fields /\w2n end_fields<=w2n hp<=w2n Yy /\
Ym3 t hp accounts 20 24(YoK segments ad end_fields) (fun _ p=>Y69 records ad p) /\account_list_catalog t hp(YoK segments ad end_fields)(Y69 records ad)(Yazz zones ad fresh) /\(forall k b len,fresh k b len ->w2n ad<=w2n b) /\Y43 s t segments.
Proof.
intros M Base Enter H Low High Al A Older Old Tab Floor In Catalog Bounds Query Run.
pose proof(path_mapped _ _ _ _ M Enter)as Ms.
destruct(YeqV s t ad tab1 rv Ms H Low High Al A Old Run)
as(caller & fin & tab2 & l1 & l2 & l3 & d1 & d2 & d3 & stop & At & Publish & Exit & Mc & AdC & Hc & S1 & S2 & L1 & D1 & L2 & D2 & L3 & D3 & Before & New).
destruct(YeUb caller fin rv(proj1 Mc)Publish)as(tab & key & Table & Key).
destruct accounts_key_preserved as(Entries & Good).
assert(Tc:FLOOKUP(globals caller)(strlit "bal_accounts")=Some(ValWord accounts))by(rewrite(proj2(Yam _ _ Entries _ _ _ _(proj1 Ms)Good At));exact Tab).
rewrite Tc in Table;injection Table as <-.
assert(Dom:memaddrs caller=memaddrs s)by(rewrite(proj2 Ms);exact(proj2 Mc)).
pose proof(Yesi s caller ad stop accounts 20 24 3 segments(fun _ p=>records p)In ltac:(lia)Dom(reached_byte_order _ _ _ _ At)eq_refl(or_introl(or_introl eq_refl)) (fun b len Own=>proj2(proj2(Bounds b len Own)))Before)as Index.
pose proof(Yf1L caller(n2w 0)ad tab1 tab2 l1 l2 l3 d1 d2 d3 stop(New(n2w 0)ltac:(right;change(w2n(n2w 0:word 64))with 0;lia))ltac:(lia)L1 D1 L2 D2 L3(proj1 D3))as(Lists & Range & Apart).
assert(OldLists:account_list_catalog caller ad segments records zones).
{ refine(YaF2 s caller ad ad segments segments records zones Catalog ltac:(lia) (fun b len Own=>proj2(proj2(Bounds b len Own))) (fun _ _ S=>S)_).
intros b len x Own Cell;apply Before;unfold YA in Cell;specialize(Bounds b len Own);lia. }
pose proof(YfAj caller ad stop segments records zones _ OldLists(fun b len Own=>proj2(proj2(Bounds b len Own)))ltac:(lia)Lists Range Apart)as Added.
assert(Wider:Ym3 caller stop accounts 20 24(YoK segments ad stop)(fun _ p=>Y69 records ad p)).
{ destruct Index as[E|(Layout & Values)];[left;exact E|right;split;[exact Layout|]].
refine(YbRF caller accounts _ _ _ _ Values);intros p Known u Same;right;exact(Known u Same). }
destruct(Query caller key At Key)as(Fit & Covered).
assert(Space:forall b len,YoK segments ad stop b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n stop).
{ intros b len[B|(-> & ->)];[specialize(Bounds b len B)|];lia. }
destruct(YeT3 caller fin ad stop accounts key rv(fun _ p=>Y69 records ad p) (YoK segments ad stop)Mc Hc
(Yd7I start caller stop M Base(Yn _ _ _ _ _ _ Enter At)Hc) (proj2 D3)Floor AdC Tc Key Wider ltac:(intros;left;reflexivity)Space
ltac:(intros a W;destruct(Covered a W)as(b & len & B & Cell);exists b,len;split;[left;exact B|exact Cell])Fit Publish)
as(Result & hp & Ptr & Align & Room & Next & Values & Resident & Kept).
assert(Final:Y43 caller t(YoK segments ad stop)).
{ intros b len x Own Cell;change(memory(Yl t)x=memory caller x);rewrite Exit;exact(Kept b len x Own Cell). }
split;[exact Result|exists stop,hp,(YeAm l1 l2 l3 d1 d2 d3);split;[change(Yo(Yl t)hp);rewrite Exit;exact Ptr|split;[exact Align|split;[lia|split;[exact Room|]]]]].
split;[change(Ym3(Yl t)hp accounts 20 24(YoK segments ad stop)(fun _ p=>Y69 records ad p));rewrite Exit;exact Next|split].
- eapply YaF2;[exact Added|lia|intros b len Own;exact(proj2(proj2(Space b len Own)))|auto|exact Final].
- split;[intros k b len R;specialize(Range k b len R);lia|]. intros b len a OldSeg Cell;rewrite(Final b len a(or_introl OldSeg)Cell);apply Before;specialize(Bounds b len OldSeg);unfold YA in Cell;lia.
Qed.
End QcEL.

Module Qa8e.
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
Import QN QT QU Qak QY QaX QaF QaJ Qkr Qa7 QiG.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qqq QIJ Qat QQ Qad Qae QfZ Qbc QnG QZ Qav QaC.
Import QNn QaB.
Import QSp.
Import QSB QaL QfB.
Import QrJ QwR.
Import QQq QrA Qg0.
Import QDS QaF Qak QY.
Import Qti QO7 QJ Qbs Qac.
Import alignment.
Import Parameters.
Import Qg7 QaO QbI Qco QaI QfZ QZ.
Import QRU Qde.
Import QRf QPj QS5.

Import QacZ Qs5.
Import QkA QxM QUT Qaa Qr1 Qew Qah.
Local Opaque guestAst.
Import QzI QaWJ Qx1 QaVZ QG QbT Qaq.
Import Qab QaZU QaZV.
Import QgC.
Lemma builder_index_transport {F}(s t:state 64 F)hp tab size stride segments owns:
memory t=memory s ->memaddrs t=memaddrs s ->be t=be s ->Ym3 s hp tab size stride segments owns ->Ym3 t hp tab size stride segments owns.
Proof. destruct s,t;cbn[panSem.memory panSem.memaddrs panSem.be];intros Mem Dom Endian;subst;exact(fun I=>I). Qed.
Import QcEJ QmA.
Import Qxe Qc4 Qa4a Qagt QcEL.
Theorem YhAQ {F}(start s t:state 64 F)ad accounts key rv segments records zones:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YUw s ->
Yo s ad ->sourceBase<=w2n ad<=w2n Yy ->96<=w2n ad ->
FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord accounts) ->sourceBase<=w2n accounts ->Ya s(strlit "addr")key ->
Ym3 s ad accounts 20 24 segments(fun _ p=>records p) ->account_list_catalog s ad segments records zones ->
(forall b len,segments b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n ad) ->
(forall a,Yct key 20 a ->exists b len,segments b len /\YA b len a) ->w2n key+20<=dimword 64 ->
evaluate(YUw,s)=(Some(panSem.Return rv),t) ->
rv=ValWord ad /\exists end_fields hp fresh,Yo t hp /\aligned 3 hp /\w2n ad+40<=w2n end_fields /\w2n end_fields<=w2n hp<=w2n Yy /\
Ym3 t hp accounts 20 24(YoK segments ad end_fields) (fun _ p=>Y69 records ad p) /\account_list_catalog t hp(YoK segments ad end_fields)(Y69 records ad)(Yazz zones ad fresh) /\(forall k b len,fresh k b len ->w2n ad<=w2n b) /\Y43 s t segments.
Proof.
intros M B Enter H(Low & High)Older Tab Base Key In Catalog Bounds Query Fit Run.
pose proof(path_mapped _ _ _ _ M Enter)as Ms.
destruct(Yd7l s t ad accounts key rv Ms H Low High Tab Key Run)
as(entry & fin & tab1 & At & Fill & Exit & Me & He & (Lo & Hi) & Al & Ad & Old & G & Ke & Mem & Dom & Endian).
assert(EntryCatalog:account_list_catalog entry ad segments records zones).
{ eapply YaF2;[exact Catalog|lia|intros b len Own;exact(proj2(proj2(Bounds b len Own)))|auto|intros b len x Own Cell;rewrite Mem;reflexivity]. }
destruct(YiJ4 start entry fin ad tab1 accounts rv segments records zones M B(Yn _ _ _ _ _ _ Enter At)He Lo Hi Al Ad Older Old G Base
(builder_index_transport s entry ad accounts 20 24 segments(fun _ p=>records p)Mem Dom Endian In)EntryCatalog Bounds
ltac:(intros caller k Here K;unfold Ya in K,Ke;rewrite(Yd7H F entry caller(proj1 Me)Here),Ke in K;injection K as <-;exact(conj Fit Query))Fill)
as(Result & end_fields & hp & fresh & Ptr & Align & Size & Room & Next & Lists & NewRange & Kept).
split;[exact Result|exists end_fields,hp,fresh;split;[change(Yo(Yl t)hp);rewrite Exit;exact Ptr|split;[exact Align|split;[exact Size|split;[exact Room|]]]]].
split;[change(Ym3(Yl t)hp accounts 20 24(YoK segments ad end_fields)(fun _ p=>Y69 records ad p));rewrite Exit;exact Next|split].
- eapply YaF2;[exact Lists|lia| |auto|].
+ intros b len[S|(-> & ->)];[specialize(Bounds b len S)|];lia.
+ intros b len x S C;change(memory(Yl t)x=memory fin x);rewrite Exit;reflexivity.
- split;[exact NewRange|]. intros b len a OldSeg Cell;change(memory(Yl t)a=memory s a);rewrite Exit;change(memory fin a=memory s a);rewrite(Kept b len a OldSeg Cell),Mem;reflexivity.
Qed.
End Qa8e.

Module QbaN.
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
Import QN QT QU Qak QY QaX QaF QaJ Qkr Qa7 QiG.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qqq QIJ Qat QQ Qad Qae QfZ Qbc QnG QZ Qav QaC.
Import QNn QaB.
Import QSp.
Import QSB QaL QfB.
Import QrJ QwR.
Import QQq QrA Qg0.
Import QDS QaF Qak QY.
Import Qti QO7 QJ Qbs Qac.
Import alignment.
Import Parameters.
Import Qg7 QaO QbI Qco QaI QfZ QZ.
Import QRU Qde.
Import QRf QPj QS5.

Import QacZ Qs5.
Import QkA QxM QUT Qaa Qr1 Qew Qah.
Local Opaque guestAst.
Import QzI QaWJ Qx1 QaVZ QG QbT Qaq.
Import Qab QaZU QaZV.
Import Qak7 Qa39 QmA QaZW QajD Qiz.
Import Qc4 Qa4a Qagt Qa8e.
Import QgC.
Lemma catalog_same_frame {F}(s t:state 64 F)(hp:word 64)(segments:word 64->N->Prop)records zones:
Yl t=Yl s ->(forall b len,segments b len ->w2n b+len<=w2n hp) ->account_list_catalog s hp segments records zones ->account_list_catalog t hp segments records zones.
Proof. intros E Bounds Old;eapply YaF2;[exact Old|lia|exact Bounds|auto|intros b len x S C;change(memory(Yl t)x=memory s x);rewrite E;reflexivity]. Qed.
Theorem YiBF {F}(start s t:state 64 F)hp accounts key ptr segments records zones:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_bal_ensure_account)s ->
Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->96<=w2n hp ->
FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord accounts) ->Ya s(strlit "addr")key ->
Ym3 s hp accounts 20 24 segments(fun _ p=>records p) ->account_list_catalog s hp segments records zones ->
(forall b len,segments b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
(forall a,Yct key 20 a ->exists b len,segments b len /\YA b len a) ->w2n key+20<=dimword 64 ->
evaluate(Yh guestFn_bal_ensure_account,s)=(Some(panSem.Return(ValWord ptr)),t) ->
exists next more records' zones',Yo t next /\aligned 3 next /\w2n hp<=w2n next<=w2n Yy /\
(forall b len,segments b len ->more b len) /\(forall b len,more b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n next) /\
Ym3 t next accounts 20 24 more(fun _ p=>records' p) /\account_list_catalog t next more records' zones' /\records' ptr /\YoA hp segments records zones more records' zones' /\Y43 s t segments.
Proof.
intros M B Enter H Al High Older Table Key In Catalog Bounds Query Fit Run.
pose proof(path_mapped _ _ _ _ M Enter)as Ms.
destruct(YbbZ s hp accounts 20 24 segments(fun _ p=>records p)In)as(Layout & Values).
pose proof(Yd1j s hp accounts 20 24 Ms Layout)as Base.
pose proof(YbU9 s accounts hp Ms Layout)as Low.
destruct(YcGw s t accounts key ptr records Ms Table Key Values Run)as[(Member & Fr)|(entry & fin & At & Tail & Pre & K & Exit)].
- exists hp,segments,records,zones;split;[change(Yo(Yl t)hp);rewrite Fr;exact H|split;[exact Al|split;[lia|split;[auto|split;[exact Bounds|]]]]].
split;[change(Ym3(Yl t)hp accounts 20 24 segments(fun _ p=>records p));rewrite Fr;exact In|split].
+ eapply catalog_same_frame;[exact Fr|intros b len S;exact(proj2(proj2(Bounds b len S)))|exact Catalog].
+ split;[exact Member|split;[apply Y0Z|]];intros b len a Seg Cell;change(memory(Yl t)a=memory s a);rewrite Fr;reflexivity.
- assert(He:Yo entry hp)by(change(Yo(Yl entry)hp);rewrite Pre;exact H).
assert(Te:FLOOKUP(globals entry)(strlit "bal_accounts")=Some(ValWord accounts))by(change(FLOOKUP(globals(Yl entry))(strlit "bal_accounts")=Some(ValWord accounts));rewrite Pre;exact Table).
assert(Ie:Ym3 entry hp accounts 20 24 segments(fun _ p=>records p))by(change(Ym3(Yl entry)hp accounts 20 24 segments(fun _ p=>records p));rewrite Pre;exact In).
assert(Ce:account_list_catalog entry hp segments records zones)by(eapply catalog_same_frame;[exact Pre|intros b len S;exact(proj2(proj2(Bounds b len S)))|exact Catalog]).
destruct(YhAQ start entry fin hp accounts key(ValWord ptr)segments records zones M B(Yn _ _ _ _ _ _ Enter At)He(conj Low High)Older Te Base K Ie Ce Bounds Query Fit Tail)
as(Result & end_fields & next & fresh & Ptr & Align & Size & Room & Next & Rows & NewRange & Kept).
injection Result as Eq;subst ptr.
exists next,(YoK segments hp end_fields),(Y69 records hp),(Yazz zones hp fresh);split;[change(Yo(Yl t)next);rewrite Exit;exact Ptr|split;[exact Align|split;[lia|split;[intros;left;assumption|split]]]].
+ intros b len[Old|(-> & ->)];[specialize(Bounds b len Old)|];lia.
+ split;[change(Ym3(Yl t)next accounts 20 24(YoK segments hp end_fields)(fun _ p=>Y69 records hp p));rewrite Exit;exact Next|split].
* eapply catalog_same_frame;[exact Exit|intros b len[S|(-> & ->)];[specialize(Bounds b len S)|];lia|exact Rows].
* split;[left;reflexivity|split;[split;[intros;left;assumption|split;[intros p[->|R];[right;lia|left;exact R]|apply YgQp;exact NewRange]]|]];intros b len a Seg Cell;change(memory(Yl t)a=memory s a);rewrite Exit;change(memory fin a=memory s a);rewrite(Kept b len a Seg Cell);change(memory(Yl entry)a=memory s a);rewrite Pre;reflexivity.
Qed.
End QbaN.

Module QjG.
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
Import QN QT QU Qak QY QaX QaF QaJ Qkr Qa7 QiG.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qqq QIJ Qat QQ Qad Qae QfZ Qbc QnG QZ Qav QaC.
Import QNn QaB.
Import QSp.
Import QSB QaL QfB.
Import QrJ QwR.
Import QQq QrA Qg0.
Import QDS QaF Qak QY.
Import Qti QO7 QJ Qbs Qac.
Import alignment.
Import Parameters.
Import Qg7 QaO QbI Qco QaI QfZ QZ.
Import QRU Qde.
Import QRf QPj QS5.

Import QacZ Qs5.
Import QkA QxM QUT Qaa Qr1 Qew Qah.
Local Opaque guestAst.
Import Qx1 QPj QO7 Qaq.
Import QzI QXW.
Import Qnd Q2m Q9d.
Import QmA Qxe.
Import QaiO Q2K.
Import Qc4.
Import Qagt Q7m.
Import Qak8 QagK Qak9.
Import Qane QamI Qal8 Qanf.
Import QanC QanU QanV QanW QxM Qew Qah.
Import Qang Qak7 QamV Qr1 QajD.
Import QgC.
Lemma Ydl5 {F}(s:state 64 F)hp tab segments records zones:
mapped s ->YcF s hp tab segments records zones ->88<=w2n hp.
Proof.
intros M(_ & _ & _ & _ & Index & _);destruct(YbbZ s hp tab 20 24 segments(fun _ p=>records p)Index)as(Layout & _).
pose proof(YbU9 s tab hp M Layout)as Low;unfold sourceBase in Low;lia.
Qed.
Theorem Yegw {F}kind(s t:state 64 F)hp tab segments records zones ad k l idx rv:
YcF s hp tab segments records zones ->records ad ->Yj s ad(Yvm k)=Word l ->Yatv kind=Ywv k ->
mapped s ->w2n hp<=w2n Yy ->eval s(Yala kind)=Some(ValWord l) ->Ya s(strlit "idx")idx ->row_values kind s ->
evaluate(Y17 kind,s)=(Some(panSem.Return rv),t) ->
exists stop more zones',w2n hp<=w2n stop<=w2n Yy /\YoA hp segments records zones more records zones' /\YcF t stop tab more records zones'.
Proof.
intros Dir A Slot W M Hi Arg Id V Run;pose proof Dir as(H & Name & Floor & Bounds & Index & Cat).
destruct(YiuW kind s t hp segments records zones tab ad k l idx rv Index Cat(fun b len Own=>proj2(proj2(Bounds b len Own)))A Slot W M H Hi Arg Id V Run)as(stop & more & new & Ptr & Grow & Shape & Progress & Next & Lists).
exists stop,more,new;split;[exact Grow|split;[exact Progress|]].
refine(YdRx s t hp stop tab segments more records zones new Dir Ptr(Ydl5 s hp tab segments records zones M Dir)(proj1 Grow)Shape _ Next Lists).
exact(Yao _ _(proj1 accounts_key_preserved) (Y17 kind,s) (proj1 M)ltac:(destruct kind;vm_compute;reflexivity)_ _ Run).
Qed.
Theorem Yegv {F}(s t:state 64 F)hp tab segments records zones ad l idx val rv:
YcF s hp tab segments records zones ->records ad ->Yj s ad 24=Word l ->mapped s ->w2n hp<=w2n Yy ->
Ya s(strlit "l")l ->Ya s(strlit "idx")idx ->Ya s(strlit "new_nonce")val ->
evaluate(YawW,s)=(Some(panSem.Return rv),t) ->
exists stop more zones',w2n hp<=w2n stop<=w2n Yy /\YoA hp segments records zones more records zones' /\YcF t stop tab more records zones'.
Proof.
intros Dir A Slot M Hi L I V Run;pose proof Dir as(H & Name & Floor & Bounds & Index & Cat).
destruct(YiuS s t hp segments records zones tab ad l idx val rv Index Cat(fun b len Own=>proj2(proj2(Bounds b len Own)))A Slot M H Hi L I V Run)as(stop & more & new & Ptr & Grow & Shape & Progress & Next & Lists).
exists stop,more,new;split;[exact Grow|split;[exact Progress|]].
refine(YdRx s t hp stop tab segments more records zones new Dir Ptr(Ydl5 s hp tab segments records zones M Dir)(proj1 Grow)Shape _ Next Lists).
exact(Yao _ _(proj1 accounts_key_preserved) (YawW,s) (proj1 M)eq_refl _ _ Run).
Qed.
Import QbaN QbNH.
Lemma Yty {F}(s t:state 64 F)hp tab segments records zones:
Yl t=Yl s ->YcF s hp tab segments records zones ->YcF t hp tab segments records zones.
Proof.
intros E(H & Name & Floor & B & Index & Lists);split;[change(Yo(Yl t)hp);rewrite E;exact H|split].
- change(FLOOKUP(globals(Yl t))(strlit "bal_accounts")=Some(ValWord tab));rewrite E;exact Name.
- split;[exact Floor|split;[exact B|split]].
+ change(Ym3(Yl t)hp tab 20 24 segments(fun _ p=>records p));rewrite E;exact Index.
+ exact(catalog_same_frame s t hp segments records zones E(fun b len Own=>proj2(proj2(B b len Own)))Lists).
Qed.
Theorem YhWg {F}(s t:state 64 F)hp tab segments records zones ad k l rv:
YcF s hp tab segments records zones ->records ad ->Yj s ad(Yvm k)=Word l ->
mapped s ->Ya s(strlit "l")l ->Ya s(strlit "esz")(n2w(Ywv k)) ->
evaluate(Yh guestFn_bal_list_remove_idx,s)=(Some(panSem.Return rv),t) ->
YcF t hp tab segments records zones.
Proof.
intros Dir A Slot M L W Run;pose proof Dir as(H & Name & Floor & B & Index & Cat).
destruct(YiuV s t hp segments records zones tab ad k l rv Index Cat(fun b len Own=>proj2(proj2(B b len Own)))A Slot M L W Run)as(Next & Lists).
split;[|split;[|exact(conj Floor(conj B(conj Next Lists)))]].
- unfold Yo;rewrite(Yao _ _ growth_copy_heap_closed(Yh guestFn_bal_list_remove_idx,s)(proj1 M)eq_refl _ _ Run);exact H.
- rewrite(Yao _ _(proj1 accounts_key_preserved)(Yh guestFn_bal_list_remove_idx,s)(proj1 M)eq_refl _ _ Run);exact Name.
Qed.
End QjG.

Module Qaxp.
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
Import QN QT QU Qak QY QaX QaF QaJ Qkr Qa7 QiG.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qqq QIJ Qat QQ Qad Qae QfZ Qbc QnG QZ Qav QaC.
Import QNn QaB.
Import QSp.
Import QSB QaL QfB.
Import QrJ QwR.
Import QQq QrA Qg0.
Import QDS QaF Qak QY.
Import Qti QO7 QJ Qbs Qac.
Import alignment.
Import Parameters.
Import Qg7 QaO QbI Qco QaI QfZ QZ.
Import QRU Qde.
Import QRf QPj QS5.

Import QacZ Qs5.
Import QkA QxM QUT Qaa Qr1 Qew Qah.
Local Opaque guestAst.
Import Qx1 QPj QO7 Qaq.
Import QzI QXW.
Import Qnd Q2m Q9d.
Import QmA Qxe.
Import QaiO Q2K.
Import Qc4.
Import Qagt Q7m.
Import Qak8 QagK Qak9.
Import Qane QamI Qal8 Qanf.
Import QanC QanU QanV QanW QxM Qew Qah.
Import Qang Qak7 QamV Qr1 QajD.

Import QjG QgC Qav7.
Theorem YfAu {F}(s t:state 64 F)hp stop tab segments more records zones(writes:word 64->N->Prop):
YcF s hp tab segments records zones ->mapped s ->memaddrs t=memaddrs s ->be t=be s ->
Yo t stop ->w2n hp<=w2n stop ->(more=segments \/(more=YoK segments hp stop /\w2n hp+24<=w2n stop)) ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
(forall x,w2n x+8<=w2n hp ->(forall b n,writes b n ->QrJ.outside_bytes x b n) ->memory t x=memory s x) ->
(forall b n,writes b n ->Ywc segments b n) ->
(forall ad b n,records ad ->writes b n ->YS ad 40 b n) ->
(forall ad k p len b n,records ad ->zones ad k p len ->writes b n ->YS p len b n) ->
YcF t stop tab more records zones /\YoA hp segments records zones more records zones.
Proof.
intros Dir M Dom Byte H G Shape Tab Same Covered RecordsAway ListsAway.
pose proof Dir as(OldH & Name & Floor & Bounds & I & Cat);pose proof Cat as[Lists Rows Cover Apart Pairs Limit].
assert(Ext:forall b n,segments b n ->more b n)by(intros b n S;destruct Shape as[->|(-> & _)];[exact S|left;exact S]).
split;[|split;[exact Ext|split;[auto|intros b n R;left;exact R]]].
refine(YdRx s t hp stop tab segments more records zones zones Dir H(Ydl5 s hp tab segments records zones M Dir)G Shape Tab _ _).
- refine(Ydn4 s t hp stop tab 20 24 3 segments more records I G Dom Byte eq_refl(or_introl(or_introl eq_refl))_ _).
+ destruct Shape as[S|(S & _)];auto.
+ intros x[Bound Out];apply Same;[exact Bound|].
intros b n W;destruct(Covered b n W)as(p & len & R & L & U);destruct(Out p len R);unfold QrJ.outside_bytes;[left|right];lia.
- assert(Inc:forall p n,Ywc segments p n ->Ywc more p n)by(intros p n(q & len & Q & L & U);exists q,len;auto).
constructor;try assumption.
+ intros ad A k;refine(Ycza s t _ ad k(Lists ad A k)_).
intros x X;apply Same.
* destruct(YegD s hp segments records zones ad k x Cat(fun b len Own=>proj2(proj2(Bounds b len Own)))A X)as(b & n & W & C);specialize(Bounds b n W);unfold YA in C;lia.
* intros b n W;destruct X as[->|(p & len & R & C)].
-- destruct(Rows ad A)as(q & cap & Q & L & U);specialize(Bounds q cap Q);destruct(RecordsAway ad b n A W);unfold QrJ.outside_bytes;assert(O:Yvm k<=32)by(destruct k;cbn;lia);rewrite Yq by(pose proof(w2n_lt hp);lia);[left|right];lia.
-- destruct(ListsAway ad k p len b n A R W);unfold YA in C;unfold QrJ.outside_bytes;[left|right];lia.
+ intros;apply Inc,Rows;assumption.
+ intros;apply Inc;eapply Cover;eassumption.
+ intros ad k b n A R;pose proof(Limit ad k b n A R);lia.
Qed.
End Qaxp.

Module Qaw2.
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
Import Qbn Qb5 QjX QdD Qa4 Qcq.
Import alignment.
Import QFq.
Import QI9 QbX.
Import Qeb QeB.
Import Qdc QhW Qcb QaLI QjS Qmu Qbg QbM.
Import QF3 Q1P QzI QmA Qx1 Qaum Qaq.
Import Q2K Qagt Qc4.
Theorem Yf1l {F}(start s t:state 64 F)lower tx tab segments records zones:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Qc1.fresh_tx_call s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock s ->
evaluate(Qc1.fresh_tx_call,s)=(None,t) ->YcF s tx tab segments records zones ->
exists stop,aligned 3 stop /\w2n tx+72<=w2n stop<=w2n Yy /\FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx) /\
YcF t stop tab(YoK segments tx stop)records zones.
Proof.
intros M B Enter Prior Saved Cut Run(H & Name & Base & Bounds & I & Resident).
destruct(YtK start s t lower M B Enter Prior Saved Cut Run)as(old & Ptr & T & Bg & Dom & Byte & Cells).
unfold Yo in Ptr;rewrite H in Ptr;injection Ptr as <-.
destruct(YMe start s t M B Enter Run)as(base & stop & Low & Next & T' & Q & A & Size & Layout).
rewrite T in T';injection T' as <-.
exists stop;split;[exact A|split;[exact Size|split;[exact T|split;[exact Q|split]]]].
- rewrite(Yao _ _(proj1 fresh_keeps_directory) (_,s)(YN _ _(proj1 M)_ _ Enter)(proj2 fresh_keeps_directory)_ _ Run);exact Name.
- split;[exact Base|split].
+ intros b len[S|(-> & ->)];[specialize(Bounds b len S)|];lia.
+ split.
* apply(YfWq s t tx stop tab 20 24 3 segments(fun _ p=>records p)88 I ltac:(lia)Dom Byte eq_refl(or_introl(or_introl eq_refl))Base);[intros b len S;specialize(Bounds b len S);lia|exact Cells].
* eapply YaF2;[exact Resident|lia|intros b len S;exact(proj2(proj2(Bounds b len S)))|intros;left;assumption|].
intros b len a S Cell;apply Cells;specialize(Bounds b len S);unfold YA in Cell;lia.
Qed.
End Qaw2.

Module Quo.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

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

Import QjT Qls.

Import QlW QlX.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Local Abbreviation setter := (Yh guestFn_htab_set).
Import Qlw Qe2 Qaq QfL.
Import Qdp Qd0 QaI QbT.
Import QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL QY.
Import Qh6 Qco Qnd Qo0 Qmx QlE.
Import QzI QkA Qx1 QaO QrJ.
Definition YRO {F}(s:state 64 F)(heap tab:word 64)size stride segments b len:=
exists ks ns ord pos cap,YdP s tab ks ns ord pos size stride cap /\w2n ord+(cap+1)*8<=w2n heap /\2<=cap /\
Yj s tab 80=Word(n2w cap) /\
Yvl segments tab stride ks ns ord cap /\Ytq tab ks ns ord cap stride b len.
Theorem YeoN {F}(s t:state 64 F)heap stop tab size stride lanes segments more(records:word 64->Prop):
Ym3 s heap tab size stride segments(fun _ p=>records p) ->w2n heap<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->stride=8*lanes ->YkQ size ->
(more=segments \/more=YoK segments heap stop) ->
(forall b len,YRO s heap tab size stride segments b len ->forall x,YA b len x ->memory t x=memory s x) ->
Ym3 t stop tab size stride more(fun _ p=>records p).
Proof.
intros In Grows Dom Endian Step Width Shape Same.
assert(Cell:forall ks ns ord pos cap,YdP s tab ks ns ord pos size stride cap ->w2n ord+(cap+1)*8<=w2n heap ->2<=cap ->
Yj s tab 80=Word(n2w cap) ->Yvl segments tab stride ks ns ord cap ->forall b len a,Ytq tab ks ns ord cap stride b len ->YA b len a ->memory t a=memory s a).
{ intros ks ns ord pos cap Layout End Min Cap Sep b len a Seg C;apply(Same b len);[exists ks,ns,ord,pos,cap;auto 8|exact C]. }
assert(Widen:forall ks ns ord pos cap,YdP s tab ks ns ord pos size stride cap ->w2n ord+(cap+1)*8<=w2n heap ->
Yvl segments tab stride ks ns ord cap ->Yvl more tab stride ks ns ord cap).
{ intros ks ns ord pos cap Layout End Sep;destruct Shape as[->| ->];[exact Sep|];intros b len[Old|(-> & ->)];[exact(Sep b len Old)|].
destruct Layout as((LowN & NR & OR) & LowK & KR & _);unfold Ynz;repeat split;right;lia. }
assert(Move:forall v,YacP s segments(fun _ p=>records p)v ->YacP t more(fun _ p=>records p)v).
{ intros v Owned future Next;apply(Owned s);intros b len a Old InCell;reflexivity. }
destruct In as[Empty|(Pop & Rows)].
- left;apply(YMd s t heap stop tab size stride more);[|exact Grows|exact Dom|].
destruct Empty as(ks & ns & ord & half & Layout & Head & Root & Min & Ak & An & Ao & End & Sep).
exists ks,ns,ord,half;split;[exact Layout|split;[exact Head|split;[exact Root|split;[exact Min|]]]].
split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|exact(Widen _ _ _ _ _ Layout End Sep)]]]].
intros off O;destruct Empty as(ks & ns & ord & half & Layout & Head & Root & Min & Ak & An & Ao & End & Sep).
pose proof(proj2(Head 80(n2w(2*half))ltac:(auto)))as Cap.
unfold Yj;apply(Cell ks ns ord _ _ Layout End ltac:(lia)Cap Sep tab 88 _(or_introl(conj eq_refl eq_refl)));unfold YA;destruct Layout as((Nf & Nr & _) & Kf & Kr & _);rewrite Yq by(pose proof(w2n_lt ns);lia);lia.
- right.
destruct Pop as(ks & ns & ord & half & pos & next & Sep & Ready & Nx & Twice & Min & Ak & An & Ao & End).
pose proof Ready as((Layout & H) & _).
pose proof(proj2(H 80(n2w(2*half))ltac:(auto)))as Cap.
pose proof Layout as((Floor & NR & OR) & _ & _ & _ & _ & _ & _ & _ & Nodes & _).
assert(Ready2:YxL t tab ks ns ord size stride(2*half)pos next).
{ apply(YaHm s t tab ks ns ord size stride lanes(2*half)pos next Ready ltac:(lia)Ak Step Width Dom Endian).
exact(Cell ks ns ord pos(2*half)Layout End ltac:(lia)Cap Sep). }
split.
+ exists ks,ns,ord,half,pos,next;split;[exact(Widen _ _ _ _ _ Layout End Sep)|split;[exact Ready2|]];repeat split;try assumption;lia.
+ pose proof Ready2 as(((_ & _ & _ & _ & _ & _ & _ & _ & N2 & _) & H2) & _).
exists ns,next;split;[exact N2|split;[apply H2;right;left;reflexivity|]].
pose proof(Yb5u s tab ns next _ _ Nodes(H 64 next(or_intror(or_introl eq_refl)))Rows)as Records.
intros i v I Tag Val;apply Move.
assert(C:forall k,k<=24 ->memory t(YbJ ns i(n2w k))=memory s(YbJ ns i(n2w k))).
{ intros k B;assert(O:w2n(n2w k:word 64)=k)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(k<18446744073709551616);lia]).
apply(Cell ks ns ord pos(2*half)Layout End ltac:(lia)Cap Sep ns((2*half+1)*32)_(or_intror(or_intror(or_introl(conj eq_refl eq_refl)))));unfold YA;rewrite(YqO ns i(n2w k) (2*half)ltac:(pose proof(w2n_lt ord);lia)ltac:(lia)ltac:(lia)),O;lia. }
apply(Records i v I);unfold Yfa in Tag,Val |- *;[rewrite <-(C 24 ltac:(lia));exact Tag|rewrite <-(C 8 ltac:(lia));exact Val].
Qed.
End Quo.

Module QdJ.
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
Import QN QT QU Qak QY QaX QaF QaJ Qkr Qa7 QiG.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qqq QIJ Qat QQ Qad Qae QfZ Qbc QnG QZ Qav QaC.
Import QNn QaB.
Import QSp.
Import QSB QaL QfB.
Import QrJ QwR.
Import QQq QrA Qg0.
Import QDS QaF Qak QY.
Import Qti QO7 QJ Qbs Qac.
Import alignment.
Import Parameters.
Import Qg7 QaO QbI Qco QaI QfZ QZ.
Import QRU Qde.
Import QRf QPj QS5.

Import QacZ Qs5.
Import QkA QxM QUT Qaa Qr1 Qew Qah.
Local Opaque guestAst.
Import Qx1 QPj QO7 Qaq.
Import QzI QXW.
Import Qnd Q2m Q9d.
Import QmA.
Import QaiO Q2K.

Import Qagt Q7m.
Import Qak8 QagK Qak9.
Import Qane QamI Qal8 Qanf.
Import QanC QanU QanV QanW QxM Qew Qah.
Import Qang Qak7 QamV Qr1 QajD.

Import QjG Qav7.
Import Qaxp Qaw2 Qdl Qag.
Import Quo Qc4 QgC Qxe.
Definition Yea {F}(s:state 64 F)hp tab segments records(zones:YzA) (b:word 64)len:=
YRO s hp tab 20 24 segments b len \/(records b /\len=40) \/
exists ad k,records ad /\Yj s ad(Yvm k)=Word b /\len=24.
Lemma Ya2Q {F}(s:state 64 F)hp segments records zones ad k l:
account_list_catalog s hp segments records zones ->records ad ->Yj s ad(Yvm k)=Word l ->
Ywc(zones ad k)l 24.
Proof.
intros[Lists Rows Cov Apart Pairs Limit]A Read;destruct(Lists ad A k)as(l' & d & n & cap & Slot & W & Used & Cap & Width & Order & Before & Span & Head & Buf).
rewrite Slot in Read;injection Read as <-;exact Head.
Qed.
Lemma YmL {F}(s:state 64 F)hp tab segments records zones:
YcF s hp tab segments records zones ->forall b len,Yea s hp tab segments records zones b len ->
88<=w2n b /\24<=len /\w2n b+len<=w2n hp.
Proof.
intros(H & Name & Floor & Bounds & I & Cat)b len[Table|[(R & ->)|(ad & k & A & Slot & ->)]].
- destruct Table as(ks & ns & ord & pos & cap & Layout & End & Min & _ & Sep & Piece).
pose proof(QzI.table_segments_fit s _ _ _ _ _ _ _ _ hp Layout End b len Piece)as Fit.
destruct Layout as((Tn & No & _) & Tk & Kn & _);destruct Piece as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
- destruct Cat as[_ Rows _ _ _ _];destruct(Rows b R)as(q & n & Q & L & U);specialize(Bounds q n Q);lia.
- destruct(Ya2Q s hp segments records zones ad k b Cat A Slot)as(p & n & Z & L & U).
destruct Cat as[_ _ Cov _ _ _];destruct(Cov ad k p n A Z)as(q & m & Q & L' & U');specialize(Bounds q m Q);lia.
Qed.
Lemma YA7 {F}(s:state 64 F)hp tab segments records zones b len:
account_list_catalog s hp segments records zones ->Ywc segments b len ->
(forall ad,records ad ->YS ad 40 b len) ->
(forall ad k p n,records ad ->zones ad k p n ->YS p n b len) ->
forall p n,Yea s hp tab segments records zones p n ->YS p n b len.
Proof.
intros Cat(q & size & Q & L & U)Rows Zones p n[Table|[(R & ->)|(ad & k & A & Slot & ->)]].
- destruct Table as(ks & ns & ord & pos & cap & Layout & End & Min & _ & Sep & Piece);destruct(Sep q size Q)as(T & K & Nn & O).
destruct Piece as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];[destruct T|destruct K|destruct Nn|destruct O];unfold YS;first[right;lia|left;lia].
- exact(Rows p R).
- destruct(Ya2Q s hp segments records zones ad k p Cat A Slot)as(d & size' & Z & L' & U');destruct(Zones ad k d size' A Z);[left|right];lia.
Qed.
End QdJ.

Module QiI.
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
Import QN QT QU Qak QY QaX QaF QaJ Qkr Qa7 QiG.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qqq QIJ Qat QQ Qad Qae QfZ Qbc QnG QZ Qav QaC.
Import QNn QaB.
Import QSp.
Import QSB QaL QfB.
Import QrJ QwR.
Import QQq QrA Qg0.
Import QDS QaF Qak QY.
Import Qti QO7 QJ Qbs Qac.
Import alignment.
Import Parameters.
Import Qg7 QaO QbI Qco QaI QfZ QZ.
Import QRU Qde.
Import QRf QPj QS5.

Import QacZ Qs5.
Import QkA QxM QUT Qaa Qr1 Qew Qah.
Local Opaque guestAst.
Import Qx1 QPj QO7 Qaq.
Import QzI QXW.
Import Qnd Q2m Q9d.
Import QmA.
Import QaiO Q2K.

Import Qagt Q7m.
Import Qak8 QagK Qak9.
Import Qane QamI Qal8 Qanf.
Import QanC QanU QanV QanW QxM Qew Qah.
Import Qang Qak7 QamV Qr1 QajD.

Import QjG Qav7.
Import Qaxp Qaw2 Qdl Qag.
Import Quo Qc4 QgC Qxe.
Import QdJ.
Theorem YoN {F}(s t:state 64 F)hp(stop:word 64)tab segments more records zones:
YcF s hp tab segments records zones ->mapped s ->memaddrs t=memaddrs s ->be t=be s ->
Yo t stop ->w2n hp<=w2n stop ->(more=segments \/(more=YoK segments hp stop /\w2n hp+24<=w2n stop)) ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
(forall b len,Yea s hp tab segments records zones b len ->forall a,YA b len a ->memory t a=memory s a) ->
YcF t stop tab more records zones.
Proof.
intros Dir M Dom Byte H G Shape Tab Same;pose proof Dir as(OldH & Name & Floor & Bounds & I & Cat);pose proof Cat as[Lists Rows Cover Apart Pairs Limit].
assert(Inc:forall p n,Ywc segments p n ->Ywc more p n).
{ intros p n(q & len & Q & L & U);exists q,len;destruct Shape as[->|(-> & _)];[auto|split;[left;exact Q|auto]]. }
refine(YdRx s t hp stop tab segments more records zones zones Dir H(Ydl5 s hp tab segments records zones M Dir)G Shape Tab _ _).
- refine(YeoN s t hp stop tab 20 24 3 segments more records I G Dom Byte eq_refl(or_introl(or_introl eq_refl))_ _).
+ destruct Shape as[S|(S & _)];auto.
+ intros b len Seg a C;exact(Same b len(or_introl Seg)a C).
- constructor;try assumption.
+ intros ad A k;destruct(Lists ad A k)as(l & d & n & cap & Slot & Words & Used & Cap & Width & Order & Before & Span & Head & Buf).
assert(Field:Yj t ad(Yvm k)=Word l).
{ unfold Yj;rewrite(Same ad 40(or_intror(or_introl(conj A eq_refl))));[exact Slot|unfold YA].
assert(O:Yvm k<=32)by(destruct k;cbn;lia);rewrite Yq by(pose proof(w2n_lt l);lia);lia. }
assert(Header:forall off,off<=16 ->Yj t l off=Yj s l off).
{ intros off O;unfold Yj;apply(Same l 24);[right;right;exists ad,k;auto|unfold YA;rewrite Yq by(pose proof(w2n_lt d);lia);lia]. }
exists l,d,n,cap;split;[exact Field|split;[unfold YfF;rewrite !Header by lia;exact Words|]].
exact(conj Used(conj Cap(conj Width(conj Order(conj Before(conj Span(conj Head Buf))))))).
+ intros;apply Inc,Rows;assumption.
+ intros;apply Inc;eapply Cover;eassumption.
+ intros ad k b n A R;pose proof(Limit ad k b n A R);lia.
Qed.
End QiI.

Module QdU.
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
Import QN QT QU Qak QY QaX QaF QaJ Qkr Qa7 QiG.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qqq QIJ Qat QQ Qad Qae QfZ Qbc QnG QZ Qav QaC.
Import QNn QaB.
Import QSp.
Import QSB QaL QfB.
Import QrJ QwR.
Import QQq QrA Qg0.
Import QDS QaF Qak QY.
Import Qti QO7 QJ Qbs Qac.
Import alignment.
Import Parameters.
Import Qg7 QaO QbI Qco QaI QfZ QZ.
Import QRU Qde.
Import QRf QPj QS5.

Import QacZ Qs5.
Import QkA QxM QUT Qaa Qr1 Qew Qah.
Local Opaque guestAst.
Import Qx1 QPj QO7 Qaq.
Import QzI QXW.
Import Qnd Q2m Q9d.
Import QmA.
Import QaiO Q2K.

Import Qagt Q7m.
Import Qak8 QagK Qak9.
Import Qane QamI Qal8 Qanf.
Import QanC QanU QanV QanW QxM Qew Qah.
Import Qang Qak7 QamV Qr1 QajD.

Import QjG Qav7.
Import Qaxp Qaw2 Qdl Qag.
Import Quo Qc4 QgC Qxe.
Import QdJ.
Definition Yvr(directory:word 64)(records:word 64->Prop)(zones:YzA)(lo:N):=
lo<=w2n directory /\(forall ad,records ad ->lo<=w2n ad) /\
forall ad k b len,records ad ->zones ad k b len ->lo<=w2n b.
Lemma Yun {F}(s:state 64 F)hp directory segments records zones lo:
account_list_catalog s hp segments records zones ->
Yvr directory records zones lo ->
forall b len,Yea s hp directory segments records zones b len ->lo<=w2n b.
Proof.
intros Cat(Tab & Records & Lists)b len[Table|[(R & ->)|(ad & k & A & Slot & ->)]].
- destruct Table as(ks & ns & ord & pos & cap & Layout & End & Min & _ & Sep & Piece).
destruct Layout as((Tn & No & _) & Tk & Kn & _).
destruct Piece as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
- exact(Records b R).
- destruct(Ya2Q s hp segments records zones ad k b Cat A Slot)as(p & n & Z & Low & High).
pose proof(Lists ad k p n A Z);lia.
Qed.
Lemma YauQ hp directory segments records zones more rs zs lo:
Yvr directory records zones lo ->lo<=w2n hp ->
YoA hp segments records zones more rs zs ->
Yvr directory rs zs lo.
Proof.
intros(T & Records & Lists)Bound(_ & R & Z);split;[exact T|split].
- intros ad A;destruct(R ad A)as[Old|New];[exact(Records ad Old)|lia].
- intros ad k b n A B;destruct(Z b n ltac:(exists ad,k;auto))as[(peer & j & Old & Own)|New];[exact(Lists peer j b n Old Own)|lia].
Qed.

Import Q1P.
End QdU.

Module Q3o.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qas.
Import Qy2 Qfv Qar Qbx Qa4 Qaq QaI Qad QZ Qb5 Qbn QaT Qa9 Qcq Qbm QaO Qbb QuA QbX QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdc QoG.
Open Scope N_scope.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Import alignment.
Import QgJ QcV.
Import Qaym QRt.
Definition Ye5h {F}(s:state 64 F)bs pl rows n bo arr tx log builder:=
let owns:=Yda(YbBS bs pl rows n log bo arr builder tx)tx in
exists hp old fresh,Yo s hp /\aligned 3 hp /\w2n hp<=w2n Yy /\w2n bs+80<=w2n tx /\w2n tx+72<=w2n hp /\
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) /\
List.Forall2(YaP s bs)(block_rows++[YaC])old /\List.Forall2(YaP s tx)tx_rows fresh /\
List.NoDup(map Yv(old++fresh)) /\YdC s hp owns(old++fresh) /\
(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
End Q3o.

Module QIu.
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
Import QRt.
Open Scope N_scope.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Import QbT QfS Qii QdV QCp.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import Q3o QRt.
Definition Ye5g {F}(s:state 64 F)bs pl rows n bo arr tx log builder key width:=
forall hp old fresh,List.Forall2(YaP s bs)(block_rows++[YaC])old ->
List.Forall2(YaP s tx)tx_rows fresh ->YdC s hp(Yda(YbBS bs pl rows n log bo arr builder tx)tx)(old++fresh) ->
forall x,Yct key width x ->exists r b len,List.In r fresh /\YV r b len /\YA b len x.
Theorem Yk3h {F}(s t:state 64 F)bs pl rows n bo arr tx log builder br dst key value ret:
let owns:=Yda(YbBS bs pl rows n log bo arr builder tx)tx in
mapped s ->Ye5h s bs pl rows n bo arr tx log builder ->
List.In br(block_rows++[YaC]) ->Yj s bs(record_offset br)=Word dst ->
Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
w2n key+record_key_size br<=dimword 64 ->Ye5g s bs pl rows n bo arr tx log builder key(record_key_size br) ->
evaluate(setter,s)=(Some(panSem.Return ret),t) ->
Ye5h t bs pl rows n bo arr tx log builder /\
(forall b len x,owns b len ->YA b len x ->memory t x=memory s x) /\
forall off tab,List.In off(map record_offset tx_rows) ->Yj s tx off=Word tab ->Yj t tab 24=Yj s tab 24.
Proof.
intros owns M(hp & old & fresh & H & Al & Limit & BsFit & TxFit & Bs & Ts & Block & Tx & Unique0 & Group & Bounds)
Bin D Dest K V Fit Query Run.
destruct(Ybg s bs _ _ br Block Bin)as(pre & item & post & OldEq & ((_ & Dptr) & Dsize & _)).
rewrite D in Dptr;injection Dptr as Di.
assert(ListEq:old++fresh=pre++item::(post++fresh))by(rewrite OldEq,<-app_assoc;reflexivity).
specialize(Query hp old fresh Block Tx Group).
pose proof Unique0 as Unique;rewrite ListEq in Group,Unique.
destruct(Yapa s t hp owns pre item(post++fresh)key value ret Group Unique Bounds
ltac:(rewrite Dsize;intros x Q;destruct(Query x Q)as(r & b & len & R & Seg & Cell);exists b,len;split;[right;exists r;split;[apply in_or_app;right;apply in_or_app;right;exact R|exact Seg]|exact Cell])
ltac:(now rewrite Dsize)H Al Limit M ltac:(congruence)K V Run)as(stop & a & P & Align & Span & Kept & Keep).
assert(W:forall b len x,owns b len ->YA b len x ->memory t x=memory s x)
by(intros;apply(Keep b len x);[left;assumption|assumption]).
assert(Counts:forall off tab,List.In off(map record_offset tx_rows) ->Yj s tx off=Word tab ->Yj t tab 24=Yj s tab 24).
{ intros off tab I Field;apply in_map_iff in I as(spec & <- & Member).
destruct(Ybg s tx _ _ spec Tx Member)as(xs & peer & ys & Seq & ((_ & Slot) & _)).
rewrite Field in Slot;injection Slot as Eq;subst tab.
assert(In:List.In peer(pre++(post++fresh)))by(apply in_or_app;right;apply in_or_app;right;rewrite Seq;apply in_elt).
assert(Seg:YV peer(Yv peer)88)by(left;auto).
assert(Inside:List.In peer(pre++item::(post++fresh)))by(apply in_or_app;right;right;apply in_or_app;right;rewrite Seq;apply in_elt).
pose proof(proj2(Yc1 s hp peer _ _(proj1(proj1 Group peer Inside))Seg))as B.
unfold Yj;apply(Keep(Yv peer)88);[right;exists peer;auto|].
unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split;[|exact(conj W Counts)].
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(YaKP s t ret(proj1 M)Run)as Gl.
assert(Bt:FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs))by(rewrite Gl by(unfold Yv2;cbn[List.map List.In];tauto);exact Bs).
assert(Tt:FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx))by(rewrite Gl by(unfold Yv2;cbn[List.map List.In];tauto);exact Ts).
assert(Bframe:Yne s t bs 80).
{ split;[exact Dom|intros c C;apply(W bs 80 c);[left;left;auto|exact C]]. }
assert(Tframe:Yne s t tx 72).
{ split;[exact Dom|intros c C;apply(W tx 72 c);[right;auto|exact C]]. }
assert(High:w2n stop<=w2n Yy)by lia;assert(Next:w2n tx+72<=w2n stop)by lia.
pose proof(YbxC pre item(post++fresh)a)as Same;rewrite <-ListEq in Same.
destruct(Ya9T old fresh _ Same)as(old' & fresh' & NewList & OldSame & TxSame).
exists stop,old',fresh';split;[exact P|split;[exact Align|split;[exact High|split;[exact BsFit|split;[exact Next|split;[exact Bt|split;[exact Tt|]]]]]]].
split.
- refine(Y81 t bs _ old _ old' OldSame).
apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r InR;apply in_app_or in InR as[Old|[<-|[]]];[exact(Yif _ _ block_rows_checked _ Old)|reflexivity].
- split.
+ refine(Y81 t tx _ fresh _ fresh' TxSame).
apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity || (vm_compute;discriminate).
+ rewrite <-NewList;split;[rewrite map_app in Unique|-*;exact Unique|split;[exact Kept|]].
intros b len O;specialize(Bounds b len O);lia.
Qed.
Definition YvI {F}(s:state 64 F)bs pl rows n bo arr tx log builder:=
Ye5g s bs pl rows n bo arr tx log builder.
Theorem Yd8m {F}(s t:state 64 F)bs pl rows n bo arr tx log builder br dst key value ret:
let owns:=Yda(Ybp bs pl rows n log bo arr builder tx)tx in
mapped s ->YaV s bs pl rows n bo arr tx log builder ->
List.In br(block_rows++[YaC]) ->Yj s bs(record_offset br)=Word dst ->
Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
w2n key+record_key_size br<=dimword 64 ->YvI s bs pl rows n bo arr tx log builder key(record_key_size br) ->
evaluate(setter,s)=(Some(panSem.Return ret),t) ->
YaV t bs pl rows n bo arr tx log builder /\
(forall b len x,owns b len ->YA b len x ->memory t x=memory s x) /\
forall off tab,List.In off(map record_offset tx_rows) ->Yj s tx off=Word tab ->Yj t tab 24=Yj s tab 24.
Proof. exact(Yk3h s t bs pl rows n bo arr tx log builder br dst key value ret). Qed.
End QIu.

Module QalO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QdV QbI QaO Qco QeQ Qad Qae Qac QaI QU Qaq Qe2 QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qda QfJ Qf4 QfL Qhg QiA Qzl Qdk.
Import Qds QcD QfT QcT QaF QpO Qpn QkX Qc9 Qfu.
Import lemmas.
Import Qbs QaB Qfw Qat Qtc QkX.
Import panLang.
Import QlY Qe2 QbT Qah Qtl.
Import Parameters.
Import alignment.
Import Qf0 QaZ Qir Qcp Qx0 Qdy QaT.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qev Qaq.
Import Qd4 QlY QfL Qli.
Import Qan QcF.
Import Q34 Q4Y QGp QbT Qfp.
Import Q4r QjW.
Import Q0c Q5b.
Import Qaat Qh6 QkA.
Import alignment.
Import Qco Qds QcD QaO Qe2 Qc9 QaI.
Import Qa4.
Import Qhy Qar QbW Qcb QeQ QI7.
Theorem YdWH {F}(s t:state 64 F)hp top r q owns key value ret:
Yay s hp r ->Yay t top q ->Yv q=Yv r ->Yat owns r ->
(forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->
(forall a,Yct key(Yas r)a ->exists b n,owns b n /\YA b n a) ->
w2n key+Yas r<=dimword 64 ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->
mapped s ->Ya s(strlit "t")(Yv r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
q=r \/w2n hp<=w2n(array_keys(table_arrays_at q)).
Proof.
intros(Base & W & Wide & Min & Ak & An & Ao & End & Shape)Final Address Away Bounds Query Fit H Al Hi M T K V Run.
set(tab:=Yv r)in *;set(a:=table_arrays_at r)in *;set(size:=Yas r)in *;set(stride:=table_stride r)in *.
pose proof(proj1(YeZ _ _)Away)as Sep.
destruct Shape as[(Lay & Head & Empty)|(pos & next & Ready & Range & Twice)].
- destruct(YaGW s t tab(n2w 1)size stride(array_keys a)(array_nodes a)(array_order a)(n2w 0)(YcT a)(Word value)ret M T V Empty Head ltac:(change(1<=2*array_half a);lia)ltac:(change(0<2*array_half a);lia)Lay Run)as(G & Live).
assert(R:Yay t hp r).
{ split;[exact Base|split;[exact W|split;[exact Wide|]]];split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|right]]]]].
exists(n2w 1),(n2w 2);split;[eapply Yca0;[change(1<=2*array_half a);lia|exact Live]|change(0<2<=2*array_half a /\2=2*1);lia]. }
left;exact(Ya6 t top hp q r(YaO t top q Final)(YaO t hp r R)Address).
- set(P:=fun ks ns ord cap=>Yvl owns tab stride ks ns ord cap /\((ks=array_keys a /\ns=array_nodes a /\ord=array_order a /\cap=YcT a) \/w2n hp<=w2n ks)).
assert(Entry:YHO s hp tab size stride P).
{ exists(array_keys a),(array_nodes a),(array_order a),(array_half a),pos,next;split;[split;[exact Sep|left;repeat split;reflexivity]|].
exact(conj Ready(conj Range(conj Twice(conj Min(conj Ak(conj An(conj Ao End))))))). }
destruct(Yb1z s t tab hp key(Word value)ret size stride(table_lanes r)P Entry
ltac:(intros ks ns ord cap sn so[Old Origin]N O;split;[intros b n B;destruct(Old b n B)as(Head & _);specialize(Bounds b n B);split;[exact Head|split;[left;lia|split;left;lia]]|right;lia])H Al Hi Base W eq_refl
ltac:(intros ks ns ord cap p nx Rd[S Origin];pose proof Rd as(((_ & _ & _ & _ & Small & _) & _) & _);
apply Ycy9;[unfold YkQ in W;lia|exact Small|exact Fit|intros x X;destruct(Query x X)as(b & n & B & L & U);specialize(Bounds b n B);lia|];
intros x X;destruct(Query x X)as(b & n & B & Cell);destruct(S b n B)as(A1 & A2 & A3 & A4);unfold YbRt;
pose proof(contained_outside _ _ _ _ _ Cell A1);pose proof(contained_outside _ _ _ _ _ Cell A2);pose proof(contained_outside _ _ _ _ _ Cell A3);pose proof(contained_outside _ _ _ _ _ Cell A4);tauto)
M T K V Run)as(stop & Ptr & Align & Room & ks & ns & ord & half & p & nx & (S & Origin) & Rd & Count & Twice' & Min' & Ak' & An' & Ao' & End').
set(new:=Build_table_arrays ks ns ord half).
assert(R:Yay t stop(Ydt r new)).
{ split;[exact Base|split;[exact W|split;[exact Wide|]]];split;[exact Min'|split;[exact Ak'|split;[exact An'|split;[exact Ao'|split;[exact End'|right]]]]].
exists p,nx;auto. }
pose proof(Ya6 t top stop q(Ydt r new)(YaO t top q Final)(YaO t stop _ R)Address)as ->.
destruct Origin as[(-> & -> & -> & Cap)|Fresh];[left|right;exact Fresh].
assert(E:half=array_half a)by(change(2*half=2*array_half a)in Cap;lia);subst half;unfold new,a;destruct r as[addr bytes lanes arrays];destruct arrays;reflexivity.
Qed.
End QalO.

Module QaOB.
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
Lemma middle_members {A}(p q:list A)r x:List.In x(p++r::q) <->List.In x(r::p++q).
Proof. rewrite in_app_iff;cbn[List.In];rewrite in_app_iff;tauto. Qed.
Import QalO.
Theorem Yews {F}(s t:state 64 F)hp stop owns pre r post a key value ret:
YdC s hp owns(pre++r::post) ->List.NoDup(map Yv(pre++r::post)) ->
(forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->
(forall cell,Yct key(Yas r)cell ->exists b n,Ymx owns(pre++post)b n /\YA b n cell) ->
w2n key+Yas r<=dimword 64 ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->
mapped s ->Ya s(strlit "t")(Yv r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
YdC t stop owns(pre++Ydt r a::post) ->
Ydt r a=r \/w2n hp<=w2n(array_keys a).
Proof.
intros Group Unique Bounds Query Fit H Al High M T K V Run Final.
assert(In:List.In r(pre++r::post))by(apply in_or_app;right;left;reflexivity).
assert(After:List.In(Ydt r a)(pre++Ydt r a::post))by(apply in_or_app;right;left;reflexivity).
destruct(proj1 Group r In)as(Ready & Sep).
refine(YdWH s t hp stop r(Ydt r a)(Ymx owns(pre++post))key value ret Ready(proj1(proj1 Final _ After))eq_refl _ _ Query Fit H Al High M T K V Run).
- intros b n c k[O|(q & Q & S)]C;[exact(Sep b n c k O C)|].
assert(Q':List.In q(pre++r::post))by(apply in_app_or in Q as[L|R];apply in_or_app;[left;exact L|right;right;exact R]).
refine(proj2 Group r q In Q' _ b n c k S C).
intro Eq;rewrite map_app in Unique;cbn[map]in Unique;pose proof(List.NoDup_remove_2(map Yv pre)(map Yv post)(Yv r)Unique)as N;apply N;rewrite <-map_app,Eq;apply in_map;exact Q.
- intros b n[O|(q & Q & S)];[exact(Bounds b n O)|].
assert(Q':List.In q(pre++r::post))by(apply in_app_or in Q as[L|R];apply in_or_app;[left;exact L|right;right;exact R]).
destruct(proj1(proj1 Group q Q'))as(Base & Width & Wide & Live);exact(YgU _ _ _ _ _ _ Live Base Wide b n S).
Qed.
End QaOB.

Module Qbll.
Import Qas.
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
Import QaOB Qcb.
Theorem YcRj {F}(s t:state 64 F)bs pl rows n bo arr tx log builder(in_block:bool)row tab key value ret extra:
let owns:=Yda(Ybp bs pl rows n log bo arr builder tx)tx in
YaV s bs pl rows n bo arr tx log builder ->List.In row(if in_block then block_rows++[YaC]else tx_rows) ->
Yj s(if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall hp old fresh,List.Forall2(YaP s bs)(block_rows++[YaC])old ->
List.Forall2(YaP s tx)tx_rows fresh ->YdC s hp owns(old++fresh) ->
forall a,Yct key(record_key_size row)a ->exists b len,(owns b len \/extra b len \/exists q,List.In q(old++fresh) /\Yv q<>tab /\YV q b len) /\YA b len a) ->
(forall hp,Yo s hp ->forall b len,extra b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
(forall hp old fresh,Yo s hp ->List.Forall2(YaP s bs)(block_rows++[YaC])old ->
List.Forall2(YaP s tx)tx_rows fresh ->YdC s hp owns(old++fresh) ->
forall item,List.In item(old++fresh) ->Yat extra item) ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists top old fresh,Yo t top /\aligned 3 top /\w2n top<=w2n Yy /\
List.Forall2(YaP t bs)(block_rows++[YaC])old /\
List.Forall2(YaP t tx)tx_rows fresh /\
YdC t top(fun b len=>owns b len \/extra b len)(old++fresh) /\
(forall hp,Yo s hp ->w2n hp<=w2n top) /\
(forall b len x,owns b len \/extra b len ->YA b len x ->memory t x=memory s x) /\
forall h xs ys,Yo s h ->List.Forall2(YaP s bs)(block_rows++[YaC])xs ->List.Forall2(YaP s tx)tx_rows ys ->YdC s h owns(xs++ys) ->
(forall q,List.In q(old++fresh) ->exists r,List.In r(xs++ys) /\Yv q=Yv r /\(q=r \/w2n h<=w2n(array_keys(table_arrays_at q)))) /\
(forall r,List.In r(xs++ys) ->Yv r<>tab ->List.In r(old++fresh)).
Proof.
intros owns(hp & old & fresh & H & Al & Limit & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Group & Bounds)
Member Slot M T K V Fit Query Extra Sep Run.
set(regions:=fun b len=>owns b len \/extra b len).
assert(Full:YdC s hp regions(old++fresh)).
{ split;[|exact(proj2 Group)];intros item In;destruct(proj1 Group item In)as(Rdy & Away);split;[exact Rdy|].
intros base len c k[O|E]Seg;[exact(Away base len c k O Seg)|exact(Sep hp old fresh H Block Tx Group item In base len c k E Seg)]. }
assert(RegionBounds:forall b len,regions b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ intros b len[O|E];[exact(Bounds b len O)|exact(Extra hp H b len E)]. }
set(specs:=if in_block then block_rows++[YaC]else tx_rows)in *.
set(owner:=if in_block then bs else tx)in *.
assert(Sel:exists pre item post,old++fresh=pre++item::post /\YaP s owner row item).
{ unfold specs in Member;unfold owner;destruct in_block.
- destruct(Ybg _ _ _ _ _ Block Member)as(pre & item & post & -> & Binding).
exists pre,item,(post++fresh);split;[rewrite <-app_assoc;reflexivity|exact Binding].
- destruct(Ybg _ _ _ _ _ Tx Member)as(pre & item & post & -> & Binding).
exists(old++pre),item,post;split;[rewrite app_assoc;reflexivity|exact Binding]. }
destruct Sel as(pre & item & post & ListEq & ((_ & Field) & Size & Str)).
rewrite Slot in Field;injection Field as Addr. specialize(Query hp old fresh Block Tx Group);rewrite ListEq in Unique,Full,Query.
assert(Arg:Ya s(strlit "t")(Yv item))by(congruence).
destruct(Yapa s t hp regions pre item post key value ret Full Unique RegionBounds
ltac:(rewrite Size;intros a Q;destruct(Query a Q)as(b & len & [O|[E|(q & InQ & Diff & Seg)]] & C);exists b,len;split;try exact C;
[left;left;exact O|left;right;exact E|right;exists q;split;[apply in_app_or in InQ as[L|[E|R]];[apply in_or_app;left;exact L|exfalso;apply Diff;congruence|apply in_or_app;right;exact R]|exact Seg]])
ltac:(rewrite Size;exact Fit)H Al Limit M Arg K V Run)as(stop & a & P & Align & Span & Kept & Keep).
pose proof(Yews s t hp stop regions pre item post a key value ret Full Unique RegionBounds
ltac:(rewrite Size;intros cell Q;destruct(Query cell Q)as(b & len & [O|[E|(q & InQ & Diff & Seg)]] & C);exists b,len;split;try exact C;
[left;left;exact O|left;right;exact E|right;exists q;split;[apply in_app_or in InQ as[L|[E|R]];[apply in_or_app;left;exact L|exfalso;apply Diff;congruence|apply in_or_app;right;exact R]|exact Seg]])
ltac:(rewrite Size;exact Fit)H Al Limit M Arg K V Run Kept)as Origin.
assert(W:forall b len x,owns b len ->YA b len x ->memory t x=memory s x)
by(intros;apply(Keep b len x);[left;left;assumption|assumption]).

pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(YaKP s t ret(proj1 M)Run)as Gl.
assert(Bt:FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs))by(rewrite Gl by(unfold Yv2;cbn[List.map List.In];tauto);exact Bs).
assert(Tt:FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx))by(rewrite Gl by(unfold Yv2;cbn[List.map List.In];tauto);exact Ts).
assert(Bframe:Yne s t bs 80).
{ split;[exact Dom|intros c C;apply(W bs 80 c);[left;left;auto|exact C]]. }
assert(Tframe:Yne s t tx 72).
{ split;[exact Dom|intros c C;apply(W tx 72 c);[right;auto|exact C]]. }
pose proof(YbxC pre item post a)as Same;rewrite <-ListEq in Same.
destruct(Ya9T old fresh _ Same)as(old' & fresh' & NewList & OldSame & TxSame).
exists stop,old',fresh';split;[exact P|split;[exact Align|split;[lia|split]]].
- refine(Y81 t bs _ old _ old' OldSame).
apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r InR;apply in_app_or in InR as[Old|[<-|[]]];[exact(Yif _ _ block_rows_checked _ Old)|reflexivity].
- split.
+ refine(Y81 t tx _ fresh _ fresh' TxSame).
apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity || (vm_compute;discriminate).
+ split;[rewrite <-NewList;exact Kept|split].
* intros h Y;unfold Yo in Y;rewrite H in Y;injection Y as <-;lia.
* split;[intros b len x In Cell;exact(Keep b len x(or_introl In)Cell)|].
intros h xs ys Hp B Y Gr;unfold Yo in Hp;rewrite H in Hp;injection Hp as <-.
destruct(Ypk s hp hp bs tx _ _ old fresh xs ys _ _ Block Tx Group B Y Gr)as(<- & <-).
split.
-- intros q Q;rewrite <-NewList in Q;rewrite ListEq;apply in_app_or in Q as[L|[<-|R]].
++ exists q;split;[apply in_or_app;left;exact L|auto].
++ exists item;split;[apply in_or_app;right;left;reflexivity|split;[reflexivity|exact Origin]].
++ exists q;split;[apply in_or_app;right;right;exact R|auto].
-- intros r In NotDestination;rewrite <-NewList;rewrite ListEq in In;apply in_app_or in In as[L|[<-|R]].
++ apply in_or_app;left;exact L.
++ congruence.
++ apply in_or_app;right;right;exact R.
Qed.

Theorem YiQW {F}(s t:state 64 F)bs pl rows n bo arr tx log builder(in_block:bool)row tab key value ret extra:
let owns:=Yda(Ybp bs pl rows n log bo arr builder tx)tx in
YaV s bs pl rows n bo arr tx log builder ->List.In row(if in_block then block_rows++[YaC]else tx_rows) ->
Yj s(if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall hp old fresh,List.Forall2(YaP s bs)(block_rows++[YaC])old ->
List.Forall2(YaP s tx)tx_rows fresh ->YdC s hp owns(old++fresh) ->
forall a,Yct key(record_key_size row)a ->exists b len,(owns b len \/exists q,List.In q(old++fresh) /\Yv q<>tab /\YV q b len) /\YA b len a) ->
(forall hp,Yo s hp ->forall b len,extra b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
(forall hp old fresh,Yo s hp ->List.Forall2(YaP s bs)(block_rows++[YaC])old ->
List.Forall2(YaP s tx)tx_rows fresh ->YdC s hp owns(old++fresh) ->
forall item,List.In item(old++fresh) ->Yat extra item) ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists top old fresh,Yo t top /\aligned 3 top /\w2n top<=w2n Yy /\
List.Forall2(YaP t bs)(block_rows++[YaC])old /\
List.Forall2(YaP t tx)tx_rows fresh /\
YdC t top(fun b len=>owns b len \/extra b len)(old++fresh) /\
(forall hp,Yo s hp ->w2n hp<=w2n top) /\
(forall b len x,owns b len \/extra b len ->YA b len x ->memory t x=memory s x) /\
forall h xs ys,Yo s h ->List.Forall2(YaP s bs)(block_rows++[YaC])xs ->List.Forall2(YaP s tx)tx_rows ys ->YdC s h owns(xs++ys) ->
(forall q,List.In q(old++fresh) ->exists r,List.In r(xs++ys) /\Yv q=Yv r /\(q=r \/w2n h<=w2n(array_keys(table_arrays_at q)))) /\
(forall r,List.In r(xs++ys) ->Yv r<>tab ->List.In r(old++fresh)).
Proof.
intros owns G Member Slot M T K V Fit Query Extra Sep Run.
eapply(YcRj s t bs pl rows n bo arr tx log builder in_block row tab key value ret extra
G Member Slot M T K V Fit);[|exact Extra|exact Sep|exact Run].
intros hp old fresh Bl Tx Gr a Q;destruct(Query hp old fresh Bl Tx Gr a Q)as(b & len & [O|Peer] & W).
- exists b,len;exact(conj(or_introl O)W).
- exists b,len;exact(conj(or_intror(or_intror Peer))W).
Qed.

Theorem YiQV {F}(s t:state 64 F)bs pl rows n bo arr tx log builder(in_block:bool)row tab key value ret extra:
let owns:=Yda(Ybp bs pl rows n log bo arr builder tx)tx in
YaV s bs pl rows n bo arr tx log builder ->List.In row(if in_block then block_rows++[YaC]else tx_rows) ->
Yj s(if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall hp old fresh,List.Forall2(YaP s bs)(block_rows++[YaC])old ->
List.Forall2(YaP s tx)tx_rows fresh ->YdC s hp owns(old++fresh) ->
forall a,Yct key(record_key_size row)a ->exists b len,(owns b len \/exists q,List.In q(old++fresh) /\Yv q<>tab /\YV q b len) /\YA b len a) ->
(forall hp,Yo s hp ->forall b len,extra b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
(forall hp old fresh,Yo s hp ->List.Forall2(YaP s bs)(block_rows++[YaC])old ->
List.Forall2(YaP s tx)tx_rows fresh ->YdC s hp owns(old++fresh) ->
forall item,List.In item(old++fresh) ->Yat extra item) ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists top old fresh,Yo t top /\aligned 3 top /\w2n top<=w2n Yy /\
List.Forall2(YaP t bs)(block_rows++[YaC])old /\
List.Forall2(YaP t tx)tx_rows fresh /\
YdC t top(fun b len=>owns b len \/extra b len)(old++fresh) /\
(forall hp,Yo s hp ->w2n hp<=w2n top) /\
forall b len x,owns b len \/extra b len ->YA b len x ->memory t x=memory s x.
Proof.
intros owns G Member Slot M T K V Fit Query Extra Sep Run.
destruct(YiQW s t bs pl rows n bo arr tx log builder in_block row tab key value ret extra G Member Slot M T K V Fit Query Extra Sep Run)
as(stop & os & fs & P & Al & Hi & Bl & Tx & Group & Grow & Keep & Origin).
exists stop,os,fs;exact(conj P(conj Al(conj Hi(conj Bl(conj Tx(conj Group(conj Grow Keep))))))).
Qed.
End Qbll.

Module Qpv.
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
Import QN QT QU Qak QY QaX QaF QaJ Qkr Qa7 QiG.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qqq QIJ Qat QQ Qad Qae QfZ Qbc QnG QZ Qav QaC.
Import QNn QaB.
Import QSp.
Import QSB QaL QfB.
Import QrJ QwR.
Import QQq QrA Qg0.
Import QDS QaF Qak QY.
Import Qti QO7 QJ Qbs Qac.
Import alignment.
Import Parameters.
Import Qg7 QaO QbI Qco QaI QfZ QZ.
Import QRU Qde.
Import QRf QPj QS5.

Import QacZ Qs5.
Import QkA QxM QUT Qaa Qr1 Qew Qah.
Local Opaque guestAst.
Import Qx1 QPj QO7 Qaq.
Import QzI QXW.
Import Qnd Q2m Q9d.
Import QmA Qxe.
Import QaiO Q2K.
Import Qc4.
Import Qagt Q7m.
Import Qak8 QagK Qak9.
Import Qane QamI Qal8 Qanf.
Import QanC QanU QanV QanW QxM Qew Qah.
Import Qang Qak7 QamV Qr1 QajD.

Import QjG QgC Qav7.
Import Qaxp Qaw2 Qdl Qag Qa8e.
Lemma YfAs {F}(s t:state 64 F)hp tab segments records zones:
Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->YcF s hp tab segments records zones ->
YcF t hp tab segments records zones.
Proof.
intros D Dom Byte(H & Name & Floor & Bounds & I & Cat).
pose proof(f_equal fst D:memory t=memory s)as Mem;pose proof(f_equal snd D:globals t=globals s)as Gl.
split;[unfold Yo;rewrite Gl;exact H|split;[rewrite Gl;exact Name|split;[exact Floor|split;[exact Bounds|split]]]].
- exact(builder_index_transport s t hp tab 20 24 segments(fun _ p=>records p)Mem Dom Byte I).
- eapply YaF2;[exact Cat|lia|intros b len S;exact(proj2(proj2(Bounds b len S)))|auto|intros b len a S C;rewrite Mem;reflexivity].
Qed.
Definition Yaoh(records:word 64->Prop)(zones:YzA) (buf:word 64)n:=
(forall ad,records ad ->YS ad 40 buf n) /\forall ad k p len,records ad ->zones ad k p len ->YS p len buf n.
Lemma Ydl6 {F}(s t:state 64 F)hp tab segments records zones buf:
mapped s ->YcF s hp tab segments records zones ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->YdA s t(w2n buf)52 ->
Ywc segments buf 52 ->Yaoh records zones buf 52 ->
YcF t hp tab segments records zones.
Proof.
intros M Dir Gl Dom Byte Keep Cover(Rows & Away).
refine(proj1(YfAu s t hp hp tab segments segments records zones(fun b len=>b=buf /\len=52)Dir M Dom Byte
ltac:(unfold Yo;rewrite Gl;exact(proj1 Dir)) (N.le_refl _) (or_introl eq_refl)ltac:(rewrite Gl;reflexivity)_ _ _ _)).
- intros x B Out;apply Keep;exact(Out buf 52(conj eq_refl eq_refl)).
- intros b len(-> & ->);exact Cover.
- intros ad b len R(-> & ->);exact(Rows ad R).
- intros ad k p len b n A Z(-> & ->);exact(Away ad k p len A Z).
Qed.
End Qpv.

Module QSj.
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
Import QRt.
Open Scope N_scope.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Import QbT QfS Qii QdV QCp.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QaD7 QIu Qlw Qdp Qazi.
Local Abbreviation item_body:=(Yh guestFn_htab_item).
Import Q3o QRt.
Import Qac Qcb.
Import QbW QcV.
Definition YRt {F}(s:state 64 F)bs pl rows n bo arr tx log builder r:=
Yj s tx 16=Word(Yv r) /\
exists hp old fresh,List.Forall2(YaP s bs)(block_rows++[YaC])old /\
List.Forall2(YaP s tx)tx_rows fresh /\
YdC s hp(Yda(Ybp bs pl rows n log bo arr builder tx)tx)(old++fresh) /\
List.In r fresh.

Definition YJ8 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder:=
forall r,YRt s bs pl rows n bo arr tx log builder r ->
YRt t bs pl rows n bo arr tx log builder r.

Lemma Yazx {F}(s:state 64 F)hp bs pl rows n bo arr tx log builder old fresh r:
YRt s bs pl rows n bo arr tx log builder r ->
List.Forall2(YaP s bs)(block_rows++[YaC])old ->
List.Forall2(YaP s tx)tx_rows fresh ->
YdC s hp(Yda(Ybp bs pl rows n log bo arr builder tx)tx)(old++fresh) ->
List.In r fresh.
Proof.
intros(_ & h & os & fs & B & Y & Group & In)Bl Tx Gr.
destruct(Ypk s h hp bs tx _ _ os fs old fresh _ _ B Y Group Bl Tx Gr)as(<- & <-).
exact In.
Qed.

Lemma YhvO {F}(s:state 64 F)hp bs pl rows n bo arr tx log builder old fresh r:
List.Forall2(YaP s bs)(block_rows++[YaC])old ->
List.Forall2(YaP s tx)tx_rows fresh ->
YdC s hp(Yda(Ybp bs pl rows n log bo arr builder tx)tx)(old++fresh) ->
List.In r(old++fresh) ->Yj s tx 16=Word(Yv r) ->
YRt s bs pl rows n bo arr tx log builder r.
Proof.
intros B T G InR Slot.
assert(Row:List.In(Build_record_table 16 20 24 32)tx_rows)by(right;left;reflexivity).
destruct(Ybg s tx tx_rows fresh _ T Row)as(pre & q & post & Cut & ((_ & SlotQ) & _)).
assert(InQ:List.In q fresh)by(rewrite Cut;apply in_or_app;right;left;reflexivity).
assert(E:Yv r=Yv q).
{ change(Yj s tx 16=Word(Yv q))in SlotQ;congruence. }
pose proof(proj1(proj1 G r InR))as R.
pose proof(proj1(proj1 G q(in_or_app _ _ _(or_intror InQ))))as Q.
pose proof(Ya6 s hp hp r q(YaO s hp r R)
(YaO s hp q Q)E)as ->.
split;[exact Slot|exists hp,old,fresh;exact(conj B(conj T(conj G InQ)))].
Qed.

Lemma Yd8a {F}(s t:state 64 F)tx:
w2n tx+72<=dimword 64 ->Yne s t tx 72 ->
Yj t tx 16=Yj s tx 16.
Proof.
intros Fit(_ & Keep);unfold Yj;apply Keep.
unfold YA;rewrite Yq by lia;lia.
Qed.

Lemma YfmO {F}(s t:state 64 F)hp top bs pl rows n bo arr tx log builder old fresh:
List.Forall2(YaP s bs)(block_rows++[YaC])old ->
List.Forall2(YaP s tx)tx_rows fresh ->
YdC s hp(Yda(Ybp bs pl rows n log bo arr builder tx)tx)(old++fresh) ->
List.Forall2(YaP t bs)(block_rows++[YaC])old ->
List.Forall2(YaP t tx)tx_rows fresh ->
YdC t top(Yda(Ybp bs pl rows n log bo arr builder tx)tx)(old++fresh) ->
Yj t tx 16=Yj s tx 16 ->
YJ8 s t bs pl rows n bo arr tx log builder.
Proof.
intros B T G B' T' G' Word r Member.
pose proof(Yazx s hp bs pl rows n bo arr tx log builder old fresh r Member B T G)as InR.
split;[rewrite Word;exact(proj1 Member)|exists top,old,fresh;exact(conj B'(conj T'(conj G' InR)))].
Qed.

Lemma Ybaj {F}(s t:state 64 F)hp top bs pl rows n bo arr tx log builder old fresh:
let owns:=Yda(Ybp bs pl rows n log bo arr builder tx)tx in
List.Forall2(YaP s bs)(block_rows++[YaC])old ->
List.Forall2(YaP s tx)tx_rows fresh ->YdC s hp owns(old++fresh) ->
w2n hp<=w2n top ->w2n bs+80<=dimword 64 ->w2n tx+72<=dimword 64 ->
memaddrs t=memaddrs s ->be t=be s ->Yne s t bs 80 ->Yne s t tx 72 ->
(forall r b len a,List.In r(old++fresh) ->YV r b len ->YA b len a ->memory t a=memory s a) ->
List.Forall2(YaP t bs)(block_rows++[YaC])old /\
List.Forall2(YaP t tx)tx_rows fresh /\YdC t top owns(old++fresh).
Proof.
intros owns Block Tx Group Larger BF TF Dom Byte Bs TxF Keep;split.
- apply(transfer_table_bindings s t bs _ _ 80 BF);[|exact Bs|exact Block].
intros r InR;apply in_app_or in InR as[I|[<-|[]]];[exact(Yif _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 TF);[|exact TxF|exact Tx].
intros r InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity || (vm_compute;discriminate).
+ exact(YwA s t hp top owns _ Group Larger Dom Byte Keep).
Qed.

Lemma YhvP {F}(s:state 64 F)bs pl rows n bo arr tx log builder r:
YRt s bs pl rows n bo arr tx log builder r ->Yas r=20.
Proof.
intros(Slot & hp & old & fresh & B & T & G & InR).
assert(Row:List.In(Build_record_table 16 20 24 32)tx_rows)by(right;left;reflexivity).
destruct(Ybg s tx tx_rows fresh _ T Row)as(pre & q & post & Cut & ((_ & SlotQ) & Width & _)).
assert(InQ:List.In q fresh)by(rewrite Cut;apply in_or_app;right;left;reflexivity).
assert(E:Yv r=Yv q).
{ change(Yj s tx 16=Word(Yv q))in SlotQ;congruence. }
pose proof(proj1(proj1 G r(in_or_app _ _ _(or_intror InR))))as R.
pose proof(proj1(proj1 G q(in_or_app _ _ _(or_intror InQ))))as Q.
now rewrite(Ya6 s hp hp r q(YaO s hp r R)
(YaO s hp q Q)E).
Qed.

Lemma YbTk {F}(s t:state 64 F)bs pl rows n bo arr tx log builder:
Yl t=Yl s ->YJ8 s t bs pl rows n bo arr tx log builder.
Proof.
intros Frame r R;change(YRt(Yl t)bs pl rows n bo arr tx log builder r).
now rewrite Frame.
Qed.
End QSj.

Module QjO.
Import Qas.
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
Import Qbll QiI QdJ QjG Qc4 QgC Qpv Qxe QxM Qew Qah QzI QmA.
Import QSj.
Definition Ytz segments records zones r:=
forall b len,YV r b len ->Ywc segments b len /\Yaoh records zones b len.
Definition Yvu(segments:word 64->N->Prop)(hp stop:word 64):=
if decide(w2n hp+24<=w2n stop)then YoK segments hp stop else segments.
Theorem YhWF {F}(s t:state 64 F)hp directory segments records zones bs pl rows n bo arr tx log builder(in_block:bool)row tab key value ret(external:word 64->N->Prop):
let owns:=Yda(Ybp bs pl rows n log bo arr builder tx)tx in
YcF s hp directory segments records zones ->
YaV s bs pl rows n bo arr tx log builder ->List.In row(if in_block then block_rows++[YaC]else tx_rows) ->
Yj s(if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall h old fresh,List.Forall2(YaP s bs)(block_rows++[YaC])old ->List.Forall2(YaP s tx)tx_rows fresh ->YdC s h owns(old++fresh) ->
forall a,Yct key(record_key_size row)a ->exists b len,(owns b len \/external b len \/exists q,List.In q(old++fresh) /\Yv q<>tab /\YV q b len) /\YA b len a) ->
(forall b len,external b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
(forall h old fresh,Yo s h ->List.Forall2(YaP s bs)(block_rows++[YaC])old ->
List.Forall2(YaP s tx)tx_rows fresh ->YdC s h owns(old++fresh) ->
forall item,List.In item(old++fresh) ->Yat external item) ->
(forall old fresh,List.Forall2(YaP s bs)(block_rows++[YaC])old ->List.Forall2(YaP s tx)tx_rows fresh ->YdC s hp owns(old++fresh) ->
forall item,List.In item(old++fresh) ->Ytz segments records zones item) ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists top,let more:=Yvu segments hp top in w2n hp<=w2n top /\YoA hp segments records zones more records zones /\YcF t top directory more records zones /\
exists os fs,List.Forall2(YaP t bs)(block_rows++[YaC])os /\List.Forall2(YaP t tx)tx_rows fs /\YdC t top owns(os++fs) /\
(forall xs ys,List.Forall2(YaP s bs)(block_rows++[YaC])xs ->List.Forall2(YaP s tx)tx_rows ys ->YdC s hp owns(xs++ys) ->
(forall q,List.In q(os++fs) ->exists r,List.In r(xs++ys) /\Yv q=Yv r /\(q=r \/w2n hp<=w2n(array_keys(table_arrays_at q)))) /\
(forall r,List.In r(xs++ys) ->Yv r<>tab ->List.In r(os++fs))) /\
Yj t tx 16=Yj s tx 16 /\
(forall r,List.In r(os++fs) ->Yat external r) /\
(forall b len a,external b len ->YA b len a ->memory t a=memory s a) /\
(forall b len a,Yea s hp directory segments records zones b len ->
YA b len a ->memory t a=memory s a).
Proof.
intros owns Dir G Member Slot M T K V Fit Query BoundsExternal ApartExternal Sep Run;pose proof Dir as(H & Name & Floor & Bounds & I & Cat).
set(extra:=fun b len=>Yea s hp directory segments records zones b len \/external b len).
assert(Size:forall h,Yo s h ->forall b len,extra b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n h).
{ intros h P b len[Piece|Ext];unfold Yo in H,P;rewrite H in P;injection P as <-.
- exact(YmL s hp directory segments records zones Dir b len Piece).
- exact(BoundsExternal b len Ext). }
assert(Apart:forall h old fresh,Yo s h -> List.Forall2(YaP s bs)(block_rows++[YaC])old ->List.Forall2(YaP s tx)tx_rows fresh ->
YdC s h owns(old++fresh) ->forall item,List.In item(old++fresh) ->Yat extra item).
{ intros h old fresh P B Y Group item In b len c k[Piece|Ext]Seg.
2:{ exact(ApartExternal h old fresh P B Y Group item In b len c k Ext Seg). }
unfold Yo in P;rewrite H in P;injection P as <-.
destruct(Sep old fresh B Y Group item In c k Seg)as(Cov & Ra & Za).
exact(YA7 s hp directory segments records zones c k Cat Cov Ra Za b len Piece). }
assert(ExtendedQuery:forall h xs ys,List.Forall2(YaP s bs)(block_rows++[YaC])xs ->
List.Forall2(YaP s tx)tx_rows ys ->YdC s h owns(xs++ys) ->
forall a,Yct key(record_key_size row)a ->exists b len,(owns b len \/extra b len \/
exists q,List.In q(xs++ys) /\Yv q<>tab /\YV q b len) /\YA b len a).
{ intros h xs ys X Z All a Q;destruct(Query h xs ys X Z All a Q)as(b & len & R & W).
exists b,len;split;[unfold extra;tauto|exact W]. }
destruct(Qbll.YcRj s t bs pl rows n bo arr tx log builder in_block row tab key value ret extra G Member Slot M T K V Fit ExtendedQuery Size Apart Run)
as(top & os & fs & P & Align & Hi & Bl & Tx & Group & Grow & Keep & Origin).
pose proof(Grow hp H)as Grows.
set(more:=Yvu segments hp top).
assert(Shape:more=segments \/(more=YoK segments hp top /\w2n hp+24<=w2n top))by(unfold more,Yvu;destruct(decide _);auto).
exists top;fold more;split;[exact Grows|split].
- split;[intros b len S;destruct Shape as[->|(-> & _)];[exact S|left;exact S]|split;[auto|intros b len R;left;exact R]].
- split.
2:{ exists os,fs;split;[exact Bl|split;[exact Tx|split]].
- split;[|exact(proj2 Group)];intros item In;destruct(proj1 Group item In)as(Rdy & Away);split;[exact Rdy|intros b len c k O Seg;exact(Away b len c k(or_introl O)Seg)].
- split;[intros xs ys B Y Gr;exact(Origin hp xs ys H B Y Gr)|].
pose proof G as(h & _ & _ & Ptr & _ & _ & _ & TxFit & _).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
split.
+ apply(Yd8a s t tx ltac:(pose proof(w2n_lt hp);lia)).
split;[exact(proj1(evaluate_invariants _ _ _ _ Run))|].
intros a Cell;apply(Keep tx 72 a);[left;right;auto|exact Cell].
+ split.
* intros q In b len c k Ext Seg;exact(proj2(proj1 Group q In)b len c k(or_intror(or_intror Ext))Seg).
* split.
-- intros b len a Ext W;exact(Keep b len a(or_intror(or_intror Ext))W).
-- intros b len a D W;exact(Keep b len a(or_intror(or_introl D))W). }
refine(YoN s t hp top directory segments more records zones Dir M(proj1(evaluate_invariants _ _ _ _ Run))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))P Grows Shape _ _).
+ exact(Yao _ _(proj1 accounts_key_preserved)(Yh guestFn_htab_set,s)(proj1 M)eq_refl _ _ Run).
+ intros b len Seg a C;exact(Keep b len a(or_intror(or_introl Seg))C).
Qed.
End QjO.

Module QeU.
Import Qas.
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
Import Qjx QfE Qao Qcu QcA Qdw Qcm QfN QfW Qcs Qcp Qjk.
Import alignment.
Import QjW Qbc.
Import Qf8 QjO Qcb.
Import QSj.
Definition Yla {F}(s:state 64 F)hp bs pl rows n bo arr tx log builder segments records zones:=
exists old fresh,List.Forall2(YaP s bs)(block_rows++[YaC])old /\
List.Forall2(YaP s tx)tx_rows fresh /\YdC s hp(Yda(Ybp bs pl rows n log bo arr builder tx)tx)(old++fresh) /\
forall item,List.In item(old++fresh) ->Ytz segments records zones item.
Theorem Ya2R {F}(s t:state 64 F)hp bs pl rows n bo arr tx log builder segments records zones:
let buf:=YE bs in
Yla s hp bs pl rows n bo arr tx log builder segments records zones ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->w2n tx+72<=w2n hp ->
memaddrs t=memaddrs s ->be t=be s ->YdA s t(w2n buf)52 ->
Yla t hp bs pl rows n bo arr tx log builder segments records zones /\YJ8 s t bs pl rows n bo arr tx log builder.
Proof.
intros buf(old & fresh & Block & Tx & Gr & Sep)Lo End High Dom Byte W.
assert(Bs:Yne s t bs 80)by(split;[exact Dom|intros a[L E];apply W;left;lia]).
assert(TxFrame:Yne s t tx 72)by(split;[exact Dom|intros a[L E];apply W;right;lia]).
assert(Fit:w2n tx+72<=dimword 64)by(pose proof(w2n_lt hp);lia).
assert(Keep:forall r b len a,List.In r(old++fresh) ->YV r b len ->YA b len a ->memory t a=memory s a).
{ intros r b len a R Sg[L E];destruct(proj1 Gr r R)as(Ready & Away).
specialize(Away buf 64 b len(active_key_region bs pl rows n bo arr tx log builder)Sg).
unfold YS in Away;apply W;lia. }
destruct(Ybaj s t hp hp bs pl rows n bo arr tx log builder old fresh Block Tx Gr(N.le_refl _)ltac:(lia)Fit Dom Byte Bs TxFrame Keep)
as(B & T & Group).
split;[exists old,fresh;exact(conj B(conj T(conj Group Sep)))|].
exact(YfmO s t hp hp bs pl rows n bo arr tx log builder old fresh Block Tx Gr B T Group(Yd8a s t tx Fit TxFrame)).
Qed.

Theorem YegH {F}(s t:state 64 F)hp bs pl rows n bo arr tx log builder segments records zones:
let buf:=YE bs in
Yla s hp bs pl rows n bo arr tx log builder segments records zones ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->w2n tx+72<=w2n hp ->
memaddrs t=memaddrs s ->be t=be s ->YdA s t(w2n buf)52 ->
Yla t hp bs pl rows n bo arr tx log builder segments records zones.
Proof.
intros buf Snap Lo End Fit Dom Byte W.
exact(proj1(Ya2R s t hp bs pl rows n bo arr tx log builder segments records zones Snap Lo End Fit Dom Byte W)).
Qed.
End QeU.

Module Qd2.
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
Import Qjx QfE Qao Qcu QcA Qdw Qcm QfN QfW Qcs Qcp Qjk.
Import alignment.
Import QjW Qbc.
Import Qf8 QjO Qcb.
Import QeU QgC QmA.
Import Qpv QbT QIu Qc4 QaL Qdk.
Definition Ycr segments records zones b len:=
Ywc segments b len /\Yaoh records zones b len.

Lemma YVE hp segments records zones more rs zs b len:
Ycr segments records zones b len ->
w2n b+len<=w2n hp ->YoA hp segments records zones more rs zs ->
Ycr more rs zs b len.
Proof.
intros((p & n & P & L & U) & RecordApart & ListApart)End(Ext & Records & Regions);split;[exists p,n;auto|split].
- intros ad A;destruct(Records ad A);[apply RecordApart;assumption|right;lia].
- intros ad k q cap A Q;destruct(Regions q cap ltac:(exists ad,k;auto))as[(peer & j & Old & S)|Low];[exact(ListApart peer j q cap Old S)|right;lia].
Qed.
Lemma YegI {F}(s:state 64 F)hp bs pl rows n bo arr tx log builder segments records zones key width:
Yla s hp bs pl rows n bo arr tx log builder segments records zones ->
YvI s bs pl rows n bo arr tx log builder key width ->
forall a,Yct key width a ->exists b len,segments b len /\YA b len a.
Proof.
intros(old & fresh & B & Y & Group & Sep)Words a Query.
destruct(Words hp old fresh B Y Group a Query)as(r & b & len & R & Seg & Cell).
assert(In:List.In r(old++fresh))by(apply in_or_app;right;exact R).
destruct(Sep r In b len Seg)as((p & cap & P & L & U) & _).
exists p,cap;split;[exact P|unfold YA in *;lia].
Qed.
Lemma YaMP segments records zones b len a:
Ycr segments records zones b len ->YA b len a ->
(exists p n,segments p n /\YA p n a) /\
(forall p n,YJH records zones p n ->QrJ.outside_bytes a p n).
Proof.
intros((p & n & P & L & U) & _ & Z)Cell;split.
- exists p,n;split;[exact P|unfold YA in *;lia].
- intros q cap(ad & k & A & Own);destruct(Z ad k q cap A Own);
unfold YA in Cell;unfold QrJ.outside_bytes;[right|left];lia.
Qed.
End Qd2.

Module QlC.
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
Import QRt.
Open Scope N_scope.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Import QbT QfS Qii QdV QCp.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QaD7 QIu Qlw Qdp Qazi.
Local Abbreviation item_body:=(Yh guestFn_htab_item).
Import Q3o QRt.
Import Qac Qcb.
Import QhW Q1P Qc4 QdU QjO Qd2 QmA Qc9 QbM Qaz Qan.
Import Parameters.
Definition Y0K {F}(s:state 64 F)hp bs segments records zones:=
(forall items,List.Forall2(YaP s bs)(block_rows++[YaC])items ->
(forall r,List.In r items ->Yay s hp r) ->
forall r,List.In r items ->Ytz segments records zones r) /\
(forall r,FLOOKUP(globals s)(Yae false)=Some(ValWord(Yv r)) ->
Yay s hp r ->Ytz segments records zones r).

Lemma Ytb {F}(s:state 64 F)hp r:
Yay s hp r ->forall b len,YV r b len ->w2n(Yv r)<=w2n b.
Proof.
intros(_ & _ & _ & _ & _ & _ & _ & _ & Shape)b len Segment.
assert(L:exists pos,YdP s(Yv r)(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))
(array_order(table_arrays_at r))pos(Yas r)(table_stride r)(YcT(table_arrays_at r))).
{ destruct Shape as[(Lay & _)|(p & n & ((Lay & _) & _) & _)];eauto. }
destruct L as(pos & (F0 & N0 & O0) & K0 & K1 & _).
destruct Segment as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
Qed.

Theorem YgFK {F}(s:state 64 F)bs pl rows n bo arr:
sourceBase<=w2n bs ->w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n arr ->
YEJ s bs pl rows n bo arr ->
exists hp directory last buf,
let parts:=Y3d directory last hp in
YcF s hp directory parts(fun _=>False)(fun _ _ _ _=>False) /\
Yvr directory(fun _=>False)(fun _ _ _ _=>False)(w2n arr+128) /\
w2n arr+128<=w2n hp /\
FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord buf) /\
Y0K s hp bs parts(fun _=>False)(fun _ _ _ _=>False) /\
Ycr parts(fun _=>False)(fun _ _ _ _=>False)bs 80 /\
Ycr parts(fun _=>False)(fun _ _ _ _=>False)buf 64 /\
Ycr parts(fun _=>False)(fun _ _ _ _=>False)(YE bs)52 /\
forall cell,w2n YF<=w2n cell ->w2n cell+8<=w2n bs ->
Ycr parts(fun _=>False)(fun _ _ _ _=>False)cell 8.
Proof.
intros Low Before KeyEnd(hp & log & directory & buf & items & H & Journal & Buf & Built & Place & Fit & Rows & Group & Unique & Bounds).
destruct(YeAF s directory buf hp Built ltac:(lia))as(last & Name & Index & Gap & After & Empty).
set(parts:=Y3d directory last hp).
assert(Located:88<=w2n directory /\w2n arr+128<=w2n hp)by(unfold sourceBase in Low;lia).
assert(Protected:forall b len,parts b len ->Ycr parts(fun _=>False)(fun _ _ _ _=>False)b len).
{ intros b len Seg;split;[exists b,len;split;[exact Seg|lia]|split;intros;contradiction]. }
exists hp,directory,last,buf;fold parts.
split.
- split;[exact H|split;[exact Name|split;[exact(proj1 Located)|split]]].
+ intros b len(L & S & E & _);auto.
+ split;[left;exact Empty|constructor;intros;contradiction].
- split;[split;[exact Place|split;intros;contradiction]|].
split;[exact(proj2 Located)|split;[exact Buf|split]].
+ split.
* intros old B R;destruct(Yt9 s hp hp bs _ items old Rows B
(fun r In=>proj1(proj1 Group r In))R).
intros r Member b len Segment;apply Protected.
pose proof(proj1 Group r Member)as(Ready & Apart).
pose proof(YgU _ _ _ _ _ _(proj2(proj2(proj2 Ready)))(proj1 Ready)(proj1(proj2(proj2 Ready)))b len Segment)as(Front & Width & End).
assert(S:Ybp bs pl rows n log bo arr directory hp directory(w2n hp-w2n directory)).
{ unfold Ybp;right;right;right;right;left;split;reflexivity. }
pose proof(Apart directory(w2n hp-w2n directory)b len S Segment)as A.
unfold parts,Y3d,YS in *;destruct A;repeat split;try lia.
* intros r Global Ready b len Segment;apply Protected.
assert(Addr:Yv r=last).
{ change(FLOOKUP(globals s)(strlit "bal_idx_accts")=Some(ValWord(Yv r)))in Global.
rewrite Index in Global;injection Global;auto. }
pose proof(Ytb s hp r Ready b len Segment)as Earlier.
pose proof(YgU _ _ _ _ _ _(proj2(proj2(proj2 Ready)))(proj1 Ready)(proj1(proj2(proj2 Ready)))b len Segment)as(Front & Width & End).
rewrite Addr in Earlier.
exact(conj Front(conj Width(conj End(or_intror Earlier)))).
+ split.
* apply Protected;unfold parts,Y3d,sourceBase in *;repeat split;lia.
* split.
-- apply Protected;unfold parts,Y3d;repeat split;lia.
-- split.
++ apply Protected;unfold parts,Y3d;unfold sourceBase in Low;repeat split;lia.
++ intros cell Floor Earlier;split;[|split;intros;contradiction].
exists(n2w 88:word 64),(w2n bs+80-88);change(w2n(n2w 88:word 64))with 88.
change(w2n YF)with 2701132496 in Floor.
unfold parts,Y3d,sourceBase in *;change(w2n(n2w 88:word 64))with 88;repeat split;lia.
Qed.
End QlC.

Module Qrg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QhW QlC Qmu Qbn Qc4 Qa9 Qcb QbW QbM QI9 QZ Qar Qbx QcV QjS Qa4 QaL QbX Qac Qd4 Qad Qbb QaO QbI Qaq QaI QY.
Open Scope N_scope.

Definition Y42 {F}(s t:state 64 F)(hp bs:word64):=
forall a,88<=w2n a ->w2n a+8<=w2n hp ->
w2n a<w2n bs+56 \/w2n bs+72<=w2n a ->memory t a=memory s a.

Local Lemma YeDf {F}(s t:state 64 F)hp top bs r:
Yay s hp r ->w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->
Y42 s t hp bs ->Yat(fun b len=>b=bs /\len=80)r ->Yay t top r.
Proof.
intros R Grow Dom Byte Keep Apart.
pose proof R as(Base & Width & Wide & Content).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
refine(Yfr s t hp top _ _ _(table_lanes r)_ Content Grow Width eq_refl Dom Byte _).
intros b n a S(Lo & Hi).
pose proof(Yc1 s hp r b n R S)as(Lower & End).
pose proof(Apart bs 80 b n(conj eq_refl eq_refl)S)as Away.
unfold YS in Away;unfold sourceBase in Base;apply Keep;lia.
Qed.

Section BlockTables.
Context {F:Type}.
Variables(s t:state 64 F)(hp top bs:word64).
Hypothesis Grow:w2n hp<=w2n top.
Hypothesis Dom:memaddrs t=memaddrs s.
Hypothesis Byte:be t=be s.
Hypothesis Keep:Y42 s t hp bs.
Hypothesis Header:88<=w2n bs /\w2n bs+80<=w2n hp.
Hypothesis BuilderIndex:FLOOKUP(globals t)(Yae false)=FLOOKUP(globals s)(Yae false).

Local Lemma YeDe items:
List.Forall2(YaP s bs)(block_rows++[YaC])items ->
List.Forall2(YaP t bs)(block_rows++[YaC])items.
Proof.
intros Rows.
set(plan:=block_rows++[YaC])in *.
assert(Slots:forall row,List.In row plan ->record_offset row<=48 \/record_offset row=72).
{ unfold plan;intros row H;cbn[block_rows YaC List.app List.In]in H.
repeat destruct H as[<-|H];try(left;reflexivity);try(left;vm_compute;discriminate);try(right;reflexivity);contradiction. }
clearbody plan;induction Rows as[|spec r rest xs((D & Slot) & Width & Stride)Binding IH];[constructor|constructor].
- split;[|exact(conj Width Stride)].
split;[now rewrite Dom|unfold Yj in *;rewrite Keep;[exact Slot| | |]].
all:specialize(Slots spec(or_introl eq_refl));rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- apply IH;intros q In;apply Slots;now right.
Qed.

Local Lemma Yf84 r items:
Yat(YLc bs hp items)r ->
Yat(fun b len=>b=bs /\len=80)r.
Proof.
intros A b len c k(-> & ->)S.
pose proof(A(n2w 88)(w2n bs+80-88)c k(or_introl(conj eq_refl eq_refl))S)as H.
unfold YS in H|-*;change(w2n(n2w 88:word 64))with 88 in H.
pose proof(proj1 Header)as Low;destruct H;[left|right];lia.
Qed.
Theorem Yf0M pl rows n bo arr:
Yo s hp ->Yo t top ->
FLOOKUP(globals t)(strlit "journal")=FLOOKUP(globals s)(strlit "journal") ->
FLOOKUP(globals t)(strlit "bal_key_buf")=FLOOKUP(globals s)(strlit "bal_key_buf") ->
YGz s bs pl rows n bo arr ->YGz t bs pl rows n bo arr.
Proof.
intros H P J K(h & log & buf & items & r & Old & Journal & Buffer & Align & Arr & Fit & Rows & Group & ND & Bounds & Index & Width & Order & Ready & Apart & Scratch).
unfold Yo in H,Old;rewrite H in Old;injection Old as <-.
assert(B:List.Forall2(YaP t bs)(block_rows++[YaC])items).
{ exact(YeDe items Rows). }
assert(G:YdC t top(YB9 bs pl rows n log bo arr buf)items).
{ apply(YwA s t hp top _ items Group Grow Dom Byte).
intros q b len a In S(Lo & Hi).
pose proof(Yc1 s hp q b len(proj1(proj1 Group q In))S)as(Lower & End).
pose proof(proj1(proj1(proj1 Group q In)))as Min.
assert(Seg:YB9 bs pl rows n log bo arr buf bs 80)by(left;auto).
pose proof(proj2(proj1 Group q In)bs 80 b len Seg S)as A.
unfold YS in A;unfold sourceBase in Min;apply Keep;lia. }
exists top,log,buf,items,r;split;[exact P|split;[now rewrite J|split;[now rewrite K|]]].
split;[exact Align|split;[exact Arr|split;[lia|split;[exact B|split;[exact G|split;[exact ND|split]]]]]].
- intros b len Seen;specialize(Bounds b len Seen);lia.
- split;[now rewrite BuilderIndex|].
split;[exact Width|split;[exact Order|split;[exact(YeDf s t hp top bs r Ready Grow Dom Byte Keep(Yf84 r _ Apart))|split;[|exact Scratch]]]].
intros b len c k[Prefix|[(-> & ->)|Peer]]Segment.
+ exact(Apart b len c k(or_introl Prefix)Segment).
+ right;pose proof(Yc1 s hp r c k Ready Segment)as(_ & End);lia.
+ exact(Apart b len c k(or_intror(or_intror Peer))Segment).
Qed.

Theorem Yeu0 pl rows n bo arr segments records zones:
Yo s hp ->YGz s bs pl rows n bo arr ->Y0K s hp bs segments records zones ->
Y0K t top bs segments records zones.
Proof.
intros H(h & log & buf & rows0 & r & Old & Journal & Buffer & Align & Arr & Fit & Rows & Group & ND & Bounds & Index & Width & Order & Ready & Apart & Scratch)
(Peers & IndexView).
unfold Yo in H,Old;rewrite H in Old;injection Old as <-.
assert(B:List.Forall2(YaP t bs)(block_rows++[YaC])rows0)
by(exact(YeDe rows0 Rows)).
assert(R:forall q,List.In q rows0 ->Yay s hp q)by(intros q In;exact(proj1(proj1 Group q In))).
assert(ReadyTop:forall q,List.In q rows0 ->Yay t top q).
{ intros q In;apply(YeDf s t hp top bs q(R q In)Grow Dom Byte Keep).
intros b len d size(-> & ->)S;apply(proj2(proj1 Group q In)bs 80 d size);[left;auto|exact S]. }
split.
- intros other B' R' q In.
assert(Same:other=rows0).
{ exact(Yt9 t top top bs _ other rows0 B' B R'
ReadyTop). }
subst other;exact(Peers rows0 Rows R q In).
- intros q Name Q.
assert(Same:q=r).
{ apply(Ya6 t top top q r(YaO t top q Q)
(YaO t top r(YeDf s t hp top bs r Ready Grow Dom Byte Keep(Yf84 r _ Apart)))).
rewrite BuilderIndex,Index in Name;injection Name as Address;now symmetry. }
subst q;exact(IndexView r Index Ready).
Qed.
End BlockTables.

Lemma Ygtz {F}(s t:state 64 F)hp top bs:
w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->older_words s t hp ->
88<=w2n bs /\w2n bs+80<=w2n hp ->
FLOOKUP(globals t)(Yae false)=FLOOKUP(globals s)(Yae false) ->
forall pl rows n bo arr,Yo s hp ->Yo t top ->
FLOOKUP(globals t)(strlit "journal")=FLOOKUP(globals s)(strlit "journal") ->
FLOOKUP(globals t)(strlit "bal_key_buf")=FLOOKUP(globals s)(strlit "bal_key_buf") ->
YGz s bs pl rows n bo arr ->YGz t bs pl rows n bo arr.
Proof.
intros Grow D B Keep;apply(Yf0M s t hp top bs Grow D B).
intros a L U _;exact(Keep a L U).
Qed.
Lemma Ygtw {F}(s t:state 64 F)hp top bs:
w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->older_words s t hp ->
88<=w2n bs /\w2n bs+80<=w2n hp ->
FLOOKUP(globals t)(Yae false)=FLOOKUP(globals s)(Yae false) ->
forall pl rows n bo arr segments records zones,
Yo s hp ->YGz s bs pl rows n bo arr ->Y0K s hp bs segments records zones ->
Y0K t top bs segments records zones.
Proof.
intros Grow D B Keep;apply(Yeu0 s t hp top bs Grow D B).
intros a L U _;exact(Keep a L U).
Qed.
End Qrg.

Module QL8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QG QQ Qab Qb0 QbJc Qbl Qmb QaY Qac Qam Qbs Qcg QjX QaW Qc0 Q2j Qav Qa5 QaH Qay.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Section TransactionTrace.
Context {F:Type}.
Variable invariant:state 64 F->Prop.
Hypothesis frame_closed:forall s t,Yl t=Yl s ->invariant s ->invariant t.
Variable start:state 64 F.
Variable lower:N.
Hypothesis decoder_returns:forall s t ret,
reached QG.entry_call start Ypd s ->
evaluate(Ypd,s)=(Some(panSem.Return ret),t) ->
lower<=clock t ->invariant s ->invariant t.
Hypothesis transaction_returns:forall s t ret,
reached QG.entry_call start Yar s ->
evaluate(Yar,s)=(Some(panSem.Return ret),t) ->
lower<=clock t ->invariant s ->invariant t.

Lemma YlA3(s t:state 64 F)k e:
evaluate(Assign Local k e,s)=(None,t) ->Yl t=Yl s.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body].
destruct(eval s e);[|discriminate];destruct(is_valid_value _ _ _ _);[|discriminate].
intros[= <-];reflexivity.
Qed.

Lemma YlAH(s t:state 64 F):
mapped start ->reached QG.entry_call start Yaza s ->
evaluate(Yaza,s)=(None,t) ->lower<=clock t ->invariant s ->invariant t.
Proof.
intros M At Run Cut Table;destruct(Ya3 _ _ _ _ Run)as(u & First & Rest).
rewrite evaluate_eqn in First;injection First as <-.
destruct(Ya3 _ _ _ _ Rest)as(v & Call & More).
destruct(Ya3 _ _ _ _ More)as(w & Sk & Advance);rewrite evaluate_eqn in Sk;injection Sk as <-.
assert(Visit:reached QG.entry_call start YLL s)by(eapply reached_child;[eapply reached_child;[exact At|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run]).
assert(NZ:clock s<>0)by(exact(YkY _ _ _ _ Call)).
destruct(YbI _ _ _ _ _ Call Logic.I)as(vs & pc & ls & rt & val & z & Args & Look & Body & _ & ->).
assert(Fn:FLOOKUP Yi(strlit "process_transaction")=Some([(strlit "tx",One);(strlit "index",One)],(Yar,One)))by(vm_compute;reflexivity).
pose proof(Yai s _ _ _ _ _ _ _ _(proj1(path_mapped _ _ _ _ M At))Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in *.
assert(R:reached QG.entry_call start Yar en)by(eapply reached_child;[exact Visit|apply called_run with(rt:=rt);exists vs;auto]).
pose proof(evaluate_clock _ _ _ _ Advance)as C;change(clock t<=clock z)in C.
pose proof(transaction_returns _ _ _ R Body ltac:(lia) (frame_closed s en eq_refl Table))as Z.
apply(frame_closed _ _(YlA3 _ _ _ _ Advance)).
refine(frame_closed z _ _ Z);reflexivity.
Qed.
Lemma Yhi0(s t:state 64 F):
mapped start ->
reached QG.entry_call start Yd1 s ->evaluate(Yd1,s)=(None,t) ->
lower<=clock t ->invariant s ->invariant t.
Proof.
intros M At Run Cut Tab;pose proof(path_mapped _ _ _ _ M At)as Ms.
unfold Yd1 in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate Run].
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:Look;[|discriminate Run].
assert(Fn:FLOOKUP Yi(strlit "decode_transaction")=Some([(strlit "p",One);(strlit "len",One)],(Ypd,One)))by(vm_compute;reflexivity).
pose proof(Yai s _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as ->.
destruct(clock s=?0)eqn:NZ;[discriminate Run|];rewrite fix_clock_evaluate in Run.
set(en:=set_locals ls(dec_clock s))in *.
destruct(evaluate(Ypd,en))as[[r|]z]eqn:Decode;[destruct r|];try discriminate Run.
destruct(_ && _)%bool eqn:Shapes;[|discriminate Run].
lazymatch type of Run with context[evaluate(Yaza,?st)]=>set(cont:=st)in * end.
destruct(evaluate(Yaza,cont))as[o last]eqn:Tail;injection Run as -> <-.
assert(Entry:QJ.entry_call s(strlit "decode_transaction")decode_args Ypd ls rt)
by(exists vs;split;[exact Args|split;[exact Look|apply N.eqb_neq,NZ]]).
assert(D:reached QG.entry_call start Ypd en)by(eapply reached_child;[exact At|apply bound_run with(rt:=rt);exact Entry]).
apply Bool.andb_true_iff in Shapes as[Sh Rt];apply bool_decide_spec in Sh,Rt.
assert(C:reached QG.entry_call start Yaza cont)by(eapply reached_child;[exact At|eapply continuation_run;eassumption]).
change(lower<=clock last)in Cut.
pose proof(evaluate_clock _ _ _ _ Tail)as C1;change(clock last<=clock z)in C1.
pose proof(evaluate_clock _ _ _ _ Decode)as C2.
pose proof(decoder_returns en z _ D Decode ltac:(lia) (frame_closed s en eq_refl Tab))as Tz.
pose proof(YlAH cont last M C Tail Cut(frame_closed z cont eq_refl Tz))as Tl.
refine(frame_closed last _ _ Tl);reflexivity.
Qed.

Lemma YlBz(s t:state 64 F)ds js:
mapped start ->block_transactions s t ds js ->reached QG.entry_call start YeU s ->
lower<=clock t ->invariant s ->invariant t.
Proof.
intros M Trace;induction Trace;intros At Cut Head;[exact Head|].
match goal with G:Yal _ _=true,R:evaluate(Yd1,dec_clock s)=(None,u),
T:block_transactions u t _ _ |- _=>
destruct(YcXa _ _ _ _ At G R)as(Iter & Next);
pose proof(YlBy _ _ _ _ T)as C;
apply IHTrace;[exact Next|exact Cut|];
exact(Yhi0(dec_clock s)u M Iter R ltac:(lia)
(frame_closed s(dec_clock s)eq_refl Head))end.
Qed.

Theorem Yd2u(s t:state 64 F):
mapped start ->reached QG.entry_call start YeU s ->
evaluate(YeU,s)=(None,t) ->lower<=clock t ->invariant s ->invariant t.
Proof.
intros M At Run Cut Head;destruct(YaQ YI YeU s)as(k & K).
destruct(proj2(YhkY _ _ _ _(proj1(path_mapped _ _ _ _ M At))Run K)eq_refl)as(ds & js & Trace & _).
exact(YlBz s t ds js M Trace At Cut Head).
Qed.
End TransactionTrace.
End QL8.

Module Qb7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qc4 QbM QiI QdJ QdU QlC Qrg QhW Qck QM2 QGl Qmb QJ Qad QZ Qau QaN Qai Qac Qd4 QaJ Qan QQ QG QN QT Qaf Qab QcL Qae Qaw Qdc Qah Qby QdT QaS Qp5 QjW QLh.
Open Scope N_scope.

Definition Yinh:=Eval vm_compute in call_closure 5000[] [strlit "decode_transaction"].
Definition YfMT f:=existsb(fun k=>bool_decide(k=f))Yinh.
Definition Yhc:=[strlit "bs";strlit "bo";sk_key;strlit "journal";strlit "journal_cap";
strlit "bal_key_buf";strlit "bal_accounts";Yae false].
Example checked_decoder_catalog_globals:
forallb(fun k=>forallb(Qah.entry_ok k YfMT)(functions guestAst) &&
keeps_key k YfMT Ypd)Yhc=true.
Proof. vm_compute;reflexivity. Qed.

Theorem YbdE {F}(start s t:state 64 F)lower v hp:
mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->
YB QG.entry_call start lower ->lower<=clock s ->reached QG.entry_call start Ypd s ->
Yo s hp ->88<=w2n hp ->evaluate(Ypd,s)=(Some(panSem.Return v),t) ->
exists top,Yo t top /\w2n hp<=w2n top /\w2n top<=w2n Yy /\older_words s t hp /\
(forall k,List.In k Yhc ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
Proof.
intros M B U P Cut At H Low Run.
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(A:Y7 s).
{ refine(YkX YaAD start s Ypd lower decoder_entry_external decoder_entry_after_entry eq_refl eq_refl _ _ _ M B U P eq_refl At Cut).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct A as(base & fp & sp & (Heap & Fp & Sp) & Order).
unfold Yo in H,Heap;rewrite H in Heap;injection Heap as <-.
assert(Ptr:YaL s hp fp sp)by(exact(conj H(conj Fp Sp))).
assert(Word:forall a,w2n a+8<=w2n hp ->
exists top,YaL t top fp sp /\YbK top fp sp /\w2n hp+400<=w2n top /\memory t a=memory s a)
by(intros a Fit;exact(Yau9 s t hp fp sp v a Ms Ptr Order Fit Run)).
assert(Spare:w2n(n2w 0:word 64)+8<=w2n hp)by(change(w2n(n2w 0:word 64))with 0;lia).
destruct(Word(n2w 0)Spare)as(top & Post & Ord & Grow & _).
assert(Top:w2n top<=w2n Yy).
{ change(w2n top<=scratchStart);exact(proj1(proj2 Ord)). }
exists top;split;[exact(proj1 Post)|split;[lia|split;[exact Top|split]]].
- intros a _ Fit;destruct(Word a Fit)as(other & _ & _ & _ & W);exact W.
- intros k In;pose proof checked_decoder_catalog_globals as Keys.
rewrite List.forallb_forall in Keys;specialize(Keys k In);apply Bool.andb_true_iff in Keys as(C & K).
exact(Yao _ _ C(Ypd,s)(proj1 Ms)K _ _ Run).
Qed.

Import Qd2 QeC Qaz QaD QeH Qak Qaq QaI QY Qfy Qpv.
Definition YazS {F}(s:state 64 F)pl rows n bs:=
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\88<=w2n pl /\w2n pl+64<=w2n bs /\
sourceBase<=w2n rows /\w2n rows+44*w2n n<=w2n bs /\Yj s pl 48=Word rows /\Yj s pl 56=Word n.

Definition YbO {F}(s:state 64 F)bo arr pl rows n bs cell:=
YazS s pl rows n bs /\(exists idx,YEB s bo arr idx) /\YGz s bs pl rows n bo arr /\
exists hp directory parts records zones keybuf floor,
YcF s hp directory parts records zones /\
Y0K s hp bs parts records zones /\
Yvr directory records zones floor /\w2n arr+128<=floor<=w2n hp /\
FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord keybuf) /\
w2n(YE bs)+64<=w2n arr+128 /\
Ycr parts records zones bs 80 /\
Ycr parts records zones cell 8 /\
Ycr parts records zones keybuf 64 /\
Ycr parts records zones(YE bs)52.

Theorem Yb65 {F}(s t:state 64 F)bo arr pl rows n bs cell hp top:
mapped s ->Yo s hp ->Yo t top ->w2n hp<=w2n top<=w2n Yy ->
memaddrs t=memaddrs s ->be t=be s ->Y42 s t hp bs ->
(forall k,List.In k Yhc ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
YbO s bo arr pl rows n bs cell ->YbO t bo arr pl rows n bs cell.
Proof.
intros M H P Span Dom Byte Keep Keys
((Bs & PlLow & PlEnd & RLo & REnd & Rows & N) & (idx & Journal) & Index &
h & directory & parts & records & zones & keybuf & floor &
Dir & Views & Address & Floor & Buf & KeyEnd & Block & Cell & Buffer & KeyReg).
unfold Yo in H,P.
pose proof(proj1 Dir)as H';unfold Yo in H';rewrite H in H';injection H' as <-.
destruct(proj1 Block)as(b & len & R & Lo & Hi).
pose proof(proj1(proj2(proj2(proj2 Dir)))b len R)as(_ & _ & Top).
assert(Header:88<=w2n bs /\w2n bs+80<=w2n hp)by(lia).
assert(WordField:forall base off,88<=w2n base ->w2n base+off+8<=w2n hp ->
w2n base+off<w2n bs+56 \/w2n bs+72<=w2n base+off ->
Yj t base off=Yj s base off).
{ intros base off Low End Safe;unfold Yj;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(KeyIndex:FLOOKUP(globals t)(Yae false)=FLOOKUP(globals s)(Yae false))
by(apply Keys;unfold Yhc;cbn[List.In];tauto).
assert(KeyLog:FLOOKUP(globals t)(strlit "journal")=FLOOKUP(globals s)(strlit "journal"))
by(apply Keys;unfold Yhc;cbn[List.In];tauto).
assert(KeyBuf:FLOOKUP(globals t)(strlit "bal_key_buf")=FLOOKUP(globals s)(strlit "bal_key_buf"))
by(apply Keys;unfold Yhc;cbn[List.In];tauto).
assert(KeyBs:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))
by(apply Keys;unfold Yhc;cbn[List.In];tauto).
split.
- split;[now rewrite KeyBs|split;[exact PlLow|split;[exact PlEnd|split;[exact RLo|split;[exact REnd|]]]]].
split;rewrite WordField by lia;assumption.
- split;[|split].
+ destruct Journal as(h0 & key & log & bs0 & tab & H0 & Sk & J & Cap & Low & Before & End & Gap & Out & Read).
unfold Yo in H0;rewrite H in H0;injection H0 as <-.
exists idx,top,key,log,bs0,tab;split;[exact P|].
split;[rewrite Keys by(unfold Yhc;cbn[List.In];tauto);exact Sk|].
split;[now rewrite KeyLog|split;[rewrite Keys by(unfold Yhc;cbn[List.In];tauto);exact Cap|]].
split;[exact Low|split;[exact Before|split;[exact End|split;[exact Gap|split]]]].
* assert(OutRegion:journal_output_regions key log bo arr bo 72)by(left;right;left;auto).
pose proof(proj1(proj2(proj2(proj2(proj2(proj2 Read)))))bo 72 OutRegion)as OutApart.
pose proof(proj1 Read)as BRead;rewrite Bs in BRead;injection BRead as Eq;subst bs0.
unfold YS in OutApart.
destruct Out as(Bo & Width & (q & HQ & Alloc) & Fields);rewrite H in HQ;injection HQ as <-.
assert(BoLow:88<=w2n bo)by(lia).
split;[rewrite Keys by(unfold Yhc;cbn[List.In];tauto);exact Bo|split;[exact Width|split]].
-- exists top;split;[exact P|lia].
-- intros off val In;destruct(Fields off val In)as(Fit & Mem & Value).
assert(Offset:off+8<=72)by(destruct In as[[= <- _]|[[= <- _]|[]]];lia).
split;[exact Fit|split;[now rewrite Dom|rewrite WordField by lia;exact Value]].
* apply(YaNI t hp top bs0 tab _);[|exact(proj1 Span)].
apply(Ydj0 s t hp bs0 tab _ Read KeyBs Dom Byte).
pose proof Read as(B & _ & FloorBs & _).
rewrite Bs in B;injection B as <-.
intros a Lower EndAddr;apply Keep;lia.
+ exact(Yf0M s t hp top bs(proj1 Span)Dom Byte Keep Header KeyIndex
pl rows n bo arr H P KeyLog KeyBuf Index).
+ exists top,directory,parts,records,zones,keybuf,floor;split.
* refine(YoN s t hp top directory parts parts records zones Dir M Dom Byte P
(proj1 Span)(or_introl eq_refl)_ _).
-- apply Keys;unfold Yhc;cbn[List.In];tauto.
-- intros base size Part a(Begin & End).
pose proof(YmL s hp directory parts records zones Dir base size Part)as(Low & _ & Last).
pose proof(YA7 s hp directory parts records zones bs 80(proj2(proj2(proj2(proj2(proj2 Dir)))))
(proj1 Block)(proj1(proj2 Block))(proj2(proj2 Block))base size Part)as Apart.
unfold YS in Apart;apply Keep;lia.
* split.
-- exact(Yeu0 s t hp top bs(proj1 Span)Dom Byte Keep Header KeyIndex
pl rows n bo arr parts records zones H Index Views).
-- split;[exact Address|split;[lia|split;[now rewrite KeyBuf|auto]]].
Qed.

Lemma Ycwp {F}(s t:state 64 F)bo arr pl rows n bs cell hp top:
mapped s ->Yo s hp ->Yo t top ->w2n hp<=w2n top<=w2n Yy ->
memaddrs t=memaddrs s ->be t=be s ->older_words s t hp ->
(forall k,List.In k Yhc ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
YbO s bo arr pl rows n bs cell ->YbO t bo arr pl rows n bs cell.
Proof.
intros M H P Span Dom Byte Keep.
apply(Yb65 s t bo arr pl rows n bs cell hp top M H P Span Dom Byte).
intros a L U _;exact(Keep a L U).
Qed.

Theorem YcNI {F}(start s t:state 64 F)lower v bo arr pl rows n bs cell:
mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->
YB QG.entry_call start lower ->lower<=clock t ->reached QG.entry_call start Ypd s ->
evaluate(Ypd,s)=(Some(panSem.Return v),t) ->
YbO s bo arr pl rows n bs cell ->YbO t bo arr pl rows n bs cell.
Proof.
intros M B U P Cut At Run Catalog.
pose proof Catalog as(_ & _ & _ & hp & directory & parts & records & zones & keybuf & floor & Dir & _ & _ & Range & _).
pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof(evaluate_clock _ _ _ _ Run)as Clock.
destruct(YbdE start s t lower v hp M B U P ltac:(lia)At(proj1 Dir)ltac:(lia)Run)
as(top & Ptr & Grow & Limit & Words & Keys).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
exact(Ycwp s t bo arr pl rows n bs cell hp top Ms
(proj1 Dir)Ptr(conj Grow Limit)D Byte Words Keys Catalog).
Qed.

Lemma YyQ {F}(s t:state 64 F)bo arr pl rows n bs cell:
mapped s ->Yl t=Yl s ->YbO s bo arr pl rows n bs cell ->
YbO t bo arr pl rows n bs cell.
Proof.
intros M Frame Catalog.
pose proof Catalog as(_ & (idx & Journal) & _ & hp & directory & parts & records & zones & keybuf & floor & Dir & _).
destruct Journal as(h & key & log & owner & tab & H & _ & _ & _ & _ & _ & _ & _ & Out & _).
destruct Out as(_ & _ & (q & Alloc & Range) & _).
pose proof(proj1 Dir)as H';unfold Yo in H,H';rewrite H' in H,Alloc;injection Alloc as <-.
assert(Globals:globals t=globals s)by(exact(f_equal globals Frame)).
apply(Ycwp s t bo arr pl rows n bs cell hp hp M H'
ltac:(unfold Yo;now rewrite Globals) (conj(N.le_refl _)(proj2 Range))
(f_equal memaddrs Frame)(f_equal be Frame)).
- intros a _ _;exact(f_equal(fun x=>memory x a)Frame).
- intros k _;now rewrite Globals.
- exact Catalog.
Qed.
Import QL8 Qb0 Qam.
Theorem YlA4 {F}(start s t:state 64 F)lower bo arr pl rows n bs cell:
mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->
YB QG.entry_call start lower ->
(forall en last v,reached QG.entry_call start Yar en ->
evaluate(Yar,en)=(Some(panSem.Return v),last) ->lower<=clock last ->
YbO en bo arr pl rows n bs cell ->
YbO last bo arr pl rows n bs cell) ->
reached QG.entry_call start YeU s ->evaluate(YeU,s)=(None,t) ->lower<=clock t ->
YbO s bo arr pl rows n bs cell ->YbO t bo arr pl rows n bs cell.
Proof.
intros M B U P Tx At Run Cut Catalog.
set(inv:=fun u:state 64 F=>mapped u /\YbO u bo arr pl rows n bs cell).
assert(Frame:forall u v,Yl v=Yl u ->inv u ->inv v).
{ intros u v Eq(Mu & C);split.
- change(mapped(Yl v));now rewrite Eq.
- exact(YyQ u v bo arr pl rows n bs cell Mu Eq C). }
assert(Decode:forall u v ret,reached QG.entry_call start Ypd u ->
evaluate(Ypd,u)=(Some(panSem.Return ret),v) ->lower<=clock v ->inv u ->inv v).
{ intros u v ret Site Eval Time(Mu & C);split;[exact(YP _ _ _ _ Eval Mu)|].
exact(YcNI start u v lower ret bo arr pl rows n bs cell M B U P Time Site Eval C). }
assert(Body:forall u v ret,reached QG.entry_call start Yar u ->
evaluate(Yar,u)=(Some(panSem.Return ret),v) ->lower<=clock v ->inv u ->inv v).
{ intros u v ret Site Eval Time(Mu & C);split;[exact(YP _ _ _ _ Eval Mu)|exact(Tx u v ret Site Eval Time C)]. }
exact(proj2(Yd2u inv Frame start lower Decode Body s t M At Run Cut
(conj(path_mapped _ _ _ _ M At)Catalog))).
Qed.

Import QjX QdD QF3 Qc1.
Example checked_fresh_catalog_globals:
forallb(fun k=>forallb(Qah.entry_ok k YbHg)(functions guestAst) &&
keeps_key k YbHg Qc1.fresh_tx_call)Yhc=true.
Proof. vm_compute;reflexivity. Qed.

Theorem YaBh {F}(start s t:state 64 F)lower bo arr pl rows n bs cell:
mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->
YB QG.entry_call start lower ->lower<=clock t ->
reached QG.entry_call start Qc1.fresh_tx_call s ->
evaluate(Qc1.fresh_tx_call,s)=(None,t) ->
YbO s bo arr pl rows n bs cell ->YbO t bo arr pl rows n bs cell.
Proof.
intros M B U P Cut At Run Catalog.
pose proof(evaluate_clock _ _ _ _ Run)as Clock.
destruct(YtK start s t lower M B At U P ltac:(lia)Run)
as(hp & H & Ts & _ & Dom & Byte & Keep).
destruct(YMe start s t M B At Run)as(owner & top & _ & _ & Tx & Ptr & _ & Range & _).
rewrite Ts in Tx;injection Tx as <-.
pose proof(path_mapped _ _ _ _ M At)as Ms.
apply(Ycwp s t bo arr pl rows n bs cell hp top Ms H Ptr ltac:(lia)Dom Byte Keep);[|exact Catalog].
intros key In;pose proof checked_fresh_catalog_globals as Keys.
rewrite List.forallb_forall in Keys;specialize(Keys key In);apply Bool.andb_true_iff in Keys as(C & K).
exact(Yao _ _ C(Qc1.fresh_tx_call,s)(proj1 Ms)K _ _ Run).
Qed.
End Qb7.

Module QYa.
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
Import QUa.
Open Scope N_scope.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Import QbT QfS Qii QdV QCp.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QIu Qrx QlY QLU.
Theorem YcJb {F}(s t:state 64 F)bs pl rows n bo arr tx log builder addr cell pins ret:
mapped s ->YaV s bs pl rows n bo arr tx log builder ->
88<=w2n cell ->w2n cell+8<=w2n bs ->YZ2 pins ->YvD s tx pins ->
Ya s(strlit "addr")addr ->w2n addr+20<=dimword 64 ->
YvI s bs pl rows n bo arr tx log builder addr 20 ->
evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
YaV t bs pl rows n bo arr tx log builder /\
forall a,YD5 tx cell pins a ->memory t a=memory s a.
Proof.
intros M G Floor Before Offsets Pins Addr Fit Query Run.
pose proof G as(hp & old & fresh & H & Al & End & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Gr & Bounds).
set(row:=YaC).
assert(Member:List.In row(block_rows++[YaC]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybg s bs _ old row Block Member)as(pre & item & post & _ & (Slot & _)).
destruct(Yoj s t bs(Yv item)ret(proj1 M)Bs Slot Run)as(en & fin & rv & key & Entry & Exit & Input & T & K & V & Body).
unfold Ya in Input,Addr;rewrite Addr in Input;injection Input as <-.
assert(Ge:YaV en bs pl rows n bo arr tx log builder)
by(change(YaV(Yl en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(Se:Yj en bs(record_offset row)=Word(Yv item))
by(change(Yj(Yl en)bs(record_offset row)=Word(Yv item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Q:YvI en bs pl rows n bo arr tx log builder addr 20)
by(change(YvI(Yl en)bs pl rows n bo arr tx log builder addr 20);rewrite Entry;exact Query).
destruct(Yd8m en fin bs pl rows n bo arr tx log builder row(Yv item)addr(n2w 1)rv Me Ge Member Se T K V Fit Q Body)as(New & Words & Counts).
split;[change(YaV(Yl t)bs pl rows n bo arr tx log builder);rewrite Exit;exact New|].
intros a Own;change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry;change(memory fin a=memory en a).
destruct Own as[->|[->|(off & tab & I & [->| ->])]].
- apply(Words(n2w 88)(w2n bs+80-88));[left;right;right;right;right;right;auto|].
unfold YA;change(w2n(n2w 88:word 64))with 88;lia.
- apply(Words tx 72);[right;auto|unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
- pose proof(Ydc3 off(Offsets off tab I))as FitOff.
apply(Words tx 72);[right;auto|unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
- apply(Counts off tab);[exact(Offsets off tab I)|].
change(Yj(Yl en)tx off=Word tab);rewrite Entry;exact(proj2(proj1(Pins off tab I))).
Qed.
End QYa.

Module Qdos.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QJ Qaf Qax Qdc QdF Qfo QbU Qvd Qaa.
Open Scope N_scope.
Local Abbreviation index_body := (Yh guestFn_idx_start_account).
Local Abbreviation account_body := (Yh guestFn_get_pre_tx_account).
Local Abbreviation mark_body := (Yh guestFn_record_pre_state_read).
Local Abbreviation setter := (Yh guestFn_htab_set).
Local Abbreviation witness := (Yh guestFn_ws_get_account_optional).
Definition Yi8G := Eval vm_compute in(call_closure 5000[] [strlit "idx_start_account"]).
Definition Yf8H(f:funname) := existsb(fun g=>bool_decide(g=f))Yi8G.





Section Index.
Context {F:Type}(start:state 64 F)(a:word 64).
Hypothesis Code:code start=Yi.
Definition Yf9b(p:prog 64):=forall u v rv,
reached index_body start p u ->evaluate(p,u)=(Some(panSem.Return rv),v) ->memory v a=memory u a.
Hypothesis SetterKeeps:Yf9b setter.
Hypothesis Read:Yf9b witness.











End Index.
End Qdos.

Module QYh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QT QN QJ Qaf Qaa QG QQ Qaj Qab Qad Qae QcG Qd8 Qax Qct QfN QfW Qcp Qcs Qan Qai Qah QaW Qdos Qvd.
Open Scope N_scope.
Local Abbreviation index_body := (Yh guestFn_idx_start_account).
Local Abbreviation setter := (Yh guestFn_htab_set).
Definition witness_binding(p:prog 64):=match p with
|DecCall _ _ f _ _=>bool_decide(f=strlit "ws_get_account_optional")|_=>false end.
Example index_witness_checked:
forallb(YaE witness_binding Qct.writer_family)(functions guestAst)=true /\
witness_binding after_block_read=true /\YBT index_body=true /\
forallb(Qah.entry_ok YaD Yf8H)(functions guestAst)=true /\
keeps_key YaD Yf8H index_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End QYh.

Module QYF.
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
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Import QbT QfS Qii QdV QCp.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QIu Qrx QlY QLU.
Import SourceSemantics.
Import QYa Qnn QUa QYh Qip Qcp QfN QfW Qai Qan Qcs Qaj QaW.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Theorem YkgZ input ctxt s0 k entry s t bs pl rows n bo arr tx log builder addr nib cell pins lower rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start index_body entry ->reached index_body entry block_lookup_tail s ->
FLOOKUP(globals entry)YaD=Some(ValWord nib) ->w2n nib+64<=w2n cell ->
w2n YF<=w2n cell ->w2n cell+8<=w2n bs ->YZ2 pins ->
YaV s bs pl rows n bo arr tx log builder ->YvD s tx pins ->
Ya s(strlit "addr")addr ->w2n addr+20<=dimword 64 ->YvI s bs pl rows n bo arr tx log builder addr 20 ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(block_lookup_tail,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
YaV t bs pl rows n bo arr tx log builder /\forall a,YD5 tx cell pins a ->memory t a=memory s a.
Proof.
intros D start Root At Nib Nlo Floor Prior Off G Pin Addr Fit Query U P Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YN _ _(proj1 M)_ _ Root)as Ce;pose proof(YN _ _ Ce _ _ At)as Cs.
destruct(YoL block_lookup_tail s s t addr rv(reached_root _ _)Cs Addr Run)
as[Fr|(en & fin & before & last & val & Visit & Eq & Arg & Mark & Back & _ & Reach & Read & Exit)].
- change(YaV(Yl t)bs pl rows n bo arr tx log builder /\forall a,YD5 tx cell pins a ->memory(Yl t)a=memory s a).
rewrite Fr;split;[exact G|reflexivity].
- assert(Low:88<=w2n cell)by(change(w2n YF)with 2701132496 in Floor;lia).
destruct(YcJb en fin bs pl rows n bo arr tx log builder addr cell pins val
(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ At Visit)))
ltac:(change(YaV(Yl en)bs pl rows n bo arr tx log builder);rewrite Eq;exact G)Low Prior Off
ltac:(change(YvD(Yl en)tx pins);rewrite Eq;exact Pin)Arg Fit
ltac:(change(YvI(Yl en)bs pl rows n bo arr tx log builder addr 20);rewrite Eq;exact Query)Mark)as(New & Keep).
assert(Gb:YaV before bs pl rows n bo arr tx log builder)by(change(YaV(Yl before)bs pl rows n bo arr tx log builder);rewrite Back;exact New).
assert(Pb:YvD before tx pins).
{ change(YvD(Yl before)tx pins);rewrite Back;change(YvD fin tx pins).
apply(YaQf en fin tx cell pins);[change(YvD(Yl en)tx pins);rewrite Eq;exact Pin|exact(proj1(evaluate_invariants _ _ _ _ Mark))|exact Keep]. }
pose proof(Yn _ _ _ _ _ _ At Reach)as A;pose proof(Yn _ _ _ _ _ _ Root A)as Full.
destruct index_witness_checked as(_ & _ & _ & Closed & Key).
assert(Nb:FLOOKUP(globals before)YaD=Some(ValWord nib))by(rewrite(proj2(Yam _ _ Closed _ _ _ _ Ce Key A));exact Nib).
assert(Time:lower<=clock last)by(pose proof(YaN _ _ _ _ Reach)as T;rewrite Run,Read in T;cbn[snd]in T;lia).
pose proof(Yazp input ctxt s0 k before last lower bs pl rows n bo arr tx log builder nib rv D Full Nb ltac:(lia)U P Gb ltac:(lia)Read Time)as Gl.
split;[change(YaV(Yl t)bs pl rows n bo arr tx log builder);rewrite Exit;exact Gl|].
pose proof Gb as(hp & xs & ys & H & Al & Max & BL & TL & _).
intros a Owned;destruct(YdL8 before bs pl rows n bo arr tx log builder hp cell pins Gb H Low Prior ltac:(lia)Off
(fun off tab I=>proj2(proj1(Pb off tab I)))a Owned)as(Old & Room).
pose proof(YjH before last a rv(YN _ _(proj1 M)_ _ Full)
(initialized_witness_word input ctxt s0 k before last hp nib a lower rv D Full H Max Room Nb ltac:(lia)ltac:(lia)U P Read Time)Read)as W.
change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Eq.
change(memory last a=memory en a);rewrite W;change(memory(Yl before)a=memory en a);rewrite Back;exact(Keep a Owned).
Qed.
End QYF.

Module QYi.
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
Import QRt.
Open Scope N_scope.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Import QbT QfS Qii QdV QCp.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QaD7 QIu Qlw Qdp Qazi.
Local Abbreviation item_body:=(Yh guestFn_htab_item).
Import Q3o QRt.
Definition YdVw {F}(at_item now:state 64 F)bs pl rows n bo arr tx log builder aw:=
memaddrs at_item=memaddrs now /\Yj now tx 16=Word aw /\
forall hp old fresh r,List.Forall2(YaP now bs)(block_rows++[YaC])old ->
List.Forall2(YaP now tx)tx_rows fresh ->YdC now hp(Yda(YbBS bs pl rows n log bo arr builder tx)tx)(old++fresh) ->
List.In r fresh ->Yv r=aw ->forall b len a,YV r b len ->YA b len a ->memory at_item a=memory now a.
Theorem Yk3m {F}(at_item finish now:state 64 F)bs pl rows n bo arr tx log builder aw ordinal addr value:
Ye5h now bs pl rows n bo arr tx log builder ->
YdVw at_item now bs pl rows n bo arr tx log builder aw ->
Ya at_item(strlit "t")aw ->Ya at_item(strlit "ordinal")ordinal ->
evaluate(item_body,at_item)=(Some(panSem.Return(panSem.RStruct[ValWord(n2w 1);ValWord addr;value])),finish) ->
w2n addr+20<=dimword 64 /\Ye5g now bs pl rows n bo arr tx log builder addr 20.
Proof.
intros G(Dom & Field & Frame)T I Run.
assert(From:forall hp old fresh,List.Forall2(YaP now bs)(block_rows++[YaC])old ->
List.Forall2(YaP now tx)tx_rows fresh ->YdC now hp(Yda(YbBS bs pl rows n log bo arr builder tx)tx)(old++fresh) ->
w2n addr+20<=dimword 64 /\forall x,Yct addr 20 x ->exists r b len,List.In r fresh /\YV r b len /\YA b len x).
{ intros hp old fresh B Tx Gr;set(row:=Build_record_table 16 20 24 32).
assert(Member:List.In row tx_rows)by(right;left;reflexivity).
destruct(Ybg now tx _ fresh row Tx Member)as(xs & r & ys & Eq & (_ & Ptr) & Size & _).
change(Yj now tx 16=Word(Yv r))in Ptr;rewrite Field in Ptr;injection Ptr as Id.
assert(R:List.In r fresh)by(rewrite Eq;apply in_elt).
assert(In:List.In r(old++fresh))by(apply in_or_app;auto).
pose proof(YcR0 now hp r(proj1(proj1 Gr r In))at_item Dom
(Frame hp old fresh r B Tx Gr R(eq_sym Id)))as Classified.
destruct(Ycib at_item finish(Yv r)ordinal _ _ ltac:(now rewrite <-Id)I Classified Run)as[Bad|(key & v & Match & Fit & Words)];[discriminate Bad|].
injection Match as A V;subst key;change(Yas r=20)in Size;rewrite Size in Fit,Words.
split;[exact Fit|intros x Q;destruct(Words x Q)as(b & len & Seg & Cell);exists r,b,len;auto]. }
split;[destruct G as(h & xs & ys & _ & _ & _ & _ & _ & _ & _ & B & Tx & _ & Gr & _);exact(proj1(From h xs ys B Tx Gr))|].
intros hp old fresh B Tx Gr;exact(proj2(From hp old fresh B Tx Gr)).
Qed.
Definition YeTk {F}(item now:state 64 F)bs pl rows n bo arr tx log builder:=
YdVw item now bs pl rows n bo arr tx log builder.
Theorem YlAW {F}(at_item finish now:state 64 F)bs pl rows n bo arr tx log builder aw ordinal addr value:
YaV now bs pl rows n bo arr tx log builder ->
YeTk at_item now bs pl rows n bo arr tx log builder aw ->
Ya at_item(strlit "t")aw ->Ya at_item(strlit "ordinal")ordinal ->
evaluate(item_body,at_item)=(Some(panSem.Return(panSem.RStruct[ValWord(n2w 1);ValWord addr;value])),finish) ->
w2n addr+20<=dimword 64 /\YvI now bs pl rows n bo arr tx log builder addr 20.
Proof. exact(Yk3m at_item finish now bs pl rows n bo arr tx log builder aw ordinal addr value). Qed.
End QYi.

Module QzP.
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
Import QN QT Qaf QJ Qbw QbU QaL QaU Qo2 Qcg QbJ Qav Qap Qaa.

Import Qac QdF.
Local Opaque evaluate Yi.
Local Abbreviation YhC := (Yh guestFn_merge_tx_into_block).

Lemma Yb4E {F} (s t : state 64 F)name body :
FLOOKUP(code s)name = Some([],(body,One)) ->
evaluate(Call(Some(None,None))name[],s) = (None,t) ->
exists u v,
reached(Call(Some(None,None))name[])s body(set_locals FEMPTY(dec_clock s)) /\
evaluate(body,set_locals FEMPTY(dec_clock s)) = (Some(panSem.Return v),u) /\
Yl t = Yl u /\clock t=clock u.
Proof.
intros Decl Run.
assert(Lookup : lookup_code(code s)name([] : list(panSem.v 64)) = Some(body,(FEMPTY,One))).
{ unfold lookup_code. rewrite Decl.
cbn[list.LENGTH list.ZIP List.map fst snd].
assert(Distinct : list.LIST_REL(fun(arg : varname * shape) (value : panSem.v 64) => snd arg = shape_of value) [] [])by constructor.
now rewrite(proj2(bool_decide_spec _)Distinct). }
destruct(YbI _ _ _ _ _ Run Logic.I)
as(vs & p & ls & sh & v & u & Args & Found & Body & _ & ->).
change(Some[] = Some vs)in Args. injection Args as <-.
rewrite Lookup in Found. injection Found as <- <- <-.
assert(Clock : clock s <> 0%N).
{ intro Zero. rewrite evaluate_eqn in Run.
cbn[evaluate_body extra.OPT_MMAP]in Run.
rewrite Lookup,Zero in Run. discriminate. }
exists u,v. split; [|split; [exact Body|split;reflexivity]].
eapply reached_child; [apply reached_root|].
apply(called_run _ _ _ _ _ _ One). exists[]. auto.
Qed.
Theorem Y14 {F}(s t:state 64 F):
code s=Yi ->evaluate(Ybk,s)=(None,t) ->
exists build next en z val,reached Ybk s YbG build /\
evaluate(YbG,build)=(None,next) /\Yl build=Yl s /\
reached Ybk s YhC en /\Yl en=Yl next /\
evaluate(YhC,en)=(Some(panSem.Return val),z) /\Yl t=Yl z /\clock t=clock z.
Proof.
intros C Run;destruct(Yb4E s t(strlit "incorporate_tx_into_block")_ ltac:(rewrite C;exact incorporated_lookup)Run)
as(fin & rv & Site & Body & End & Time).
rewrite incorporation_body_exact in Site,Body.
destruct(Ydl _ _ _ _ _(YlT YbG eq_refl)Body)as(next & Build & Tail).
destruct(Ydl _ _ _ _ _(YlT Y51 eq_refl)Tail)as(last & Merge & Return).
rewrite(YoG _ _ _ Return)in End,Time.
change(Yl t=Yl last)in End;change(clock t=clock last)in Time.
assert(At:reached Ybk s Y51 next).
{ eapply reached_child;[eapply reached_child;[exact Site|apply seq_right_run;exact Build]|apply seq_left_run]. }
destruct(Yb4E next last(strlit "merge_tx_into_block")YhC ltac:(rewrite(YN _ _ C _ _ At);exact merge_root_decl)Merge)
as(z & val & In & Eval & Final & Cl).
exists(set_locals FEMPTY(dec_clock s)),next,(set_locals FEMPTY(dec_clock next)),z,val.
split;[eapply reached_child;[exact Site|apply seq_left_run]|split;[exact Build|split;[reflexivity|split;[exact(Yn _ _ _ _ _ _ At In)|split;[reflexivity|split;[exact Eval|split;congruence]]]]]].
Qed.
End QzP.

Module QAO.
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
Import Qi5 Qjb Qc2 QN QT QJ Qaf Qax QDf QU Qaa QY Qbi.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_merge_tx_into_block).
Import asm.
Import QbhO QUh QaI QCp Qak Qbz.
Import Qbpa QKU Qfo QdF Qav Qbe Qc0.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QWS QaXN QaO QaT QCp Qaq QZ QaB Qav Qah.
Import QhO QJS QagJ QaX QaM Qg1 QpJ QiW QDf.
Import Qcg Qac QzP QZ2 QC4 QTb Qdf.
Theorem YauK {F}(s t:state 64 F):
code s=Yi -> evaluate(YbG,s)=(None,t) ->
exists b mid,reached YbG s(While outer_guard Ydw)b /\
Yl b=Yl s /\evaluate(While outer_guard Ydw,b)=(None,mid) /\
reached YbG s YbX mid /\
(Yo5 mid ->Yl t=Yl mid) /\
exists last ret,evaluate(YbX,mid)=(Some(panSem.Return ret),last) /\
Yl t=Yl last /\clock t=clock last.
Proof.
intros C Run.
destruct(Yb4E s t(strlit "update_builder_from_tx")Yro ltac:(rewrite C;exact builder_decl)Run)as(final & ret & At & Eval & Last & Clock).
rewrite builder_entry_shape in At,Eval;unfold Yamd in At,Eval.
destruct(returning_input_decl _ _ _ _ _ _ _ _ _ At Eval)as(ix & u & _ & A1 & R1 & ->).
destruct(returning_input_decl _ _ _ _ _ _ _ _ _ A1 R1)as(aw & v & _ & A2 & R2 & ->).
rewrite account_scan_shape in A2,R2;unfold YazB in A2,R2.
destruct(returning_input_decl _ _ _ _ _ _ _ _ _ A2 R2)as(cap & z & _ & A3 & R3 & ->).
destruct(returning_input_decl _ _ _ _ _ _ _ _ _ A3 R3)as(i & last & _ & A4 & R4 & ->).
lazymatch type of R4 with evaluate(_,?st)=_=>set(b:=st)in * end.
rewrite evaluate_eqn in R4;cbn[evaluate_body]in R4;rewrite fix_clock_evaluate in R4.
destruct(evaluate(While outer_guard Ydw,b))as[[r|]mid]eqn:Loop in R4.
{ pose proof(YfQ(While outer_guard Ydw)eq_refl _ _ _ Loop)as Bad;injection R4 as -> <-;exact(False_rect _ Bad). }
assert(Here:reached YbG s(While outer_guard Ydw)b)by(eapply reached_child;[exact A4|apply seq_left_run]).
exists b,mid;split;[exact Here|split;[reflexivity|split;[exact Loop|split;[eapply reached_child;[exact A4|apply seq_right_run;exact Loop]|]]]].
split.
- intros(tx & tab & Ts & Slot & Zero);rewrite Last;change(Yl last=Yl mid).
exact(Yiz7 mid last tx tab ret Ts Slot Zero R4).
- exists last,ret;exact(conj R4(conj Last Clock)).
Qed.

Theorem YbSB {F}(s t:state 64 F):
code s=Yi -> evaluate(YbG,s)=(None,t) ->
exists b mid,reached YbG s(While outer_guard Ydw)b /\
Yl b=Yl s /\evaluate(While outer_guard Ydw,b)=(None,mid) /\
reached YbG s YbX mid /\
(Yo5 mid ->Yl t=Yl mid).
Proof.
intros C Run.
destruct(YauK s t C Run)as(b & mid & Reach & Frame & Loop & Tail & Empty & _).
exists b,mid;exact(conj Reach(conj Frame(conj Loop(conj Tail Empty)))).
Qed.
End QAO.

Module Q0p.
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
Import Qi5 Qjb Qc2 QN QT QJ Qaf Qax QDf QU Qaa QY Qbi.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_merge_tx_into_block).
Import asm.
Import QbhO QUh QaI QCp Qak Qbz.
Import Qbpa QKU Qfo QdF Qav Qbe Qc0.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QWS QaXN QaO QaT QCp Qaq QZ QaB Qav Qah.
Import QhO QJS QagJ QaX QaM Qg1 QpJ QiW QDf.
Import Qcg Qac QzP QZ2 QC4 QTb Qdf.
Import QmM Qei QAO Qfo.
Lemma YbBJ {F} root(s:state 64 F)P:
code s=Yi ->YwI root s P(Yvy YOM) ->
YwI root s P account_scan_writer.
Proof.
intros C Updates f vs cmd ls rt Allowed Lookup en fin val Visit Ev Live.
unfold account_scan_writer in Allowed;apply Bool.orb_true_iff in Allowed as[Reader|Writer].
2:{ exact(Updates f vs cmd ls rt Writer Lookup en fin val Visit Ev Live). }
unfold Yvy in Reader;apply existsb_exists in Reader as(name & In & Eq);apply bool_decide_spec in Eq;subst f.
change(List.In name[strlit "htab_item";strlit "memeq";strlit "u256_eq"])in In.
assert(Same:Yl fin=Yl en);[|rewrite Same;exact Live].
destruct In as[<-|[<-|[<-|[]]]].
- lookup_merge_table_body Lookup(Yh guestFn_htab_item);exact(YIJ(Yh guestFn_htab_item)eq_refl en fin _(YN _ _ C _ _ Visit)Ev).
- lookup_merge_table_body Lookup(Yh guestFn_memeq);exact(YZc en fin _(YN _ _ C _ _ Visit)Ev).
- lookup_merge_table_body Lookup(Yh guestFn_u256_eq);exact(YIJ(Yh guestFn_u256_eq)eq_refl en fin _(YN _ _ C _ _ Visit)Ev).
Qed.
End Q0p.

Module Q0q.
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
Import Qi5 Qjb Qc2 QN QT QJ Qaf Qax QDf QU Qaa QY Qbi.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_merge_tx_into_block).
Import asm.
Import QbhO QUh QaI QCp Qak Qbz.
Import Qbpa QKU Qfo QdF Qav Qbe Qc0.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QWS QaXN QaO QaT QCp Qaq QZ QaB Qav Qah.
Import QhO QJS QagJ QaX QaM Qg1 QpJ QiW QDf.
Import Qcg Qac QzP QZ2 QC4 QTb Qdf.
Import QmM Qei QAO Qfo.
Import QbJ Q0p QbX QLU QG QQ.
Definition YlOf {F}(names:list mlstring)(en:state 64 F)bs pl rows n bo arr tx log builder cell pins:=
forall f(vs:list(panSem.v 64))cmd ls rt b u z val,List.In f names ->
lookup_code Yi f vs=Some(cmd,(ls,rt)) ->reached Ybk en YbG b ->reached YbG b cmd u ->evaluate(cmd,u)=(Some(panSem.Return val),z) ->
YaV u bs pl rows n bo arr tx log builder ->YvD u tx pins ->
YaV z bs pl rows n bo arr tx log builder /\
(forall a,YD5 tx cell pins a ->memory z a=memory u a).
Local Abbreviation withdrawal_account_transfers := (YlOf YOM).
End Q0q.

Module QV9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qb4 Qba Qbk Qmv QaU Qah QG Qaa QJ Qaf QN QT.
Theorem YMi input ctxt s0 k sys p u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_withdrawals)sys ->
reached(Yh guestFn_process_withdrawals)sys p u ->installed_key_address u.
Proof.
intros D start Root Later;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct system_tail_dominance_checked as(Closed & Safe & _).
assert(Bad:Ye0 Yd6 YbzY YLF(Yh guestFn_process_withdrawals)=false)by(vm_compute;reflexivity).
destruct(Yft _ _ _ Closed _ _ _ _ C Safe Bad Root)as(q & st & K & Visit & From).
pose proof(Yc9 Yd6 _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(initialized_block_key_address input ctxt s0 k st D Visit)as(bs & B & P).
pose proof(Yn _ _ _ _ _ _ From Later)as Full;pose proof(YN _ _ C _ _ Visit)as Cs.
destruct initialized_tail_checked as(_ & _ & _ & _ & Stable & Keeps & _).
exists bs;split;[rewrite(proj2(Yam _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)Full));exact B|rewrite(proj2(Yam _ _ Keeps _ _ _ _ Cs Stable Full));exact P].
Qed.
End QV9.

Module Qht.
Import Base.
Import words alignment.
Import lemmas.
Import QaO Qbb Qae Qaz.
Open Scope N_scope.

Definition YkVN(r:record_table) : list N :=
let slots:=N.max 2(2*record_half r)+1 in
[88;slots*record_stride r;slots*32;slots*8].
Definition Yedr := List.flat_map YkVN(block_rows++[YaC]).
Definition Yd97 := List.fold_left(fun(p:word 64)n=>Yaa p(n2w n)).
Lemma YhLA bs:
YE bs=Yd97 Yedr(Yaa bs(n2w 80)).
Proof. reflexivity. Qed.

Definition YePc := List.fold_right(fun n total=>n+7+total)0.
Lemma Yex9(p:word 64)n:
w2n p+n+7<dimword 64 ->w2n p+n<=w2n(Yaa p(n2w n))<=w2n p+n+7.
Proof.
intros Room;unfold Yaa;rewrite w2n_align;unfold word_add;rewrite !w2n_n2w.
change(dimword 64)with 18446744073709551616 in *;change(2^3)with 8.
rewrite !N.mod_small by lia.
pose proof(N.div_mod(w2n p+(n+7))8 ltac:(discriminate)).
pose proof(N.mod_lt(w2n p+(n+7))8 ltac:(discriminate));lia.
Qed.
Lemma YhBM sizes(p:word 64): w2n p+YePc sizes<dimword 64 ->
w2n p<=w2n(Yd97 sizes p).
Proof.
revert p;induction sizes as[|n rest IH];intros p Fit;[reflexivity|].
change(w2n p+(n+7+YePc rest)<dimword 64)in Fit.
destruct(Yex9 p n ltac:(lia))as[Lo Hi].
change(w2n p<=w2n(Yd97 rest(Yaa p(n2w n)))).
specialize(IH(Yaa p(n2w n))ltac:(lia));lia.
Qed.
Lemma YlI(bs:word 64): w2n bs<=w2n Yy ->
w2n bs+80<=w2n(YE bs).
Proof.
intros Fit;change(w2n bs<=2952790016)in Fit.
assert(Cost:YePc Yedr < 1000000)by(vm_compute;reflexivity).
rewrite YhLA.
destruct(Yex9 bs 80 ltac:(change(dimword 64)with 18446744073709551616;lia))as[Lo Hi].
pose proof(YhBM Yedr(Yaa bs(n2w 80))ltac:(change(dimword 64)with 18446744073709551616;lia));lia.
Qed.
End Qht.

Module QWb.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QG QN QT QJ Qaf QV9 Qb4 QCp Qht Qaz QbX QLU QcrT QY QQ Qae Qaj Qab Qaa.
Open Scope N_scope.

Lemma Y62 {F}(s:state 64 F)bo arr idx w:
withdrawal_tables s bo arr idx w ->installed_key_address s ->
w_buf w=YE(w_bs w) /\
w2n(w_bs w)+80<=w2n(YE(w_bs w)) /\w2n(YE(w_bs w))+64<=w2n(w_ts w).
Proof.
intros(hp & a & d & e & H & Al & Max & K & J & Cap & B & T & Low & BufEnd & LogEnd & OutEnd & ArrEnd & Before & BEnd & BtEnd & R0 & R1 & R2 & R3 & Rest) (bs & Bs & Key).
rewrite B in Bs;injection Bs as <-;rewrite K in Key;injection Key as Eq.
split;[exact Eq|split;[apply YlI;lia|rewrite <-Eq;lia]].
Qed.
End QWb.

Module QWJ.
Import Base.
Import finite_map.
Import panSem.
Import Ast.
Import Qew Qah Qaa QJ QN QT.
Lemma YaeQ {F}(en u:state 64 F)q:
code en=Yi ->reached(Yh guestFn_process_withdrawals)en q u ->
FLOOKUP(globals u)Ybz=FLOOKUP(globals en)Ybz.
Proof.
intros C At;apply(proj2(Yam _ _(proj1 builder_key_checks)_ _ _ _ C
(eq_refl:keeps_key Ybz YgW(Yh guestFn_process_withdrawals)=true)At)).
Qed.
End QWJ.

Module QaKd.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qac QfI Qag Qcv QJ QT QN.
Open Scope N_scope.
Import Qaf.
Import Qfo.
Import Ast.
Import Qei Qax.
Import string.
Import QagD Qls QdF.
Import Qh3 Qao Qch QDf QU.
Import QLZ QaZ QbB QG.
Local Abbreviation item_body := (Yh guestFn_htab_item).
Import Qag8 QhO Qcg Qaad.
Definition Yb01(p:prog 64):=match p with
|DecCall _ _ f _ _=>bool_decide(f=strlit "idx_start_account")|_=>false end.
Definition Yc73:=match Ydw with DecCall _ _ _ _ q=>q|_=>Skip end.
Definition YdVg:=match Yc73 with Seq p _=>p|_=>Skip end.
Definition YdVi:=match YdVg with If _ p _=>p|_=>Skip end.
Definition YdVh:=match YdVi with Dec _ _ _ q=>q|_=>Skip end.
Definition Ybkz:=match YdVh with Dec _ _ _ q=>q|_=>Skip end.
Definition Ye4V:=[binding_tail;seq_first;conditional_yes;declaration_tail;declaration_tail].
Example scan_index_route_checked:unique_route Ye4V Yb01 Ydw Ybkz.
Proof. vm_compute;repeat split;reflexivity. Qed.


Import QbD Qaa Qdy QcR QaU Qab Qe4.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Definition YcGr(p:prog 64):=match p with
|Dec k _ _(Seq _(Seq _(DecCall _ _ f(Var Global tab::_)_)))=>
bool_decide(k=strlit "kb" /\f=strlit "htab_get" /\tab=strlit "bal_idx_accts")|_=>false end.
Example account_index_caller_checked:YAm YcGr Yl2(YaCu(strlit "idx_start_account")) /\
YWL(strlit "idx_start_account")=[Ybkz] /\
FLOOKUP Yi(strlit "idx_start_account")=Some([(strlit "addr",One)],(index_body,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque guestAst Yi.
Lemma Ye5b {F} scope(initial b en:state 64 F):
excludes_site(YhI YcGr Yl2)(fun _=>true)scope=true ->YcGr scope=false ->code initial=Yi ->reached QG.entry_call initial scope b ->
reached scope b index_body en ->exists caller addr,
reached scope b Ybkz caller /\Ya caller(strlit "addr")addr /\
Ya en(strlit "addr")addr /\Yl en=Yl caller.
Proof.
intros Allowed Off C Root At;destruct account_index_caller_checked as((D & P) & Only & Fn).
pose proof(YN _ _ C _ _ Root)as Cb.
destruct(Ygb _ _ _ D P scope b en index_body Cb Allowed Off At eq_refl)
as(site & caller & Site & _ & [Bad|(f & args & ls & rt & Name & Here & (vs & Args & Look & Tick) & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f.
assert(Mark:invokes_name(strlit "idx_start_account")site=true).
{ destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];reflexivity. }
pose proof(Yc9 _ _ _ _ _ C(Yn _ _ _ _ _ _ Root Site)Mark)as Member.
change(List.In site(YWL(strlit "idx_start_account")))in Member;rewrite Only in Member;destruct Member as[<-|[]].
change(strlit "idx_start_account"=strlit "idx_start_account" /\ [Var Local(strlit "addr")]=args)in Here;destruct Here as[_ <-].
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals caller)(strlit "addr"))as[v|]eqn:Ptr in Args;[injection Args as <-|discriminate Args].
unfold lookup_code in Look;rewrite(YN _ _ Cb _ _ Site),Fn in Look;destruct(_ && _)%bool eqn:Shape in Look;[injection Look as <- <-|discriminate Look].
apply andb_true_iff in Shape as(_ & Rel);apply bool_decide_spec in Rel;inversion Rel as[|q v' aa vv Sh Rest];subst.
destruct(Ye4 v(eq_sym Sh))as[addr ->];exists caller,addr;exact(conj Site(conj Ptr(conj eq_refl eq_refl))).
Qed.
End QaKd.

Module QcW8.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qac QfI Qag Qcv QJ QT QN.
Open Scope N_scope.
Import Qaf.
Import Qfo.
Import Ast.
Import Qei Qax.
Import string.
Import QagD Qls QdF.
Import Qh3 Qao Qch QDf QU.
Import QLZ QaZ QbB QG.
Local Abbreviation item_body := (Yh guestFn_htab_item).
Import Qag8 QhO Qcg Qaad.
Import Qbi QaKd Qvd Q3n QKs Qo2 Qdc QagD Qac Qaa Qew.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Definition YgpG(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "get_pre_tx_account")|_=>false end.
Definition YgpI:=[declaration_tail;seq_second;seq_second;binding_tail;seq_second].
Example account_miss_route:unique_route YgpI YgpG index_body(Yq2 false).
Proof. vm_compute;repeat split;reflexivity. Qed.
Example account_miss_scope:scope_route YgpI YgpG index_body.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition index_tail:=match index_body with Dec _ _ _ p=>p|_=>panLang.Skip end.
Definition Yi8u:=Eval vm_compute in call_closure 5000[] [strlit "idx_start_account"].
Definition YgHr f:=negb(bool_decide(f=strlit "idx_start_account")) &&existsb(fun k=>bool_decide(k=f))Yi8u.
Example index_no_recursion:forallb(YaE YcGr YgHr)(functions guestAst)=true /\
excludes_site YcGr YgHr index_tail=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma Yi8L {F}(s t:state 64 F):code s=Yi ->reached index_body s index_body t ->t=s.
Proof.
intros C At;destruct(Ya5 _ _ _ _ At)as[(_ & ->)|(p & u & Edge & Next)];[reflexivity|].
change(child_run(Dec(strlit "kb")One(Var Global(strlit "bal_key_buf"))index_tail)s p u)in Edge;inversion Edge;subst.
lazymatch type of Next with reached _ ?st _ _=>pose proof(YaT _ _(proj1 index_no_recursion)index_tail st index_body t C(proj2 index_no_recursion)Next)as Bad;discriminate Bad end.
Qed.
Import extra.
Import Qbc Qs5 Qc7 QbN QaM QdF.
Import asm.
Definition YdzZ:=match index_tail with Seq _ q=>q|_=>panLang.Skip end.
Definition Ydz3:=match YdzZ with Seq _ q=>q|_=>panLang.Skip end.
Definition YdzY:=match Ydz3 with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition Ydz2:=match YdzY with Seq p _=>p|_=>panLang.Skip end.
Lemma Yi8I {F}(s t:state 64 F):evaluate(Ydz2,s)=(None,t) ->t=s.
Proof.
change Ydz2 with(@panLang.If 64(Cmp NotEqual(RField 0(Var Local(strlit "m")))(panLang.Const(n2w 0)))(panLang.Return(RField 1(Var Local(strlit "m"))))panLang.Skip).
intro Run;destruct(YpI _ _ _ _ Run)as[(w & _ & _ & Yes)|No];[rewrite evaluate_eqn in Yes;cbn[evaluate_body]in Yes;destruct(eval s _);[destruct(_<=?_)|];discriminate Yes|congruence].
Qed.
Lemma YgLc {F}(initial s t:state 64 F)buf addr:
code initial=Yi ->reached QG.entry_call initial index_body s ->
reached index_body s(Yq2 false)t ->FLOOKUP(globals s)Ybz=Some(ValWord buf) ->
Ya s(strlit "addr")addr ->w2n buf+64<=dimword 64 ->
Ya t(strlit "addr")addr /\YdA s t(w2n buf)64.
Proof.
intros C Root At KB Addr Fit;pose proof(YN _ _ C _ _ Root)as Cs.
destruct(Ybxg _ _ _ _ _ _ _ _ account_miss_route account_miss_scope C Root At)
as(x & X & p1 & y1 & A1 & B1 & p2 & y2 & A2 & B2 & p3 & y3 & A3 & B3 & p4 & y4 & A4 & B4 & p5 & y5 & A5 & B5 & Id & End).
pose proof(Yi8L s x Cs X)as ->.
change(Some index_tail=Some p1)in A1;injection A1 as <-.
change(Some YdzZ=Some p2)in A2;injection A2 as <-.
change(Some Ydz3=Some p3)in A3;injection A3 as <-.
change(Some YdzY=Some p4)in A4;injection A4 as <-.
change(Some(Yq2 false)=Some p5)in A5;injection A5 as <-;subst y5.
assert(C3:code y3=Yi)by(exact(YN _ _ Cs _ _(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _)B1)B2)B3))).
change(child_run(Seq Ydz2(Yq2 false))y4(Yq2 false)t)in B5;inversion B5;subst.
match goal with H:evaluate(Ydz2,_)=(None,_)|-_=>apply Yi8I in H;subst t end.
change(child_run(Dec(strlit "kb")One(Var Global(strlit "bal_key_buf"))index_tail)s index_tail y1)in B1;inversion B1;subst.
lazymatch type of B2 with child_run _ ?st _ _=>change(child_run(Seq YdAb YdzZ)st YdzZ y2)in B2 end;inversion B2;subst.
change(child_run(Seq(Ycpm(strlit "addr")8 20)Ydz3)y2 Ydz3 y3)in B3;inversion B3;subst.
change(child_run(DecCall(strlit "m")(Comb[One;One])(strlit "htab_get")[Var Global(strlit "bal_idx_accts");Var Local(strlit "kb")]YdzY)y3 YdzY y4)in B4;inversion B4;subst.
- match goal with H:QJ.entry_call _ _ _ _ _ _ |- _=>destruct H as(vs & Args & Look & Tick)end.
assert(Fn:FLOOKUP Yi(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C3,Fn in Look;destruct(_ && _)%bool in Look;discriminate Look.
- change(FLOOKUP(globals s)Ybz=Some val)in H5;rewrite KB in H5;injection H5 as <-.
destruct(YKu(set_var(strlit "kb")(ValWord buf)s)y2 buf YdAb(or_introl eq_refl)Cs ltac:(reflexivity)Fit H2)as(L2 & W2).
assert(C2:code y2=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ H2);exact Cs).
assert(K2:Ya y2(strlit "kb")buf)by(unfold Ya;rewrite L2;reflexivity).
destruct(YKu y2 y3 buf _(or_intror(or_introl eq_refl))C2 K2 Fit H3)as(L3 & W3).
destruct H9 as(vs & Args & Look & Tick);rewrite C3 in Look;lookup_merge_table_body Look(Yh guestFn_htab_get).
pose proof(YAJ(set_locals ls(dec_clock y3))u val0 C3 H11)as Fr.
split.
+ unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;change(FLOOKUP(locals y3)(strlit "addr")=Some(ValWord addr)).
rewrite L3,L2;exact Addr.
+ intros a Away;change(memory(Yl u)a=memory s a);rewrite Fr;change(memory y3 a=memory s a).
exact(eq_trans(W3 a Away)(W2 a Away)).
Qed.
End QcW8.

Module QaLJ.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qac QfI Qag Qcv QJ QT QN.
Open Scope N_scope.
Import Qaf.
Import Qfo.
Import Ast.
Import Qei Qax.
Import string.
Import QagD Qls QdF.
Import Qh3 Qao Qch QDf QU.
Import QLZ QaZ QbB QG.
Local Abbreviation item_body := (Yh guestFn_htab_item).
Import Qag8 QhO Qcg Qaad.
Import extra.
Import list.
Import asm.
Import QaKd QbW5 Qazi QbD Qaa.
Definition scan_guard:exp 64:=Cmp NotEqual(RField 0(Var Local(strlit "s"))) (panLang.Const(n2w 0)).
Definition Yk0q:=match Yc73 with Seq _ q=>q|_=>panLang.Skip end.
Lemma Yg1L:Ydw=DecCall(strlit "s")(Comb[One;One;One])(strlit "htab_item")
[Var Local(strlit "aw");Var Local(strlit "i")]Yc73.
Proof. reflexivity. Qed.
Lemma Yk1C {F}(x:state 64 F)body ls rt:
code x=Yi ->QJ.entry_call x(strlit "htab_item")[Var Local(strlit "aw");Var Local(strlit "i")]body ls rt ->
body=item_body /\exists aw i,Ya x(strlit "aw")aw /\FLOOKUP ls(strlit "t")=Some(ValWord aw) /\FLOOKUP ls(strlit "ordinal")=Some(ValWord i).
Proof.
intros C(vs & Args & Look & Tick);cbn[extra.OPT_MMAP eval]in Args.
destruct(FLOOKUP(locals x)(strlit "aw"))as[a|]eqn:A in Args;[|discriminate Args].
destruct(FLOOKUP(locals x)(strlit "i"))as[i|]eqn:I in Args;[injection Args as <-|discriminate Args].
unfold lookup_code in Look;rewrite C,item_decl in Look;destruct(_ && _)%bool eqn:Shape in Look;[injection Look as <- <- <-|discriminate Look].
apply andb_true_iff in Shape as(_ & R);apply bool_decide_spec in R;inversion R;subst;match goal with H:list.LIST_REL _[_] [_] |- _=>inversion H;subst end.
match goal with H:snd(_,One)=shape_of a |- _=>destruct(Ye4 a(eq_sym H))as[aw ->]end.
match goal with H:snd(_,One)=shape_of i |- _=>destruct(Ye4 i(eq_sym H))as[ord ->]end.
split;[reflexivity|exists aw,ord;exact(conj A(conj eq_refl eq_refl))].
Qed.
Lemma YdVx {F} scope(initial b caller:state 64 F)addr:
scope_route Ye4V Yb01 scope ->code initial=Yi ->reached QG.entry_call initial scope b ->
reached scope b Ybkz caller ->Ya caller(strlit "addr")addr ->
exists x en finish aw i value,reached scope b Ydw x /\
Ya x(strlit "aw")aw /\Ya en(strlit "t")aw /\Ya en(strlit "ordinal")i /\
evaluate(item_body,en)=(Some(panSem.Return(panSem.RStruct[ValWord(n2w 1);ValWord addr;value])),finish) /\
Yl en=Yl x /\Yl en=Yl caller.
Proof.
intros Scope C Root Site Key;pose proof(YN _ _ C _ _ Root)as Cb.
destruct(Ybxg _ _ _ _ _ _ _ _ scan_index_route_checked Scope C Root Site)
as(x & X & p1 & y1 & A1 & B1 & p2 & y2 & A2 & B2 & p3 & y3 & A3 & B3 & p4 & y4 & A4 & B4 & p5 & y5 & A5 & B5 & Id & End).
change(Some Yc73=Some p1)in A1;injection A1 as <-.
change(Some YdVg=Some p2)in A2;injection A2 as <-.
change(Some YdVi=Some p3)in A3;injection A3 as <-.
change(Some YdVh=Some p4)in A4;injection A4 as <-.
change(Some Ybkz=Some p5)in A5;injection A5 as <-;subst y5.
change(child_run(Dec(strlit "post")One(RField 2(Var Local(strlit "s")))Ybkz)y4 Ybkz caller)in B5;inversion B5;subst.
change(child_run(Dec(strlit "addr")One(RField 1(Var Local(strlit "s")))YdVh)y3 YdVh y4)in B4;inversion B4;subst.
change(child_run(If scan_guard YdVi panLang.Skip)y2 YdVi y3)in B3;inversion B3;subst.
lazymatch type of B2 with child_run _ ?st _ ?en=>change(child_run(Seq YdVg Yk0q)st YdVg en)in B2 end;inversion B2;subst.
rewrite Yg1L in B1;inversion B1;subst.
- match goal with H:QJ.entry_call _ _ _ _ _ _ |- _=>destruct H as(vs & Args & Look & Tick);
unfold lookup_code in Look;rewrite(YN _ _ Cb _ _ X),item_decl in Look;
destruct(_ && _)%bool in Look;discriminate Look end.
- destruct(Yk1C x _ _ _(YN _ _ Cb _ _ X)H11)as(-> & aw & i & Aw & T & I).
change(Some val0=Some(ValWord addr))in Key;injection Key as ->.
destruct(YcUT _ _ _ H13)as[Empty|(key & value & Fields)].
+ rewrite Empty in H9;cbn[scan_guard eval set_var set_locals locals empty_item]in H9;rewrite FLOOKUP_UPDATE in H9.
injection H9 as <-;discriminate H4.
+ rewrite Fields in H7;cbn[eval set_var set_locals locals]in H7;rewrite FLOOKUP_UPDATE in H7;injection H7 as ->.
exists x,(set_locals ls(dec_clock x)),u,aw,i,value;split;[exact X|split;[exact Aw|split;[exact T|split;[exact I|split;[now rewrite <-Fields|]]]]].
split;[reflexivity|].
exact(eq_sym(YBX(fun st:state 64 F=>st)(fun _=>false)ltac:(intros f Bad;discriminate Bad)item_body eq_refl(set_locals ls(dec_clock x))u _(YN _ _ Cb _ _ X)H13)).
Qed.
End QaLJ.

Module Qdot.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qas.
Import Qy2 Qfv Qar Qbx Qa4 Qaq QaI Qad QZ Qb5 Qbn QaT Qa9 Qcq Qbm QaO Qbb QuA QbX QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdc QoG.
Import QRt.
Open Scope N_scope.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Import alignment.
Import QgJ QcV.
Import Qaym Q3n ProtectedGlobal Qc7 Qa2X QLU QaL.
Import Qbc QYi.
Import Q3o QRt.
Lemma Ykha {F}(item entry now:state 64 F)bs pl rows n bo arr tx log builder aw(buf:word 64):
Yl item=Yl entry ->memaddrs entry=memaddrs now ->
Yj entry tx 16=Word aw ->w2n tx+72<=dimword 64 ->YbDi builder buf ->w2n buf+64<=w2n tx ->
YdA entry now(w2n buf)64 ->YdVw item now bs pl rows n bo arr tx log builder aw.
Proof.
intros Frame Dom Field Fit Lo Hi Same.
destruct(active_key_region bs pl rows n log bo arr builder tx buf Lo Hi)as(base & size & Cover & Bl & Bh).
assert(Region:Yda(YbBS bs pl rows n log bo arr builder tx)tx base size)by(left;exact Cover).
split;[change(memaddrs(Yl item)=memaddrs now);rewrite Frame;exact Dom|split].
- unfold Yj in *;rewrite Same;[exact Field|right;rewrite Yq by lia;lia].
- intros hp old fresh r B T Gr In _ b len a Seg Bound.
assert(Member:List.In r(old++fresh))by(apply in_or_app;auto).
destruct(proj1 Gr r Member)as(_ & Apart);pose proof(Apart _ _ _ _ Region Seg)as Away.
change(memory(Yl item)a=memory now a);rewrite Frame;change(memory entry a=memory now a);symmetry;apply Same.
unfold YA in Bound;unfold YS in Away;lia.
Qed.
End Qdot.

Module QT3.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qac QfI Qag Qcv QJ QT QN.
Open Scope N_scope.
Import Qaf.
Import Qfo.
Import Ast.
Import Qei Qax.
Import string.
Import QagD Qls QdF.
Import Qh3 Qao Qch QDf QU.
Import QLZ QaZ QbB QG.
Local Abbreviation item_body := (Yh guestFn_htab_item).
Import Qag8 QhO Qcg Qaad.
Import QaKd Qdc QagJ QiW Qbi QaI QKU QDf.
Definition Yd7q(p:prog 64):=match p with
|DecCall _ _ f[Var Local k;_]_=>bool_decide(f=strlit "htab_item" /\k=strlit "aw")|_=>false end.
Definition builder_family:=Eval vm_compute in call_closure 5000[] [strlit "update_builder_from_tx"].
Definition YOU f:=negb(bool_decide(f=strlit "update_builder_from_tx")) &&existsb(fun k=>bool_decide(k=f))builder_family.
Example aw_protected:
forallb(YaE Yd7q YOU)(functions guestAst)=true /\
local_path_check(strlit "aw")YOU Y2A=true /\Yd7q Ydw=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Yg1C {F}(s x:state 64 F)k sh e q:
reached(Dec k sh e q)s Ydw x ->exists v,eval s e=Some v /\reached q(set_var k v s)Ydw x.
Proof.
intros R;destruct(Ya5 _ _ _ _ R)as[(Bad & _)|(p & u & Edge & Tail)];[discriminate Bad|inversion Edge;subst;eauto].
Qed.
Theorem Ya2M {F}(b x:state 64 F)tx aw:
code b=Yi ->FLOOKUP(globals b)(strlit "ts")=Some(ValWord tx) ->Yaj b tx 16 aw ->
reached YbG b Ydw x ->Ya x(strlit "aw")aw.
Proof.
intros C Ts Slot R;destruct(Ya5 _ _ _ _ R)as[(Bad & _)|(p & u & Edge & Tail)];[discriminate Bad|].
change(child_run(panLang.Call(Some(None,None))(strlit "update_builder_from_tx")[])b p u)in Edge;inversion Edge;subst.
match goal with H:QJ.entry_call _ _ _ _ _ _ |- _=>destruct H as(vs & Args & Look & Tick);change(Some[]=Some vs)in Args;injection Args as <-;
unfold lookup_code in Look;rewrite C,builder_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look]end.
change(reached Yro(set_locals FEMPTY(dec_clock b))Ydw x)in Tail.
rewrite builder_entry_shape in Tail;destruct(Yg1C _ _ _ _ _ _ Tail)as(idx & Read & Rest).
unfold Yamd in Rest;destruct(Yg1C _ _ _ _ _ _ Rest)as(v & LoadedValue & Path).
lazymatch type of LoadedValue with eval ?st _ =Some v=>change(eval st(YaHb "ts" 16)=Some v)in LoadedValue;rewrite(YbGD st "ts" tx 16 aw Ts Slot)in LoadedValue end;injection LoadedValue as <-.
destruct aw_protected as(Closed & PathOK & Mark).
unfold Ya;lazymatch type of Path with reached _ ?st _ _=>rewrite(YaAe _ _ _ _ st Closed C PathOK _ _ Path Mark);reflexivity end.
Qed.
End QT3.

Module Qdou.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qac QfI Qag Qcv QJ QT QN.
Open Scope N_scope.
Import Qaf.
Import Qfo.
Import Ast.
Import Qei Qax.
Import string.
Import QagD Qls QdF.
Import Qh3 Qao Qch QDf QU.
Import QLZ QaZ QbB QG.
Local Abbreviation item_body := (Yh guestFn_htab_item).
Import Qag8 QhO Qcg Qaad.
Import Qdc QagJ QiW Qbi QaI QKU QDf.
Import QT3 QaKd QaLJ.
Local Abbreviation loop := (While outer_guard Ydw).
Local Abbreviation closed := (excludes_site Yd7q YOU).
Example account_tail_closed:closed Yc73=true /\ closed YbX=true /\ YOU(strlit "htab_item")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Yht6 {F}(s t:state 64 F)p:
code s=Yi ->child_run Ydw s p t ->closed p=true.
Proof.
intros C E;rewrite Yg1L in E;inversion E;subst.
- eapply Yeh;[exact(proj1 aw_protected)|exact C|eassumption|exact(proj2(proj2 account_tail_closed))].
- exact(proj1 account_tail_closed).
Qed.
End Qdou.

Module QTc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qas.
Import Qy2 Qfv Qar Qbx Qa4 Qaq QaI Qad QZ Qb5 Qbn QaT Qa9 Qcq Qbm QaO Qbb QuA QbX QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdc QoG.
Open Scope N_scope.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Import QbT QfS Qii QdV QCp.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QIu Qrx QlY QLU.
Import SourceSemantics.
Import QYa Qnn QUa QYh Qip Qcp QfN QfW Qai Qan Qcs Qaj QaW.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Import Qau QXm QYF QYi Qvd QKs Qcp.
Import QcW8 QaLJ QaKd Qdot Qbl Qcg QhO Qc7 Qew.
Import QT3 Qdou Qag8 Qax Qbi.
Example iteration_index_scope:scope_route Ye4V Yb01 Ydw.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YdBF {F}(x y:state 64 F):
code x=Yi ->reached Ydw x Ydw y ->y=x.
Proof.
intros C At;destruct(Ya5 _ _ _ _ At)as[(_ & <-)|(p & u & Edge & Tail)];[reflexivity|].
pose proof(Yht6 x u p C Edge)as Closed.
pose proof(YaT _ _(proj1 aw_protected)p u Ydw y
(YN _ _ C _ _(reached_child _ _ _ _ _ _(reached_root _ _)Edge))Closed Tail)as Bad;discriminate Bad.
Qed.
Import QRt.
Theorem Yk3n {F}(initial b en u:state 64 F)bs pl rows n bo arr tx log builder buf:
mapped initial ->reached QG.entry_call initial Ydw b ->reached Ydw b index_body en ->
(forall aw,Ya b(strlit "aw")aw ->Yj b tx 16=Word aw) ->FLOOKUP(globals en)Ybz=Some(ValWord buf) ->
YbDi builder buf ->w2n buf+64<=w2n tx ->w2n tx+72<=dimword 64 ->
reached index_body en(Yq2 false)u ->exists item finish aw i addr value,
Ya u(strlit "addr")addr /\YdVw item u bs pl rows n bo arr tx log builder aw /\
Ya item(strlit "t")aw /\Ya item(strlit "ordinal")i /\
evaluate(Yh guestFn_htab_item,item)=(Some(panSem.Return(panSem.RStruct[ValWord(n2w 1);ValWord addr;value])),finish).
Proof.
intros M Root At Write KB Lo Hi Fit Site.
destruct(Ye5b Ydw initial b en eq_refl eq_refl(proj1 M)Root At)as(caller & addr & Call & In & Arg & Entry).
destruct(YdVx Ydw initial b caller addr iteration_index_scope(proj1 M)Root Call In)
as(x & item & finish & aw & i & value & X & Aw & T & I & Item & Orig & Exit).
pose proof(YdBF b x(YN _ _(proj1 M)_ _ Root)X)as ->.
destruct(YgLc initial en u buf addr(proj1 M)(Yn _ _ _ _ _ _ Root At)Site KB Arg
ltac:(pose proof(w2n_lt tx);lia))as(Key & Keep).
assert(Slot:Yj en tx 16=Word aw).
{ change(Yj(Yl en)tx 16=Word aw);rewrite Entry,<-Exit,Orig;exact(Write aw Aw). }
exists item,finish,aw,i,addr,value;split;[exact Key|split;[|exact(conj T(conj I Item))]].
apply(Ykha item en u bs pl rows n bo arr tx log builder aw buf);try assumption.
- congruence.
- symmetry;exact(YbN _ _ _ _ Site).
Qed.
Theorem Yb1Q {F}(initial b en u:state 64 F)bs pl rows n bo arr tx log builder buf:
mapped initial ->reached QG.entry_call initial Ydw b ->reached Ydw b index_body en ->
(forall aw,Ya b(strlit "aw")aw ->Yj b tx 16=Word aw) ->FLOOKUP(globals en)Ybz=Some(ValWord buf) ->
YbDi builder buf ->w2n buf+64<=w2n tx ->w2n tx+72<=dimword 64 ->
reached index_body en(Yq2 false)u ->exists item finish aw i addr value,
Ya u(strlit "addr")addr /\YeTk item u bs pl rows n bo arr tx log builder aw /\
Ya item(strlit "t")aw /\Ya item(strlit "ordinal")i /\
evaluate(Yh guestFn_htab_item,item)=(Some(panSem.Return(panSem.RStruct[ValWord(n2w 1);ValWord addr;value])),finish).
Proof. exact(Yk3n initial b en u bs pl rows n bo arr tx log builder buf). Qed.
End QTc.

Module QbGa.
Import Qas.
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
Import Qjx QfE Qao Qcu QcA Qdw Qcm QfN QfW Qcs Qcp Qjk.
Import alignment.
Import QF3 Qcb QbM QjS.
Lemma YezG {F}(en last:state 64 F)bs pl rows n bo arr tx log builder hp next buf:
YaV en bs pl rows n bo arr tx log builder ->Yo en hp ->
Yo last next ->aligned 3 next ->w2n hp<=w2n next<=w2n Yy ->
FLOOKUP(globals last)(strlit "bs")=FLOOKUP(globals en)(strlit "bs") ->
FLOOKUP(globals last)(strlit "ts")=FLOOKUP(globals en)(strlit "ts") ->
memaddrs last=memaddrs en ->be last=be en ->
(forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x) ->
FLOOKUP(globals last)(Yae false)=FLOOKUP(globals en)(Yae false) ->
YC6 en bs pl rows n bo arr tx log builder buf ->YC6 last bs pl rows n bo arr tx log builder buf.
Proof.
intros(h & old & fresh & Ptr & Al & Hi & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Gr & Bounds)Hp H Align Span G T Dom Byte Old Name Index.
unfold Yo in Ptr;rewrite Hp in Ptr;injection Ptr as <-.
set(owns:=Yda(Ybp bs pl rows n log bo arr builder tx)tx).
assert(Bo:List.Forall2(YaP last bs)(block_rows++[YaC])old).
{ apply(transfer_table_bindings en last bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Old;lia]|exact Block].
intros r InR;apply in_app_or in InR as[I|[<-|[]]];[exact(Yif _ _ block_rows_checked _ I)|reflexivity]. }
assert(Tf:List.Forall2(YaP last tx)tx_rows fresh).
{ apply(transfer_table_bindings en last tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Old;lia]|exact Tx].
intros r InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity || (vm_compute;discriminate). }
assert(Full:YdC last next owns(old++fresh)).
{ apply(YwA en last hp next _ _ Gr(proj1 Span)Dom Byte).
intros r b len a R Sg[L E];destruct(proj1 Gr r R)as(Ready & Apart).
destruct(Yc1 en hp r b len Ready Sg)as(Lo & End).
assert(ApartPrefix:YS(n2w 88)(w2n bs+80-88)b len).
{ apply Apart;[left;unfold Ybp;right;right;right;right;right;auto|exact Sg]. }
unfold YS in ApartPrefix;change(w2n(n2w 88:word 64))with 88 in ApartPrefix;destruct ApartPrefix;apply Old;try lia.
destruct Ready as(BaseR & _);unfold sourceBase in BaseR;lia. }
intros h xs ys P B' T' Gr';unfold Yo in P;rewrite H in P;injection P as <-.
destruct(Ypk last next next bs tx _ _ old fresh xs ys _ _ Bo Tf Full B' T' Gr')as(<- & <-).
destruct(Index hp old fresh Hp Block Tx Gr)as(r & Global & Width & Order & Ready & Apart & Scratch).
exists r;split;[now rewrite Name|split;[exact Width|split;[exact Order|split;[|auto]]]].
pose proof Ready as(L & W & Wide & Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(Yfr en last hp next _ _ _(table_lanes r)_ Content(proj1 Span)W eq_refl Dom Byte _).
intros b len x Seg[Cell End];pose proof(Yc1 en hp r b len Ready Seg).
pose proof(Apart(n2w 88)(w2n bs+80-88)b len(or_introl(conj eq_refl eq_refl))Seg)as Away.
unfold YS in Away;change(w2n(n2w 88:word 64))with 88 in Away;unfold sourceBase in L;apply Old;lia.
Qed.
End QbGa.

Module Qaqo.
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
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Import alignment.
Import QgJ QcV.
Definition active_record_cells(bs tx:word 64)(members:list table_instance)(x:word 64):=
YA bs 80 x \/YA tx 72 x \/exists r b len,List.In r members /\YV r b len /\YA b len x.
Import Qcb.
Lemma Ya0l {F}(en last:state 64 F)bs tx hp next owns old fresh xs ys:
w2n bs+80<=w2n hp ->w2n tx+72<=w2n hp ->w2n hp<=w2n next ->
List.Forall2(YaP en bs)(block_rows++[YaC])old ->
List.Forall2(YaP en tx)tx_rows fresh ->YdC en hp owns(old++fresh) ->
memaddrs last=memaddrs en ->be last=be en ->
(forall x,active_record_cells bs tx(old++fresh)x ->memory last x=memory en x) ->
List.Forall2(YaP last bs)(block_rows++[YaC])xs ->
List.Forall2(YaP last tx)tx_rows ys ->YdC last next owns(xs++ys) ->
old=xs /\fresh=ys.
Proof.
intros BsFit TxFit Grow Block Tx Gr Dom Byte Old Bo Tf Full.
refine(Ypk last next next bs tx _ _ old fresh xs ys owns owns _ _ _ Bo Tf Full).
- apply(transfer_table_bindings en last bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x In;apply Old;left;exact In]|exact Block].
intros r InR;apply in_app_or in InR as[I|[<-|[]]];[exact(Yif _ _ block_rows_checked _ I)|reflexivity].
- apply(transfer_table_bindings en last tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x In;apply Old;right;left;exact In]|exact Tx].
intros r InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity || (vm_compute;discriminate).
- apply(YwA en last hp next _ _ Gr Grow Dom Byte).
intros r b len a R Sg Cell;apply Old;right;right;exists r,b,len;auto.
Qed.
End Qaqo.

Module QbNI.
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
Import QRt.
Open Scope N_scope.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Import alignment.
Import QgJ QcV.
Import Qaym Q3n ProtectedGlobal Qc7 Qa2X QLU QaL.
Import QF3 Qaqo QbM.
Import Qf8 Qaz QjW Qbc Q4A.
Theorem Ylmm {F}(s t:state 64 F)bs pl rows n bo arr tx log builder keybuf:
let buf:=YE bs in
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->w2n buf+64<=w2n arr+128 ->
YaV s bs pl rows n bo arr tx log builder ->
YC6 s bs pl rows n bo arr tx log builder keybuf ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->YdA s t(w2n buf)52 ->
YC6 t bs pl rows n bo arr tx log builder keybuf.
Proof.
intros buf Low Hi Early Group Index Globals D Byte Around.
destruct Group as(hp & old & fresh & H & A & Max & BL & TL & _ & _ & B & T & _ & Gr & Bounds).
destruct(Index hp old fresh H B T Gr)as(r & Name & Width & Order & Ready & Apart & Scratch).
pose proof(Qf8.active_key_region bs pl rows n bo arr tx log builder)as Region.
intros h xs ys Ph B' T' Gr';unfold Yo in Ph;rewrite Globals,H in Ph;injection Ph as <-.
assert(Keep:forall x,active_record_cells bs tx(old++fresh)x ->memory t x=memory s x).
{ intros a[Bound|[Bound|(q & b & len & R & Seg & Cell)]];apply Around.
- unfold YA in Bound;lia.
- unfold YA in Bound;lia.
- pose proof(proj2(proj1 Gr q R)_ _ _ _ Region Seg);unfold YS,buf in *;unfold YA in Cell;lia. }
destruct(Ya0l s t bs tx hp hp _ old fresh xs ys ltac:(lia)TL(N.le_refl _)B T Gr D Byte Keep B' T' Gr')as(<- & <-).
exists r;split;[now rewrite Globals|split;[exact Width|split;[exact Order|split;[|auto]]]].
pose proof Ready as(L & W & Wide & Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(Yfr s t hp hp _ _ _(table_lanes r)_ Content(N.le_refl _)W eq_refl D Byte _).
intros b len x Seg Cell;apply Around;pose proof(Yc1 s hp r b len Ready Seg);unfold YA in Cell;right;lia.
Qed.
End QbNI.

Module Qby7.
Import Qas.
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
Import QF3 Qbll Qcb QaLI QbM.
Theorem Yi8q {F}(s t:state 64 F)bs pl rows n bo arr tx log builder(in_block:bool)row tab key value ret buf:
let owns:=Yda(Ybp bs pl rows n log bo arr builder tx)tx in
YaV s bs pl rows n bo arr tx log builder ->List.In row(if in_block then block_rows++[YaC]else tx_rows) ->
Yj s(if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall hp old fresh,List.Forall2(YaP s bs)(block_rows++[YaC])old ->
List.Forall2(YaP s tx)tx_rows fresh ->YdC s hp owns(old++fresh) ->
forall a,Yct key(record_key_size row)a ->exists b len,(owns b len \/exists q,List.In q(old++fresh) /\Yv q<>tab /\YV q b len) /\YA b len a) ->
YC6 s bs pl rows n bo arr tx log builder buf ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
YC6 t bs pl rows n bo arr tx log builder buf.
Proof.
intros owns G Member Slot M T K V Fit Query Index Run.
destruct G as(hp & old & fresh & H & Al & Limit & BsFit & TxFit & Bs & Ts & B & Y & ND & Gr & Bounds).
destruct(Index hp old fresh H B Y Gr)as(r & Name & Width & Order & Ready & Apart & Scratch).
assert(Extra:forall h,Yo s h ->forall b len,YV r b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n h).
{ intros h P;unfold Yo in P;rewrite H in P;injection P as <-;destruct Ready as(L & _ & Wide & Content);exact(YgU s hp _ _ _ _ Content L Wide). }
assert(Sep:forall h xs ys,Yo s h ->List.Forall2(YaP s bs)(block_rows++[YaC])xs ->
List.Forall2(YaP s tx)tx_rows ys ->YdC s h owns(xs++ys) ->
forall item,List.In item(xs++ys) ->Yat(YV r)item).
{ intros h xs ys P B' Y' Gr' item In;destruct(Ypk s hp h bs tx _ _ old fresh xs ys _ _ B Y Gr B' Y' Gr')as(<- & <-).
apply YCx;intros b len c k Seg Sr;exact(Apart b len c k(or_intror(or_intror(ex_intro _ item(conj In Seg))))Sr). }
assert(Orig:YaV s bs pl rows n bo arr tx log builder)by(exists hp,old,fresh;tauto).
destruct(YiQV s t bs pl rows n bo arr tx log builder in_block row tab key value ret(YV r)
Orig Member Slot M T K V Fit Query Extra Sep Run)as(top & os & fs & P & Align & Hi & Bo & Tf & Full & Grow & Keep).
intros h xs ys P' B' T' Gr';unfold Yo in P';rewrite P in P';injection P' as <-.
destruct(Ypk t top top bs tx _ _ os fs xs ys _ _ Bo Tf Full B' T' Gr')as(<- & <-).
exists r;split.
- rewrite(Yao _ _(proj1 fill_preserves_builder_index) (Yh guestFn_htab_set,s)(proj1 M)eq_refl _ _ Run);exact Name.
- split;[exact Width|split;[exact Order|split]].
+ destruct Ready as(L & W & Wide & Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Endian & _).
refine(Yfr s t hp top _ _ _(table_lanes r)_ Content(Grow hp H)W eq_refl Dom _ _).
* assumption.
* intros b len x Seg Cell;exact(Keep b len x(or_intror Seg)Cell).
+ split;[|exact Scratch];intros b len c k Own Seg.
destruct Own as[Pfx|[Tx|(q & In & Sq)]].
* exact(Apart b len c k(or_introl Pfx)Seg).
* exact(Apart b len c k(or_intror(or_introl Tx))Seg).
* destruct(proj2(proj1 Full q In)c k b len(or_intror Seg)Sq);unfold YS;auto.
Qed.

Theorem Yf8U {F}(s t:state 64 F)bs pl rows n bo arr tx log builder(in_block:bool)row tab key value ret buf:
let owns:=Yda(Ybp bs pl rows n log bo arr builder tx)tx in
YaV s bs pl rows n bo arr tx log builder ->List.In row(if in_block then block_rows++[YaC]else tx_rows) ->
Yj s(if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall a,Yct key(record_key_size row)a ->exists b len,owns b len /\YA b len a) ->
YC6 s bs pl rows n bo arr tx log builder buf ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
YC6 t bs pl rows n bo arr tx log builder buf.
Proof.
intros owns G Member Slot M T K V Fit Query Index Run.
refine(Yi8q s t bs pl rows n bo arr tx log builder in_block row tab key value ret buf G Member Slot M T K V Fit _ Index Run).
intros hp old fresh B Y Gr a Q;destruct(Query a Q)as(b & len & O & C);exists b,len;auto.
Qed.
End Qby7.

Module QbNJ.
Import Qas.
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
Import Qf8 Qaz.
Import alignment.
Import Qby7 QF3.
Lemma YjCu {F}(s t:state 64 F)bs pl rows n bo arr tx log builder keybuf:
mapped s ->YaV s bs pl rows n bo arr tx log builder ->
YC6 s bs pl rows n bo arr tx log builder keybuf ->
let addr:=YE bs in w2n addr+64<=dimword 64 ->Ya s(strlit "k")addr ->evaluate(YdR 40 "k",s)=(None,t) ->
YC6 t bs pl rows n bo arr tx log builder keybuf.
Proof.
intros M G Index addr FitKey Addr Run;pose proof G as(hp & old & fresh & H & Al & End & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Gr & Bounds).
set(row:=Build_record_table 40 52 56 8).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct(Ybg s tx tx_rows fresh row Tx Member)as(pre & item & post & _ & (Slot & _)).
destruct(YkP s t 40 "k" tx(Yv item)addr(proj1 M)Ts Slot Addr Run)
as(en & fin & rv & T & K & V & Entry & Body & Exit).
assert(Ge:YaV en bs pl rows n bo arr tx log builder)
by(change(YaV(Yl en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(Se:Yj en tx(record_offset row)=Word(Yv item))
by(change(Yj(Yl en)tx(record_offset row)=Word(Yv item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Covered:forall a,Yct addr(record_key_size row)a ->exists b len,Yda(Ybp bs pl rows n log bo arr builder tx)tx b len /\YA b len a).
{ intros cell(j & J & ->);change(j<52)in J;exists addr,64;split;[apply active_key_region|].
unfold YA;rewrite(Ynn addr 52 j ltac:(lia)J).
assert(A:aligned 3 addr)by(apply aligned_align);apply aligned_w2n in A;change(w2n addr mod 8=0)in A.
pose proof(N.div_mod(w2n addr)8 ltac:(discriminate));lia. }
assert(Ie:YC6 en bs pl rows n bo arr tx log builder keybuf)by(change(YC6(Yl en)bs pl rows n bo arr tx log builder keybuf);rewrite Entry;exact Index).
change(YC6(Yl t)bs pl rows n bo arr tx log builder keybuf);rewrite Exit.
exact(Yf8U en fin bs pl rows n bo arr tx log builder false row(Yv item)addr(n2w 1)rv keybuf Ge Member Se Me T K V ltac:(change(w2n addr+52<=dimword 64);lia)Covered Ie Body).
Qed.
End QbNJ.

Module Qdov.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QdV QbI QaO Qco QeQ Qad Qae Qac QaI QU Qaq Qe2 QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qda QfJ Qf4 QfL Qhg QiA Qzl Qdk.
Import Qds QcD QfT QcT QaF QpO Qpn QkX Qc9 Qfu.
Import lemmas.
Import Qbs QaB Qfw Qat Qtc QkX.
Import panLang.
Import QlY Qe2 QbT Qah Qtl.
Import Parameters.
Import alignment.
Import Qf0 QaZ Qir Qcp Qx0 Qdy QaT.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qev Qaq QfL.
Import Qbd Qam QWI QKr Qbe Qag Qaf Qab Qdl Qui QcQ QbD Qgh.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QLH QjW Qbc.
Import Q5C QPd.
Import QBy Qth.
Import Q1r.
Import QgJ Qf8 Q4A QbX Qaz.
Import QF3 QbGa QbNI QbNJ QA0.
Lemma YezM {F}(s t:state 64 F)bs pl rows n bo arr tx log builder keybuf:
YaV s bs pl rows n bo arr tx log builder ->
YC6 s bs pl rows n bo arr tx log builder keybuf ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->
YC6 t bs pl rows n bo arr tx log builder keybuf.
Proof.
intros G Index Data Dom Byte;pose proof G as(hp & old & fresh & Ptr & Al & Hi & _).
pose proof(f_equal snd Data:globals t=globals s)as Gl.
apply(YezG s t bs pl rows n bo arr tx log builder hp hp keybuf);try assumption;try lia;try now rewrite Gl.
- unfold Yo;rewrite Gl;exact Ptr.
- intros;now rewrite(f_equal fst Data:memory t=memory s).
Qed.
Theorem Yi9r {F}(s t:state 64 F)bs pl rows n bo arr tx log builder ret keybuf:
let buf:=YE bs in mapped s ->YaV s bs pl rows n bo arr tx log builder ->
YC6 s bs pl rows n bo arr tx log builder keybuf ->w2n buf+64<=w2n arr+128 ->
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
evaluate(getcode,s)=(Some(panSem.Return ret),t) ->YC6 t bs pl rows n bo arr tx log builder keybuf.
Proof.
intros buf M G Index Early Buf Lo Floor Run.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))as Byte.
destruct(YMB _(YbP 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)
as[Data|(en & last & At & Body & Before & Final)].
- exact(YezM s t bs pl rows n bo arr tx log builder keybuf G Index Data Dom Byte).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s).
{ clear -At;induction At;[reflexivity|];rewrite <-IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end. }
pose proof(active_same_data s en bs pl rows n bo arr tx log builder G Before De Be)as Ge0.
pose proof(YezM s en bs pl rows n bo arr tx log builder keybuf G Index Before De Be)as Ie.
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
pose proof(Y2C entry z bs pl rows n bo arr tx log builder Ge0 Lo Floor Gz(proj1(evaluate_invariants _ _ _ _ Make)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Gz0;
pose proof(Ylmm entry z bs pl rows n bo arr tx log builder keybuf Lo Floor Early Ge0 Ie Gz(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Iz end.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in * end.
destruct(YaB(YdR 40 "k")_ _ _ _ eq_refl Tail)as(mid & Write & Last).
assert(Mu:mapped u)by exact(YP _ _ _ _ Make Me).
assert(Key:Ya u(strlit "k")buf)by(rewrite <-EqualKey;unfold u;apply YaS).
destruct(YaCl u mid bs pl rows n bo arr tx log builder Mu Gz0 ltac:(change(w2n buf+64<=dimword 64);pose proof(w2n_lt tx);lia)Key Write)as(Gm & _).
pose proof(YjCu u mid bs pl rows n bo arr tx log builder keybuf Mu Gz0 Iz ltac:(change(w2n buf+64<=dimword 64);pose proof(w2n_lt tx);lia)Key Write)as Im.
pose proof(YP _ _ _ _ Write Mu)as Mm;pose proof(YP _ _ _ _ Run M)as Mt.
pose proof(Ydf _(YbP 8)YIi(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:Yx t=Yx mid)by(rewrite Final,Close;exact LastData).
pose proof(f_equal fst All:memory t=memory mid)as Mem;pose proof(f_equal snd All:globals t=globals mid)as Gl.
apply(YezM mid t bs pl rows n bo arr tx log builder keybuf Gm Im All);[now rewrite(proj2 Mt),(proj2 Mm)|].
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write))))as Bm;pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))as Bz.
rewrite Byte,Bm;change(be s=be z);rewrite Bz;exact(eq_sym Be).
Qed.
End Qdov.

Module Q0z.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QG QN QT QJ Qaf QV9 Qb4 QCp Qht Qaz QbX QLU QcrT QY QQ Qae Qaj Qab Qaa.
Open Scope N_scope.

Import Classical.
Import Q0q QWb QA0 QC4 QTb QdF QbJ.
Import Qcg QbX QLU.


Import Qdov QF3.
Theorem YbsL input ctxt s0 k body en bo arr idx w pl rows n builder cell pins b u z val buf:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_withdrawals)body ->
reached(Yh guestFn_process_withdrawals)body Ybk en ->withdrawal_tables en bo arr idx w ->
88<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->map fst pins=[24;32;48] ->
reached Ybk en YbG b ->
reached YbG b(Yh guestFn_get_code)u ->
evaluate(Yh guestFn_get_code,u)=(Some(panSem.Return val),z) ->
YaV u(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder ->YvD u(w_ts w)pins ->YC6 u(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder buf ->
YaV z(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder /\YC6 z(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder buf /\
(forall a,YD5(w_ts w)cell pins a ->memory z a=memory u a).
Proof.
intros D start Root ToMerge W Low High Offsets Build FromBuild Run Group Pin Index.
pose proof(Yn _ _ _ _ _ _ Build FromBuild)as Site.
pose proof(Yn _ _ _ _ _ _ ToMerge Site)as At.
assert(M:mapped u)by(refine(path_mapped _ _ _ _ _(Yn _ _ _ _ _ _ Root At));split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(Y62 en bo arr idx w W(YMi input ctxt s0 k body _ en D Root ToMerge))as(Id & Lo & Hi).
destruct(YMi input ctxt s0 k body _ u D Root At)as(bs & Bs & Key).
pose proof Group as(h & old & fresh & _ & _ & _ & _ & _ & B & _);rewrite B in Bs;injection Bs as <-.
split;[exact(Ydgw u z _ pl rows n bo arr _ _ builder val M Group Key Lo Hi Run)|].
split;[|refine(YhwS u z _ pl rows n bo arr _ _ builder cell pins val M Group Key Lo Hi Low High Offsets _ Run);intros off tab I;exact(proj2(proj1(Pin off tab I)))].
refine(Yi9r u z _ pl rows n bo arr _ _ builder val buf M Group Index _ Key Lo Hi Run).
pose proof W as(hp & aa & dd & ee & _ & _ & _ & _ & _ & _ & _ & _ & _ & KeyEnd & LogEnd & OutEnd & _);rewrite <-Id;lia.
Qed.
End Q0z.

Module Q78.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QdV QbI QaO Qco QeQ Qad Qae Qac QaI QU Qaq Qe2 QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qda QfJ Qf4 QfL Qhg QiA Qzl Qdk.
Import Qds QcD QfT QcT QaF QpO Qpn QkX Qc9 Qfu.
Import lemmas.
Import Qbs QaB Qfw Qat Qtc QkX.
Import panLang.
Import QlY Qe2 QbT Qah Qtl.
Import Parameters.
Import alignment.
Import Qf0 QaZ Qir Qcp Qx0 Qdy QaT.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qev Qaq QfL.
Import Qbd Qam QWI QKr Qbe Qag Qaf Qab Qdl Qui QcQ QbD Qgh.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QLH QjW Qbc.
Import Q5C QPd.
Import QBy Qth.
Import Q1r.
Import QgJ Qf8 Q4A QbX Qaz.
Import QF3 QbGa QbNI QbNJ QA0.
Import Qpv QjG Qc4 QgC Qr1 QmA Qe4.
Theorem Yaaq {F}(s t:state 64 F)buf rv:
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=dimword 64 ->
evaluate(getcode,s)=(Some(panSem.Return rv),t) ->
(Yx t=Yx s /\memaddrs t=memaddrs s /\be t=be s) \/
exists u mid,
reached getcode s(YdR 40 "k")u /\Ya u(strlit "k")buf /\
globals u=globals s /\memaddrs u=memaddrs s /\be u=be s /\YdA s u(w2n buf)52 /\
evaluate(YdR 40 "k",u)=(None,mid) /\
Yx t=Yx mid /\memaddrs t=memaddrs mid /\be t=be mid.
Proof.
intros M Sk Fit Run.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
destruct(YMB _(YbP 8)_ _ _(proj1 get_code_read_prefix)s t rv(proj1 M)Run)as[Data|(en & last & At & Body & Before & Final)].
- left;exact(conj Data(conj Dom Byte)).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s)by(exact(Qr1.reached_byte_order _ _ _ _ At)).
rewrite(proj1 code_insert_suffix)in Body,At.
destruct(YeE _ _ _ _ _ _ _ _ _ _ At Body)as(vs & b & ls & rt & val & z & last' & A & L & AtMake & Make & Here & Tail & Close & Tick).
destruct(Ye4 val(Yox _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
pose proof(f_equal snd Before:globals en=globals s)as Ge.
lazymatch type of Make with evaluate(_,?entry)=_=>set(mk:=entry)in * end.
assert(Sk':FLOOKUP(globals mk)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Sk).
pose proof(YPT mk z buf(ValWord key)(proj1 Me)Sk' Fit Make)as Id;injection Id as ->.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in * end.
destruct(YaB(YdR 40 "k")_ _ _ _ eq_refl Tail)as(mid & Write & Last).
assert(Key:Ya u(strlit "k")buf)by(apply YaS).
pose proof(reached_child _ _ _ _ _ _ Here(seq_left_run _ _ _))as Visit.
destruct(Yjn mk z buf _(proj1 Me)Sk' Fit Make)as(Gz & Around).
assert(Gl:globals u=globals s)by(change(globals z=globals s);rewrite Gz;exact Ge).
assert(Du:memaddrs u=memaddrs s)by(change(memaddrs z=memaddrs s);rewrite(proj1(evaluate_invariants _ _ _ _ Make));exact De).
assert(Bu:be u=be s)by(change(be z=be s);rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))));exact Be).
assert(Read:YdA s u(w2n buf)52)by(intros a O;change(memory z a=memory s a);rewrite(Around a O);change(memory en a=memory s a);rewrite(f_equal fst Before:memory en=memory s);reflexivity).
pose proof(YP _ _ _ _ Write(YP _ _ _ _ Make Me))as Mm;pose proof(YP _ _ _ _ Run M)as Mt.
pose proof(Ydf _(YbP 8)YIi(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:Yx t=Yx mid).
{ rewrite Final;change(Yx(Yl last)=Yx mid);rewrite Close;exact LastData. }
assert(SameDom:memaddrs t=memaddrs mid)by(now rewrite(proj2 Mt),(proj2 Mm)).
assert(SameByte:be t=be mid).
{ pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write))))as Bm.
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))as Bz.
rewrite Byte,Bm;change(be s=be z);rewrite Bz;exact(eq_sym Be). }
right;exists u,mid.
exact(conj Visit(conj Key(conj Gl(conj Du(conj Bu(conj Read(conj Write(conj All(conj SameDom SameByte))))))))).
Qed.

Theorem YchG {F}(s t:state 64 F)hp tab segments records zones buf rv
(preserved:state 64 F->word64->(word64->N->Prop)->Prop):
mapped s ->YcF s hp tab segments records zones ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=dimword 64 ->
Ywc segments buf 52 ->Yaoh records zones buf 52 ->
preserved s hp segments ->
(forall x y h rs,w2n hp<=w2n h ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->preserved x h rs ->preserved y h rs) ->
(forall u mid,reached getcode s(YdR 40 "k")u ->Ya u(strlit "k")buf ->YcF u hp tab segments records zones ->globals u=globals s ->memaddrs u=memaddrs s ->be u=be s ->YdA s u(w2n buf)52 ->
evaluate(YdR 40 "k",u)=(None,mid) ->exists stop more,w2n hp<=w2n stop /\YoA hp segments records zones more records zones /\YcF mid stop tab more records zones /\preserved mid stop more) ->
evaluate(getcode,s)=(Some(panSem.Return rv),t) ->
exists stop more,w2n hp<=w2n stop /\YoA hp segments records zones more records zones /\YcF t stop tab more records zones /\preserved t stop more.
Proof.
intros M Dir Sk Fit Cover Away InitialPreserved Preserve Mark Run.
destruct(Yaaq s t buf rv M Sk Fit Run)
as[(Data & Dom & Byte)|(u & mid & At & Key & Gl & Dom & Byte & Read & Write & Final & SameDom & SameByte)].
- exists hp,segments;split;[lia|split;[apply Y0Z|split]].
+ exact(YfAs s t hp tab segments records zones Data Dom Byte Dir).
+ exact(Preserve s t hp segments(N.le_refl _)Data Dom Byte InitialPreserved).
- pose proof(Ydl6 s u hp tab segments records zones buf M Dir Gl Dom Byte Read Cover Away)as D.
destruct(Mark u mid At Key D Gl Dom Byte Read Write)as(stop & more & Grow & Progress & After & Marked).
exists stop,more;split;[exact Grow|split;[exact Progress|split]].
+ exact(YfAs mid t stop tab more records zones Final SameDom SameByte After).
+ exact(Preserve mid t stop more Grow Final SameDom SameByte Marked).
Qed.
End Q78.

Module QVJ.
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
Import Qjx QfE Qao Qcu QcA Qdw Qcm QfN QfW Qcs Qcp Qjk.
Import alignment.
Import QjW Qbc.
Import Qf8 QjO Qcb.
Import QeU QgC QmA.
Import Qc4 Qpv Qc9.
Lemma YXd {F}(s t:state 64 F)hp top tab segments records zones r q:
YcF s hp tab segments records zones ->Ytz segments records zones r ->
Yay t top q ->Yv q=Yv r ->(q=r \/w2n hp<=w2n(array_keys(table_arrays_at q))) ->
Ytz(Yvu segments hp top)records zones q.
Proof.
intros Dir Sep(Base & W & Wide & Live)Addr Origin.
pose proof Dir as(P & Name & Floor & Bounds & I & [Lists Rows Cov Apart Pairs Limit]).
assert(Ext:forall b n,segments b n ->Yvu segments hp top b n)by(intros b n S;unfold Yvu;destruct(decide _);[left|];exact S).
assert(Old:forall p n,YV r p n ->Ywc(Yvu segments hp top)p n /\Yaoh records zones p n).
{ intros p n R;destruct(Sep p n R)as((b & len & S & L & H) & A);split;[exists b,len;auto|exact A]. }
intros b len Seg;destruct Origin as[->|Low];[exact(Old b len Seg)|].
pose proof(YgU _ _ _ _ _ _ Live Base Wide b len Seg)as(Lb & Min & End).
assert(Header:b=Yv q /\ len=88 \/w2n hp<=w2n b).
{ destruct Live as(Min' & Ak & An & Ao & E & Shape).
assert(L:exists pos,YdP t(Yv q)(array_keys(table_arrays_at q))(array_nodes(table_arrays_at q))(array_order(table_arrays_at q))pos(Yas q)(table_stride q)(YcT(table_arrays_at q))).
{ destruct Shape as[(Lay & _)|(p & n & ((Lay & _) & _) & _)];eauto. }
destruct L as(pos & (F0 & N0 & O0) & K0 & K1 & _).
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];[left;auto|right;lia|right;lia|right;lia]. }
destruct Header as[(-> & ->)|Fresh];[rewrite Addr;exact(Old _ _(or_introl(conj eq_refl eq_refl)))|].
split.
- exists hp,(w2n top-w2n hp);split;[unfold Yvu;destruct(decide _)as[Y|N];[right;auto|exfalso;lia]|lia].
- split.
+ intros ad A;destruct(Rows ad A)as(b' & n & S & L & U);specialize(Bounds b' n S);left;lia.
+ intros ad k p n A Z;pose proof(Limit ad k p n A Z);left;lia.
Qed.
End QVJ.

Module Qbpb.
Import Qas.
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
Import Qbll QiI QdJ QjG Qc4 QgC Qpv Qxe QxM Qew Qah QzI QmA.
Import QjO QVJ QeU.
Import QSj Qcb.
Theorem Ydmb {F}(s t:state 64 F)hp directory segments records zones bs pl rows n bo arr tx log builder(in_block:bool)row tab key value ret(external:word 64->N->Prop):
let owns:=Yda(Ybp bs pl rows n log bo arr builder tx)tx in
YcF s hp directory segments records zones ->
YaV s bs pl rows n bo arr tx log builder ->List.In row(if in_block then block_rows++[YaC]else tx_rows) ->
Yj s(if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall h old fresh,List.Forall2(YaP s bs)(block_rows++[YaC])old ->List.Forall2(YaP s tx)tx_rows fresh ->YdC s h owns(old++fresh) ->
forall a,Yct key(record_key_size row)a ->exists b len,(owns b len \/external b len \/exists q,List.In q(old++fresh) /\Yv q<>tab /\YV q b len) /\YA b len a) ->
(forall b len,external b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
(forall h old fresh,Yo s h ->List.Forall2(YaP s bs)(block_rows++[YaC])old ->
List.Forall2(YaP s tx)tx_rows fresh ->YdC s h owns(old++fresh) ->
forall item,List.In item(old++fresh) ->Yat external item) ->
(forall old fresh,List.Forall2(YaP s bs)(block_rows++[YaC])old ->List.Forall2(YaP s tx)tx_rows fresh ->YdC s hp owns(old++fresh) ->
forall item,List.In item(old++fresh) ->Ytz segments records zones item) ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists top more,w2n hp<=w2n top /\YoA hp segments records zones more records zones /\YcF t top directory more records zones /\Yla t top bs pl rows n bo arr tx log builder more records zones /\
(forall r,YRt s bs pl rows n bo arr tx log builder r ->Yv r<>tab ->YRt t bs pl rows n bo arr tx log builder r) /\
(forall b len a,external b len ->YA b len a ->memory t a=memory s a) /\
(forall b len a,Yea s hp directory segments records zones b len ->
YA b len a ->memory t a=memory s a).
Proof.
intros owns Dir G Member Slot M T K V Fit Query BoundsExternal ApartExternal Sep Run;pose proof Dir as(P & _).
destruct(YhWF s t hp directory segments records zones bs pl rows n bo arr tx log builder in_block row tab key value ret external Dir G Member Slot M T K V Fit Query BoundsExternal ApartExternal Sep Run)
as(top & Grow & Progress & Final & os & fs & Bl & Tx & Group & Origin & Field & _ & Keep & KeepDirectory).
exists top,(Yvu segments hp top);split;[exact Grow|split;[exact Progress|split;[exact Final|split]]].
2:{ split;[|exact(conj Keep KeepDirectory)].
intros r Present Diff;destruct Present as(SlotR & h & xs & ys & X & Y & Gr & In).
pose proof G as(base & old & fresh & Ptr & _ & _ & _ & _ & _ & _ & B & Y' & _ & Canon & _).
unfold Yo in Ptr;rewrite P in Ptr;injection Ptr as <-.
destruct(Ypk s hp h bs tx _ _ old fresh xs ys _ _ B Y' Canon X Y Gr)as(<- & <-).
exact(YhvO t top bs pl rows n bo arr tx log builder os fs r Bl Tx Group
(proj2(Origin old fresh B Y' Canon)r(in_or_app _ _ _(or_intror In))Diff)ltac:(congruence)). }
exists os,fs;split;[exact Bl|split;[exact Tx|split;[exact Group|]]].
destruct G as(h & old & fresh & H & Al & High & BsFit & TxFit & Bs & Ts & B & Y & ND & Before & Bounds).
unfold Yo in H;rewrite P in H;injection H as <-.
intros q In;destruct(proj1(Origin old fresh B Y Before)q In)as(r & R & Addr & Loc).
exact(YXd s t hp top directory segments records zones r q Dir(Sep old fresh B Y Before r R)(proj1(proj1 Group q In))Addr Loc).
Qed.

Theorem YfAL {F}(s t:state 64 F)hp directory segments records zones bs pl rows n bo arr tx log builder(in_block:bool)row tab key value ret:
let owns:=Yda(Ybp bs pl rows n log bo arr builder tx)tx in
YcF s hp directory segments records zones ->
YaV s bs pl rows n bo arr tx log builder ->List.In row(if in_block then block_rows++[YaC]else tx_rows) ->
Yj s(if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall h old fresh,List.Forall2(YaP s bs)(block_rows++[YaC])old ->List.Forall2(YaP s tx)tx_rows fresh ->YdC s h owns(old++fresh) ->
forall a,Yct key(record_key_size row)a ->exists b len,(owns b len \/exists q,List.In q(old++fresh) /\Yv q<>tab /\YV q b len) /\YA b len a) ->
(forall old fresh,List.Forall2(YaP s bs)(block_rows++[YaC])old ->List.Forall2(YaP s tx)tx_rows fresh ->YdC s hp owns(old++fresh) ->
forall item,List.In item(old++fresh) ->Ytz segments records zones item) ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists top more,w2n hp<=w2n top /\YoA hp segments records zones more records zones /\YcF t top directory more records zones /\Yla t top bs pl rows n bo arr tx log builder more records zones /\
(forall r,YRt s bs pl rows n bo arr tx log builder r ->Yv r<>tab ->YRt t bs pl rows n bo arr tx log builder r).
Proof.
intros owns Dir G Member Slot M T K V Fit Query Sep Run.
assert(ExtQuery:forall h os fs,List.Forall2(YaP s bs)(block_rows++[YaC])os ->
List.Forall2(YaP s tx)tx_rows fs ->YdC s h owns(os++fs) ->
forall a,Yct key(record_key_size row)a ->exists b len,(owns b len \/False \/
exists q,List.In q(os++fs) /\Yv q<>tab /\YV q b len) /\YA b len a).
{ intros h os fs X Y All a Q;destruct(Query h os fs X Y All a Q)as(b & len & R & W).
exists b,len;split;[tauto|exact W]. }
destruct(Ydmb s t hp directory segments records zones bs pl rows n bo arr tx log builder
in_block row tab key value ret(fun _ _=>False)Dir G Member Slot M T K V Fit ExtQuery
ltac:(intros;contradiction)ltac:(intros h os fs H X Y Gr i I b l c k FalsePiece;contradiction)Sep Run)
as(top & more & Grow & Progress & Final & Snapshot & Account & _).
exists top,more;exact(conj Grow(conj Progress(conj Final(conj Snapshot Account)))).
Qed.
End Qbpb.

Module QaEy.
Import Qas.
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
Import Qf8 Qaz.
Import alignment.
Import QjG Qc4 QgC QjO QeU Qcb Qbpb.
Import QSj QbW.
Theorem YchF {F}(s t:state 64 F)hp tab segments records zones bs pl rows n bo arr tx log builder:
mapped s ->YcF s hp tab segments records zones ->YaV s bs pl rows n bo arr tx log builder ->
Yla s hp bs pl rows n bo arr tx log builder segments records zones ->
let addr:=YE bs in w2n addr+64<=dimword 64 ->Ya s(strlit "k")addr ->evaluate(YdR 40 "k",s)=(None,t) ->
exists top more,w2n hp<=w2n top /\YoA hp segments records zones more records zones /\YcF t top tab more records zones /\Yla t top bs pl rows n bo arr tx log builder more records zones /\YJ8 s t bs pl rows n bo arr tx log builder.
Proof.
intros M Dir G Snapshot addr FitKey Addr Run;pose proof Dir as(P & Name & Floor & DB & I & Cat).
pose proof G as(h & old & fresh & H & Al & End & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Gr & Bounds).
unfold Yo in H;rewrite P in H;injection H as <-.
set(row:=Build_record_table 40 52 56 8).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct(Ybg s tx tx_rows fresh row Tx Member)as(pre & item & post & Cut & (Slot & Width & _)).
destruct(YkP s t 40 "k" tx(Yv item)addr(proj1 M)Ts Slot Addr Run)
as(en & fin & rv & T & K & V & Entry & Body & Exit).
assert(Ge:YaV en bs pl rows n bo arr tx log builder)
by(change(YaV(Yl en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(Se:Yj en tx(record_offset row)=Word(Yv item))
by(change(Yj(Yl en)tx(record_offset row)=Word(Yv item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Covered:forall a,Yct addr(record_key_size row)a ->exists b len,Yda(Ybp bs pl rows n log bo arr builder tx)tx b len /\YA b len a).
{ intros cell(j & J & ->);change(j<52)in J;exists addr,64;split;[apply active_key_region|].
unfold YA;rewrite(Ynn addr 52 j ltac:(lia)J).
assert(A:aligned 3 addr)by(apply aligned_align);apply aligned_w2n in A;change(w2n addr mod 8=0)in A.
pose proof(N.div_mod(w2n addr)8 ltac:(discriminate));lia. }
assert(D:YcF en hp tab segments records zones)by(exact(Yty s en hp tab segments records zones Entry Dir)).
assert(Snap:Yla en hp bs pl rows n bo arr tx log builder segments records zones).
{ change(Yla(Yl en)hp bs pl rows n bo arr tx log builder segments records zones);rewrite Entry;exact Snapshot. }
destruct(Snap)as(os & fs & B & Y & Group & Sep).
destruct(YfAL en fin hp tab segments records zones bs pl rows n bo arr tx log builder false row(Yv item)addr(n2w 1)rv D Ge Member Se Me T K V ltac:(change(w2n addr+52<=dimword 64);lia)
ltac:(intros h xs ys B' Y' Gr' a Q;destruct(Covered a Q)as(b & len & R & C);exists b,len;auto)
ltac:(intros xs ys B' Y' Gr';destruct(Ypk en hp hp bs tx _ _ os fs xs ys _ _ B Y Group B' Y' Gr')as(<- & <-);exact Sep)Body)
as(top & more & Grow & Progress & Final & Tables & Retains).
exists top,more;split;[exact Grow|split;[exact Progress|split;[exact(Yty fin t top tab more records zones Exit Final)|split]]].
- change(Yla(Yl t)top bs pl rows n bo arr tx log builder more records zones);rewrite Exit;exact Tables.
- intros r Present;change(YRt(Yl t)bs pl rows n bo arr tx log builder r);rewrite Exit.
apply Retains.
+ change(YRt(Yl en)bs pl rows n bo arr tx log builder r);rewrite Entry;exact Present.
+ intro E.
pose proof(Yazx s hp bs pl rows n bo arr tx log builder old fresh r Present Block Tx Gr)as InR.
assert(InI:List.In item fresh)by(rewrite Cut;apply in_or_app;right;left;reflexivity).
pose proof(proj1(proj1 Gr r(in_or_app _ _ _(or_intror InR))))as R.
pose proof(proj1(proj1 Gr item(in_or_app _ _ _(or_intror InI))))as I'.
pose proof(Ya6 s hp hp r item(YaO s hp r R)
(YaO s hp item I')E)as ->.
pose proof(YhvP s bs pl rows n bo arr tx log builder item Present);change(Yas item=52)in Width;lia.
Qed.
End QaEy.

Module QaJI.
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
Import QN QT QU Qc2 QfZ QZ QaJ QaX QaB Qav QaF Qpi Qbc QbN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q5e QcE Qf2 QaY.
Import Q3T Qac QmM Qd3.
Import QrJ Q94 Qak QY Qkr Qqq QaL QfB QQ Qae Qaa Qad QaF Qat.
Import Qbd Q23 Qe4 Qam QJ Qaf.
Import Qc7 Q3n QaP Qdr Qbw QapV.
Import Qazj QM0 Qbs Qab.
Import QaHT Qew QdF Q21.
Definition index_pre_reader f:=List.In f[strlit "htab_get";strlit "get_pre_tx_account";strlit "get_pre_tx_storage"].
Import QaDm Qvd.
Import QbM Qh3 Qax Qbi.
Import QaQ1 Qao Qch Qaf.
Local Abbreviation Ygz:=(Yhh false).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import Qc2 QzP Qav.
Theorem Ydk3 {F}storage(s t:state 64 F)rv:
let allocation:=Yhh storage in
code s=Yi ->evaluate(allocation,s)=(Some(panSem.Return rv),t) ->
exists en fin value,reached allocation s setter en /\evaluate(setter,en)=(Some(panSem.Return value),fin) /\Yl t=Yl fin.
Proof.
intros allocation C Run;destruct(YeE _ _ _ _ _ _ _ _ _ _(reached_root allocation s)Run)
as(vs & alloc & ls & YfpB & v & mid & last & Args & Look & Enter & Get & Post & Tail & End & Clock).
lazymatch type of Tail with evaluate(_,?st)=_=>change(evaluate(YbsI storage,st)=(Some(panSem.Return rv),last))in Tail;
change(reached allocation s(YbsI storage)st)in Post end.
destruct storage;
cbn[YbsI YdhM Yh guestFn_idx_start_account
guestFn_idx_start_storage body]in Post,Tail.
all: repeat(let next:=fresh "u" in lazymatch type of Tail with evaluate(Seq ?p(Seq ?q ?rest),?st)=_=>
destruct(YaB p(Seq q rest)st last rv eq_refl Tail)as(next & Step & Rest);
pose proof(reached_child _ _ _ _ _ _ Post(seq_right_run _ _ _ _ Step))as Next;
clear Tail Post Step;rename Next into Post,Rest into Tail end).
all: lazymatch type of Tail with evaluate(Seq ?call ?ret,?st)=_=>
destruct(YaB call ret st last rv eq_refl Tail)as(next & Step & Return);
pose proof(reached_child _ _ _ _ _ _ Post(seq_left_run _ _ _))as Call end.
all: rewrite(return_state _ _ _ _ Return)in End.
all: destruct(YcW _ _ None _ _ Step)as(p & l & rt & value & fin & E & Eval & Frame & _).
all: destruct E as(vals & A & L & Tick);rewrite(YN _ _ C _ _ Call)in L;pose proof L as Original;lookup_merge_table_body L(Yh guestFn_htab_set).
all: eexists;exists fin,value;split;[|split;[exact Eval|exact(eq_trans End Frame)]].
all: eapply reached_child;[exact Call|eapply called_run;exists vals;split;[exact A|split;[rewrite(YN _ _ C _ _ Call);exact Original|exact Tick]]].
Qed.
End QaJI.

Module QaJJ.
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
Import QN QT QU Qc2 QfZ QZ QaJ QaX QaB Qav QaF Qpi Qbc QbN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q5e QcE Qf2 QaY.
Import Q3T Qac QmM Qd3.
Import QrJ Q94 Qak QY Qkr Qqq QaL QfB QQ Qae Qaa Qad QaF Qat.
Import Qbd Q23 Qe4 Qam QJ Qaf.
Import Qc7 Q3n QaP Qdr Qbw QapV.
Import Qazj QM0 Qbs Qab.
Import QaHT Qew QdF Q21.
Definition index_pre_reader f:=List.In f[strlit "htab_get";strlit "get_pre_tx_account";strlit "get_pre_tx_storage"].
Import QaDm Qvd.
Import QbM Qh3 Qax Qbi.
Import QaQ1 Qao Qch Qaf.
Local Abbreviation Ygz:=(Yhh false).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QDf.
Definition Yd6t(p:prog 64):=match p with
|Call _ f(_::Var Local k::_)|DecCall _ _ f(_::Var Local k::_)_=>YJk f &&negb(bool_decide(k=strlit "kb"))
|Call _ f _|DecCall _ _ f _ _=>YJk f|_=>false end.
Example fill_key_path_for storage:
local_path_check(strlit "kb")YL2(Yhh storage)=true /\
forallb(YaE Yd6t YL2)(functions guestAst)=true /\
excludes_site Yd6t YL2(Yhh storage)=true.
Proof. destruct storage;vm_compute;repeat split;reflexivity. Qed.


Lemma Yi8H args site:
YJ site(strlit "htab_set")args ->Yd6t site=false ->
exists dst tail,args=dst::Var Local(strlit "kb")::tail.
Proof.
intros Here;destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];
destruct args as[|dst[|key tail]];try discriminate;destruct key;try discriminate;destruct v;try discriminate;
cbn[Yd6t YJk];intros Eq;apply Bool.negb_false_iff in Eq;apply bool_decide_spec in Eq;subst;eauto.
Qed.
Theorem YdkY {F}storage(s en:state 64 F)buf:
let allocation:=Yhh storage in
code s=Yi ->Ya s(strlit "kb")buf ->reached allocation s setter en ->Ya en(strlit "key")buf.
Proof.
intros allocation C KB At;destruct setter_incoming_checked as(Decl & Parents).
destruct(Ygb YF5(fun _=>false)YJk Decl Parents allocation s en setter C ltac:(destruct storage;reflexivity)ltac:(destruct storage;reflexivity)At eq_refl)
as(site & caller & Site & _ & [Bad|(fn & args & ls & rt & Name & Here & Enter & ->)]);[discriminate|].
unfold YJk in Name;apply bool_decide_spec in Name;subst fn.
pose proof(YaT _ _(proj1(proj2(fill_key_path_for storage)))_ _ _ _ C(proj2(proj2(fill_key_path_for storage)))Site)as Ok.
destruct(Yi8H args site Here Ok)as(dst & tail & ->).
assert(Mark:YcQg site=true)by(destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];reflexivity).
pose proof(YaAe _ _ _ _ s fill_routines_no_setter C(proj1(fill_key_path_for storage))_ _ Site Mark)as Slot.
destruct Enter as(vs & Args & Look & Tick);rewrite(YN _ _ C _ _ Site)in Look.
destruct(YYK _ _ _ Look)as(tab & key & val & -> & _ & Key & _).
cbn[extra.OPT_MMAP]in Args;destruct(eval caller dst);[|discriminate Args].
change(eval caller(Var Local(strlit "kb")))with(FLOOKUP(locals caller)(strlit "kb"))in Args.
unfold Ya in KB;rewrite Slot,KB in Args;destruct(extra.OPT_MMAP(eval caller)tail);[injection Args as _ -> _|discriminate Args];exact Key.
Qed.
End QaJJ.

Module QaJK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT.
Import lemmas.
Import Qaym QLU Qbm QbI QaT Qa9 Qar Qbx Qa4 QZ Qaq QwO QaO.
Open Scope N_scope.
Import Parameters.
Import QeB QaG QbM Qbn QjS Qe0 Qk2 Qdk.
Import QU Qaf Qae Qfv Qeb QQ QG Qad.
Import alignment.
Import QaOB QbT.
Theorem YdSV {F}(en z:state 64 F)hp r buf val rv owns:
let protected:=YtV owns buf in
mapped en ->Yo en hp ->aligned 3 hp ->w2n hp<=w2n Yy ->
Yas r<=60 ->Yay en hp r ->Yat protected r ->
(forall b len,protected b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
aligned 3 buf ->w2n buf+64<=dimword 64 ->
Ya en(strlit "t")(Yv r) ->Ya en(strlit "key")buf ->Ya en(strlit "value")val ->
evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return rv),z) ->
exists top arrays,Yo z top /\aligned 3 top /\w2n hp<=w2n top<=w2n Yy /\
Yay z top(Ydt r arrays) /\Yat protected(Ydt r arrays) /\
(Ydt r arrays=r \/w2n hp<=w2n(array_keys arrays)) /\
forall b len a,protected b len ->YA b len a ->memory z a=memory en a.
Proof.
intros protected M H A Limit Width Ready Apart Bounds Align Fit T K V Run.
assert(Gr:YdC en hp protected[r]).
{ split;[intros q[<-|[]];exact(conj Ready Apart)|intros q v[<-|[]] [<-|[]]Ne;congruence]. }
assert(Q:forall a,Yct buf(Yas r)a ->exists b len,Ymx protected([]++[])b len /\YA b len a).
{ intros a KeyWord;destruct(YhRi owns buf(Yas r)Width Align Fit a KeyWord)as(b & len & Region & In).
exists b,len;split;[left;exact Region|exact In]. }
destruct(Yapa en z hp protected[]r[]buf val rv Gr
ltac:(constructor;[intros[]|constructor])Bounds Q ltac:(lia)H A Limit M T K V Run)
as(top & arrays & Hp & Al & Span & G & Kept).
destruct(proj1 G(Ydt r arrays)(or_introl eq_refl))as(New & Frame).
exists top,arrays;split;[exact Hp|split;[exact Al|split;[exact Span|split;[exact New|split;[exact Frame|split]]]]].
+ exact(Yews en z hp top protected[]r[]arrays buf val rv Gr
ltac:(constructor;[intros[]|constructor])Bounds Q ltac:(lia)H A Limit M T K V Run G).
+ intros b len a O Cell;apply(Kept b len a);[left;exact O|exact Cell].
Qed.
End QaJK.

Module Qaun.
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
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Import alignment.
Import QgJ QcV.
Import Parameters.
Import Qaym QLU QarJ QdF QaiP Qa5m QaL QbO QfC Qah Qdw QfE Qao QcA Qcm Qcu Qaw QG QaN Qan Qf1 Qcg Qrw Qth Qax Qba Qd8 Qaq9 Q7m Qag.
Import QbhP Qvd QbM QKs Qa2X QUa QwO QaG QaDm Qazj.
Local Abbreviation Ygz:=(Yhh false).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QjS QXm Qlf QcG.
Import QbfR QaII Qbf Qk2 Qbg Qbl Qaq Qah.
Import QaLI QaJI QaJJ QaJK Qeb QiB QMi Qh3.
Example index_set_heap_observer:
forallb(YaE YF5 QiB.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem builder_index_setter_heap_range {F}storage(initial s en:state 64 F):
let allocation:=Yhh storage in
mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial allocation s ->
Yf4 s ->reached allocation s setter en ->Yf4 en.
Proof.
intros allocation M Base Root Range At.
assert(Rel:YWD allocation s 0).
{ intros p u args body ls sh w R;exact(YuT initial M Base p u args body ls sh w(Yn _ _ _ _ _ _ Root R)). }
refine(Yarf allocation s 0(YN _ _(proj1 M)_ _ Root)
(eq_trans(YOq _ _ _ _ Root)Base)Rel YF5 index_set_heap_observer Range ltac:(destruct storage;reflexivity)setter en At eq_refl(N.le_0_l _)).
Qed.



Example index_allocation_keeps_destination storage :
forallb(Qah.entry_ok(Yae storage)YL2)(functions guestAst)=true /\
keeps_key(Yae storage)YL2(Yhh storage)=true.
Proof. destruct storage;vm_compute;split;reflexivity. Qed.

Theorem builder_index_allocation_updates_row {F}storage(initial s t:state 64 F)hp r buf rv owns:
let allocation:=Yhh storage in
let protected:=YtV owns buf in
mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial allocation s ->
Yo s hp ->aligned 3 hp ->sourceBase<=w2n hp ->w2n hp<=w2n Yy ->
Yas r<=60 ->Yay s hp r ->Yat protected r ->
(forall b len,protected b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
aligned 3 buf ->w2n buf+64<=dimword 64 ->Ya s(strlit "kb")buf ->
FLOOKUP(globals s)(Yae storage)=Some(ValWord(Yv r)) ->
evaluate(allocation,s)=(Some(panSem.Return rv),t) ->
exists top arrays,Yo t top /\aligned 3 top /\w2n hp<=w2n top<=w2n Yy /\
Yay t top(Ydt r arrays) /\Yat protected(Ydt r arrays) /\
(Ydt r arrays=r \/w2n hp<=w2n(array_keys arrays)) /\
forall b len x,owns b len ->YA b len x ->(w2n x+8<=w2n buf \/w2n buf+64<=w2n x) ->memory t x=memory s x.
Proof.
intros allocation protected M Base Root H A Low Max Width Ready Apart Bounds Align Fit KB Name Run.
pose proof(path_mapped _ _ _ _ M Root)as Ms;pose proof(proj1 Ms)as C.
destruct(Ydk3 storage s t rv C Run)as(en & z & ret & Site & SetRun & End).
destruct(Ycg8 storage s en C Site)as(tab & key & val & Table & T & K & V).
rewrite(proj2(Yam _ _(proj1(index_allocation_keeps_destination storage))_ _ _ _ C(proj2(index_allocation_keeps_destination storage))Site)),Name in Table;injection Table as <-.
pose proof(YdkY storage s en buf C KB Site)as Arg.
destruct(Yo8 YaLs allocation s en setter(w2n hp)
setter_floor_checked C ltac:(destruct storage;vm_compute;reflexivity) (ex_intro _ hp(conj H(conj(N.le_refl _)Max)))Site eq_refl)as(h & Ptr & Grow & Limit).
destruct(builder_index_setter_heap_range storage initial s en M Base Root(ex_intro _ hp(conj H(conj Low(conj Max A))))Site)
as(h' & P & _ & _ & Al).
rewrite Ptr in P;injection P as <-.
assert(Live:Yay en h r).
{ destruct Ready as(L & W & Wide & Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(Yfr s en hp h _ _ _(table_lanes r)_ Content Grow W eq_refl(YbN _ _ _ _ Site)(reached_byte_order _ _ _ _ Site)_).
intros b len a Seg Cell;destruct(YgU s hp _ _ _ _ Content L Wide b len Seg)as(_ & _ & B).
pose proof(Apart buf 64 b len(or_intror(conj eq_refl eq_refl))Seg)as Away.
apply(Yboj storage s en hp buf Ms H Max KB Fit Site a);unfold YA in Cell;unfold YS in Away;lia. }
destruct(YdSV en z h r buf val ret owns(path_mapped _ _ _ _ Ms Site)Ptr Al Limit Width Live Apart
ltac:(intros b len O;specialize(Bounds b len O);lia)Align Fit T Arg V SetRun)
as(top & arrays & Hp & Ag & Span & New & Away & Origin & Words).
exists top,arrays;split;[change(Yo(Yl t)top);rewrite End;exact Hp|split;[exact Ag|split;[lia|split;[|split;[exact Away|split]]]]].
- change(Yay(Yl t)top(Ydt r arrays));rewrite End;exact New.
- destruct Origin as[Same|NewArrays];[left;exact Same|right;lia].
- intros b len x O Cell Outside;change(memory(Yl t)x=memory s x);rewrite End.
change(memory z x=memory s x);rewrite(Words b len x(or_introl O)Cell).
apply(Yboj storage s en hp buf Ms H Max KB Fit Site x);[specialize(Bounds b len(or_introl O));unfold YA in Cell;lia|exact Outside].
Qed.

Theorem Yac8 {F}(initial s t:state 64 F)hp r buf rv owns:
let protected:=YtV owns buf in
mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial Ygz s ->
Yo s hp ->aligned 3 hp ->sourceBase<=w2n hp ->w2n hp<=w2n Yy ->
Yas r=28 ->Yay s hp r ->Yat protected r ->
(forall b len,protected b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
aligned 3 buf ->w2n buf+64<=dimword 64 ->Ya s(strlit "kb")buf ->
FLOOKUP(globals s)(Yae false)=Some(ValWord(Yv r)) ->
evaluate(Ygz,s)=(Some(panSem.Return rv),t) ->
exists top arrays,Yo t top /\aligned 3 top /\w2n hp<=w2n top<=w2n Yy /\
Yay t top(Ydt r arrays) /\Yat protected(Ydt r arrays) /\
(Ydt r arrays=r \/w2n hp<=w2n(array_keys arrays)) /\
forall b len x,owns b len ->YA b len x ->(w2n x+8<=w2n buf \/w2n buf+64<=w2n x) ->memory t x=memory s x.
Proof.
intros protected M Base Root H A Low Max Width Ready Apart Bounds Align Fit KB Name Run.
exact(builder_index_allocation_updates_row false initial s t hp r buf rv owns
M Base Root H A Low Max ltac:(lia)Ready Apart Bounds Align Fit KB Name Run).
Qed.
End Qaun.

Module QasK.
Import Qas.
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
Import Qjx QfE Qao Qcu QcA Qdw Qcm QfN QfW Qcs Qcp Qjk.
Import alignment.
Import QjW Qbc.
Import Qf8 QjO Qcb.
Import QeU QgC QmA.
Import QSj.
Lemma YboO {F}(s:state 64 F)hp r segments records zones more rs zs:
Yay s hp r ->Ytz segments records zones r ->
YoA hp segments records zones more rs zs ->Ytz more rs zs r.
Proof.
intros(Base & Width & Wide & Live)Sep(Ext & Records & Regions)b len W.
destruct(Sep b len W)as((p & n & P & L & H) & R & Z).
pose proof(YgU _ _ _ _ _ _ Live Base Wide b len W)as(_ & _ & Bound).
split;[exists p,n;auto|split].
- intros ad A;destruct(Records ad A);[apply R;assumption|right;lia].
- intros ad k q cap A Q;destruct(Regions q cap ltac:(exists ad,k;auto))as[(peer & j & Old & S)|Low];[exact(Z peer j q cap Old S)|right;lia].
Qed.
Theorem YaF6 {F}(s t:state 64 F)hp(stop:word 64)bs pl rows n bo arr tx log builder segments records zones more rs zs:
let owns:=Yda(Ybp bs pl rows n log bo arr builder tx)tx in
Yla s hp bs pl rows n bo arr tx log builder segments records zones ->
YoA hp segments records zones more rs zs ->w2n hp<=w2n stop ->w2n bs+80<=dimword 64 ->w2n tx+72<=dimword 64 ->
memaddrs t=memaddrs s ->be t=be s ->
Yne s t bs 80 ->Yne s t tx 72 ->
(forall old fresh,List.Forall2(YaP s bs)(block_rows++[YaC])old ->List.Forall2(YaP s tx)tx_rows fresh ->YdC s hp owns(old++fresh) ->
forall r b len a,List.In r(old++fresh) ->YV r b len ->YA b len a ->memory t a=memory s a) ->
Yla t stop bs pl rows n bo arr tx log builder more rs zs /\YJ8 s t bs pl rows n bo arr tx log builder.
Proof.
intros owns(old & fresh & Block & Tx & Group & Sep)Grow Larger BF TF Dom Byte Bs TxF Keep.
destruct(Ybaj s t hp stop bs pl rows n bo arr tx log builder old fresh Block Tx Group Larger BF TF Dom Byte Bs TxF
(Keep old fresh Block Tx Group))as(B & T & Gr).
split.
- exists old,fresh;split;[exact B|split;[exact T|split;[exact Gr|]]].
intros r In;exact(YboO s hp r segments records zones more rs zs(proj1(proj1 Group r In))(Sep r In)Grow).
- exact(YfmO s t hp stop bs pl rows n bo arr tx log builder old fresh Block Tx Group B T Gr(Yd8a s t tx TF TxF)).
Qed.
End QasK.

Module QhA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qas.
Import Qy2 Qfv Qar Qbx Qa4 Qaq QaI Qad QZ Qb5 Qbn QaT Qa9 Qcq Qbm QaO Qbb QuA QbX QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdc QoG.
Open Scope N_scope.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Import alignment.
Import QgJ QcV.
Import Parameters.
Import Qaym QLU QarJ QdF QaiP Qa5m QaL QbO QfC Qah Qdw QfE Qao QcA Qcm Qcu Qaw QG QaN Qan Qf1 Qcg Qrw Qth Qax Qba Qd8 Qaq9 Q7m Qag.
Import QbhP Qvd QbM QKs Qa2X QUa QwO QaG QaDm Qazj.
Local Abbreviation Ygz:=(Yhh false).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QjS QXm Qlf QcG.
Import QbfR QaII Qbf Qk2 Qbg Qbl Qaq Qah.
Import QaLI QaJI QaJJ QaJK Qeb QiB QMi Qh3.
Import Qaun QF3 Qaqo.
Import QiI QdJ Qc4 QmA QzI QgC Qpv QasK QeU QjO QVJ Qcb.
Import QSj.
Definition Yp3 {F}(s:state 64 F)bs pl rows n bo arr tx log region buf segments records zones:=
forall hp old fresh,Yo s hp ->List.Forall2(YaP s bs)(block_rows++[YaC])old ->
List.Forall2(YaP s tx)tx_rows fresh ->YdC s hp(Yda(Ybp bs pl rows n log bo arr region tx)tx)(old++fresh) ->
exists r,FLOOKUP(globals s)(Yae false)=Some(ValWord(Yv r)) /\Yas r=28 /\w2n arr+128<=w2n(Yv r) /\
Yay s hp r /\Yat(YLc bs tx(old++fresh))r /\Yat(fun b len=>b=buf /\len=64)r /\
Ytz segments records zones r.
Lemma Yaem {F}(s:state 64 F)bs pl rows n bo arr tx log region buf segments records zones:
Yp3 s bs pl rows n bo arr tx log region buf segments records zones ->
YC6 s bs pl rows n bo arr tx log region buf.
Proof.
intros Indexed hp old fresh H Bl Tx Group.
destruct(Indexed hp old fresh H Bl Tx Group)as(r & Key & W & O & R & Apart & Scratch & _).
exists r;exact(conj Key(conj W(conj O(conj R(conj Apart Scratch))))).
Qed.
Example fill_preserves_account_directory:
forallb(Qah.entry_ok(strlit "bal_accounts")YL2)(functions guestAst)=true /\
keeps_key(strlit "bal_accounts")YL2 Ygz=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem YhWm {F}(initial s t:state 64 F)hp directory segments records zones bs pl rows n bo arr tx log buf rv:
let region:=BuilderKeyBuffer buf in
mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial Ygz s ->
sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->Ya s(strlit "kb")buf ->
YaV s bs pl rows n bo arr tx log region ->
Yp3 s bs pl rows n bo arr tx log region buf segments records zones ->
YcF s hp directory segments records zones ->
Yla s hp bs pl rows n bo arr tx log region segments records zones ->
Ywc segments buf 64 ->Yaoh records zones buf 64 ->
evaluate(Ygz,s)=(Some(panSem.Return rv),t) ->
exists top more,w2n hp<=w2n top /\YoA hp segments records zones more records zones /\
YcF t top directory more records zones /\Yla t top bs pl rows n bo arr tx log region more records zones /\
Yp3 t bs pl rows n bo arr tx log region buf more records zones /\YJ8 s t bs pl rows n bo arr tx log region.
Proof.
intros region M Base Root Low Before Hi Align KB Group Index Dir Snapshot Covered(RecordAway & ListsAway)Run.
destruct Group as(h & old & fresh & H & A & Max & BL & TL & _ & _ & B & T & _ & Gr & Bounds).
unfold Yo in H;rewrite(proj1 Dir)in H;injection H as <-.
destruct(Index hp old fresh(proj1 Dir)B T Gr)as(r & Global & Width & Order & Ready & Apart & Scratch & SeparatedRanges).
set(pieces:=Yea s hp directory segments records zones).
set(pinned:=YLc bs tx(old++fresh)).
set(owns:=fun b len=>pinned b len \/pieces b len).
assert(Sep:Yat(YtV owns buf)r).
{ intros b k c len[[O|Piece]|O]Seg.
- exact(Apart b k c len O Seg).
- destruct(SeparatedRanges c len Seg)as(Cover & Rows & Lists).
exact(YA7 s hp directory segments records zones c len
(proj2(proj2(proj2(proj2(proj2 Dir)))))Cover Rows Lists b k Piece).
- exact(Scratch b k c len O Seg). }
assert(Range:forall b k,YtV owns buf b k ->88<=w2n b /\24<=k /\w2n b+k<=w2n hp).
{ intros b k[[[(-> & ->)|[(-> & ->)|(q & In & Seg)]]|Piece]|(-> & ->)].
- change(w2n(n2w 88:word 64))with 88;unfold sourceBase in Low;lia.
- unfold sourceBase in Low;lia.
- destruct(proj1(proj1 Gr q In))as(L & W & Wide & Content);exact(YgU s hp _ _ _ _ Content L Wide b k Seg).
- exact(YmL s hp directory segments records zones Dir b k Piece).
- unfold sourceBase in Low;lia. }
destruct(Yac8 initial s t hp r buf rv owns M Base Root(proj1 Dir)A ltac:(lia)Max Width Ready Sep Range Align ltac:(pose proof(w2n_lt hp);lia)KB Global Run)
as(top & arrays & Ptr & Al & Span & New & Away & Origin & Words).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
set(more:=Yvu segments hp top).
assert(Shape:more=segments \/(more=YoK segments hp top /\w2n hp+24<=w2n top))
by(unfold more,Yvu;destruct(decide _);auto).
assert(Growth:YoA hp segments records zones more records zones).
{ split;[|split;[auto|intros b len Q;left;exact Q]].
intros b len S;destruct Shape as[->|(-> & _)];[exact S|left;exact S]. }
assert(GoalDir:YcF t top directory more records zones).
{ refine(YoN s t hp top directory segments more records zones Dir(path_mapped _ _ _ _ M Root)D Byte Ptr(proj1 Span)Shape
(Yao _ _(proj1 fill_preserves_account_directory)(Ygz,s)(YN _ _(proj1 M)_ _ Root)(proj2 fill_preserves_account_directory)_ _ Run)_).
intros b len Piece a Cell;apply(Words b len a);[right;exact Piece|exact Cell|].
pose proof(YA7 s hp directory segments records zones buf 64
(proj2(proj2(proj2(proj2(proj2 Dir)))))Covered RecordAway ListsAway b len Piece)as Out.
unfold YA in Cell;unfold YS in Out;lia. }
assert(Keep:forall x,active_record_cells bs tx(old++fresh)x ->memory t x=memory s x).
{ intros x[Bcell|[Tcell|(q & b & k & In & Seg & Cell)]].
- apply(Words(n2w 88)(w2n bs+80-88)x);[left;left;auto|unfold YA in *;change(w2n(n2w 88:word 64))with 88;unfold sourceBase in Low;lia|unfold YA in Bcell;lia].
- apply(Words tx 72 x);[left;right;left;auto|exact Tcell|unfold YA in Tcell;lia].
- apply(Words b k x);[left;right;right;exists q;auto|exact Cell|].
assert(Buf:Yda(Ybp bs pl rows n log bo arr region tx)tx buf 64).
{ left;unfold Ybp,region;cbn[YoM Ypo];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
pose proof(proj2(proj1 Gr q In)buf 64 b k Buf Seg);unfold YS in *;unfold YA in Cell;lia. }
assert(Kept:Yla t top bs pl rows n bo arr tx log region more records zones /\YJ8 s t bs pl rows n bo arr tx log region).
{ refine(YaF6 s t hp top bs pl rows n bo arr tx log region segments records zones more records zones Snapshot Growth
(proj1 Span)ltac:(pose proof(w2n_lt hp);lia)ltac:(pose proof(w2n_lt hp);lia)D Byte _ _ _).
- split;[exact D|intros a C;apply Keep;left;exact C].
- split;[exact D|intros a C;apply Keep;right;left;exact C].
- intros xs ys X Y All q b len a In Seg Cell.
destruct(Ypk s hp hp bs tx _ _ old fresh xs ys _ _ B T Gr X Y All)as(<- & <-).
apply Keep;right;right;exists q,b,len;auto. }
exists top,more;split;[exact(proj1 Span)|split;[exact Growth|split;[exact GoalDir|split;[exact(proj1 Kept)|split;[|exact(proj2 Kept)]]]]].

intros h xs ys Ph B' T' Gr';unfold Yo in Ph;rewrite Ptr in Ph;injection Ph as <-.
destruct(Ya0l s t bs tx hp top _ old fresh xs ys ltac:(lia)TL(proj1 Span)B T Gr D Byte Keep B' T' Gr')as(<- & <-).
exists(Ydt r arrays);split.
- rewrite(Yao _ _(proj1 fill_preserves_builder_index)(Ygz,s)(YN _ _(proj1 M)_ _ Root)(proj2 fill_preserves_builder_index)_ _ Run);exact Global.
- split;[exact Width|split;[exact Order|split;[exact New|split;[|split]]]].
+ intros b len c k O Seg;exact(Away b len c k(or_introl(or_introl O))Seg).
+ intros b len c k O Seg;exact(Away b len c k(or_intror O)Seg).
+ exact(YXd s t hp top directory segments records zones r(Ydt r arrays)Dir SeparatedRanges New eq_refl Origin).
Qed.
End QhA.

Module QbCI.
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
Import QRt.
Open Scope N_scope.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Import alignment.
Import QgJ QcV.
Import Qaym Q3n ProtectedGlobal Qc7 Qa2X QLU QaL.
Import QF3 Qaqo QbM.
Import Qf8 Qaz QjW Qbc Q4A.
Import QhA Qac.
Theorem YbPH {F}(s t:state 64 F)bs pl rows n bo arr tx log builder keybuf segments records zones:
let buf:=YE bs in
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->w2n buf+64<=w2n arr+128 ->
YaV s bs pl rows n bo arr tx log builder ->
Yp3 s bs pl rows n bo arr tx log builder keybuf segments records zones ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->YdA s t(w2n buf)52 ->
Yp3 t bs pl rows n bo arr tx log builder keybuf segments records zones.
Proof.
intros buf Low Hi Early Group Index Globals D Byte Around.
destruct Group as(hp & old & fresh & H & A & Max & BL & TL & _ & _ & B & T & _ & Gr & Bounds).
destruct(Index hp old fresh H B T Gr)as(r & Name & Width & Order & Ready & Apart & Scratch & Catalog).
pose proof(Qf8.active_key_region bs pl rows n bo arr tx log builder)as Region.
intros h xs ys Ph B' T' Gr';unfold Yo in Ph;rewrite Globals,H in Ph;injection Ph as <-.
assert(Keep:forall x,active_record_cells bs tx(old++fresh)x ->memory t x=memory s x).
{ intros a[Bound|[Bound|(q & b & len & R & Seg & Cell)]];apply Around.
- unfold YA in Bound;lia.
- unfold YA in Bound;lia.
- pose proof(proj2(proj1 Gr q R)_ _ _ _ Region Seg);unfold YS,buf in *;unfold YA in Cell;lia. }
destruct(Ya0l s t bs tx hp hp _ old fresh xs ys ltac:(lia)TL(N.le_refl _)B T Gr D Byte Keep B' T' Gr')as(<- & <-).
exists r;split;[now rewrite Globals|split;[exact Width|split;[exact Order|split;[|exact(conj Apart(conj Scratch Catalog))]]]].
pose proof Ready as(L & W & Wide & Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(Yfr s t hp hp _ _ _(table_lanes r)_ Content(N.le_refl _)W eq_refl D Byte _).
intros b len x Seg Cell;apply Around;pose proof(Yc1 s hp r b len Ready Seg);unfold YA in Cell;right;lia.
Qed.
End QbCI.

Module QWZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qas.
Import Qy2 Qfv Qar Qbx Qa4 Qaq QaI Qad QZ Qb5 Qbn QaT Qa9 Qcq Qbm QaO Qbb QuA QbX QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdc QoG.
Import QRt.
Open Scope N_scope.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Import alignment.
Import QgJ QcV.
Import Qaym Q3n ProtectedGlobal Qc7 Qa2X QLU QaL.
Import QF3 Qaqo QbM.
Import QhA Qac.
Lemma Yalj {F}(s t:state 64 F)bs pl rows n bo arr tx log builder buf segments records zones:
Yl t=Yl s ->
Yp3 s bs pl rows n bo arr tx log builder buf segments records zones ->
Yp3 t bs pl rows n bo arr tx log builder buf segments records zones.
Proof.
intros Frame Index.
change(Yp3(Yl t)bs pl rows n bo arr tx log builder buf segments records zones).
rewrite Frame;exact Index.
Qed.

Theorem Yg4y {F}(s t:state 64 F)p buf bs pl rows n bo arr tx log segments records zones:
YAK p ->mapped s ->Ya s(strlit "kb")buf ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
YaV s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
Yp3 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)buf segments records zones ->
evaluate(p,s)=(None,t) ->Yp3 t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)buf segments records zones.
Proof.
intros Piece M K Low Hi Group Index Run.
destruct Group as(hp & old & fresh & H & A & Max & BL & TL & _ & _ & B & T & _ & Gr & Bounds).
destruct(Index hp old fresh H B T Gr)as(r & Name & Width & Order & Ready & Apart & Scratch & Catalog).
destruct(YKu s t buf p Piece(proj1 M)K ltac:(pose proof(w2n_lt tx);lia)Run)as(Loc & Around).
assert(Same:forall k,FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intro k;refine(ProtectedGlobal.globals_check_sound k _(Yvk k 5)p _ s t _(proj1 M)Run).
destruct Piece as[->|[->| ->]];reflexivity. }
destruct(active_key_region bs pl rows n log bo arr(BuilderKeyBuffer buf)tx buf eq_refl Hi)as(base0 & size0 & Cover & Bl & Bh).
assert(Region:Yda(Ybp bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx base0 size0)by(left;exact Cover).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
intros h xs ys Ph B' T' Gr';unfold Yo in Ph;rewrite Same,H in Ph;injection Ph as <-.
assert(Keep:forall x,active_record_cells bs tx(old++fresh)x ->memory t x=memory s x).
{ intros a[Bound|[Bound|(q & b & len & R & Seg & Cell)]];apply Around.
- unfold YA in Bound;lia.
- unfold YA in Bound;lia.
- pose proof(proj2(proj1 Gr q R)_ _ _ _ Region Seg);unfold YS in *;unfold YA in Cell;lia. }
destruct(Ya0l s t bs tx hp hp _ old fresh xs ys ltac:(lia)TL(N.le_refl _)B T Gr D Byte Keep B' T' Gr')as(<- & <-).
exists r;split;[now rewrite Same|split;[exact Width|split;[exact Order|split;[|exact(conj Apart(conj Scratch Catalog))]]]].
pose proof Ready as(L & W & Wide & Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(Yfr s t hp hp _ _ _(table_lanes r)_ Content(N.le_refl _)W eq_refl D Byte _).
intros b len x Seg Cell;apply Around;pose proof(Scratch buf 64 b len(conj eq_refl eq_refl)Seg).
unfold YS in *;unfold YA in Cell;lia.
Qed.
End QWZ.

Module Qbm7.
Import Qas.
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
Import QF3 Qbll Qcb QaLI QbM.

Import QhA QjO QmA.
Theorem Ydl7 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder(in_block:bool)row tab key value ret buf segments next records zones(external:word 64->N->Prop):
let owns:=Yda(Ybp bs pl rows n log bo arr builder tx)tx in
YaV s bs pl rows n bo arr tx log builder ->List.In row(if in_block then block_rows++[YaC]else tx_rows) ->
Yj s(if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall hp old fresh,List.Forall2(YaP s bs)(block_rows++[YaC])old ->
List.Forall2(YaP s tx)tx_rows fresh ->YdC s hp owns(old++fresh) ->
forall a,Yct key(record_key_size row)a ->exists b len,(owns b len \/external b len \/exists q,List.In q(old++fresh) /\Yv q<>tab /\YV q b len) /\YA b len a) ->
(forall hp,Yo s hp ->forall b len,external b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
(forall hp old fresh,Yo s hp ->List.Forall2(YaP s bs)(block_rows++[YaC])old ->
List.Forall2(YaP s tx)tx_rows fresh ->YdC s hp owns(old++fresh) ->
forall item,List.In item(old++fresh) ->Yat external item) ->
Yp3 s bs pl rows n bo arr tx log builder buf segments records zones ->
(forall b len,segments b len ->next b len) ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
Yp3 t bs pl rows n bo arr tx log builder buf next records zones /\
(exists hp top r,Yo s hp /\Yo t top /\
FLOOKUP(globals s)(Yae false)=Some(ValWord(Yv r)) /\
FLOOKUP(globals t)(Yae false)=FLOOKUP(globals s)(Yae false) /\
Yay s hp r /\Yay t top r).
Proof.
intros owns G Member Slot M T K V Fit Query BoundsExternal ApartExternal Index Ext Run.
destruct G as(hp & old & fresh & H & Al & Limit & BsFit & TxFit & Bs & Ts & B & Y & ND & Gr & Bounds).
destruct(Index hp old fresh H B Y Gr)as(r & Name & Width & Order & Ready & Apart & Scratch & SeparatedRanges).
set(extra:=fun b len=>YV r b len \/external b len).
assert(Extra:forall h,Yo s h ->forall b len,extra b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n h).
{ intros h P b len[Segment|Other];[|exact(BoundsExternal h P b len Other)].
unfold Yo in P;rewrite H in P;injection P as <-.
destruct Ready as(L & _ & Wide & Content);exact(YgU s hp _ _ _ _ Content L Wide b len Segment). }
assert(Sep:forall h xs ys,Yo s h ->List.Forall2(YaP s bs)(block_rows++[YaC])xs ->
List.Forall2(YaP s tx)tx_rows ys ->YdC s h owns(xs++ys) ->
forall item,List.In item(xs++ys) ->Yat extra item).
{ intros h xs ys P B' Y' Gr' item In b len c k[Segment|Other]Field.
2:{ exact(ApartExternal h xs ys P B' Y' Gr' item In b len c k Other Field). }
destruct(Ypk s hp h bs tx _ _ old fresh xs ys _ _ B Y Gr B' Y' Gr')as(<- & <-).
pose proof(Apart c k b len(or_intror(or_intror(ex_intro _ item(conj In Field))))Segment)as Separate'.
unfold YS in *;tauto. }
assert(Orig:YaV s bs pl rows n bo arr tx log builder)by(exists hp,old,fresh;tauto).
assert(QueryWithIndex:forall h xs ys,List.Forall2(YaP s bs)(block_rows++[YaC])xs ->
List.Forall2(YaP s tx)tx_rows ys ->YdC s h owns(xs++ys) ->
forall a,Yct key(record_key_size row)a ->exists b len,(owns b len \/extra b len \/
exists q,List.In q(xs++ys) /\Yv q<>tab /\YV q b len) /\YA b len a).
{ intros h xs ys X Z All a Q;destruct(Query h xs ys X Z All a Q)as(b & len & R & W).
exists b,len;split;[unfold extra;tauto|exact W]. }
destruct(YcRj s t bs pl rows n bo arr tx log builder in_block row tab key value ret extra
Orig Member Slot M T K V Fit QueryWithIndex Extra Sep Run)as(top & os & fs & P & Align & Hi & Bo & Tf & Full & Grow & Keep & _).
assert(SameName:FLOOKUP(globals t)(Yae false)=FLOOKUP(globals s)(Yae false))
by(exact(Yao _ _(proj1 fill_preserves_builder_index) (Yh guestFn_htab_set,s)(proj1 M)eq_refl _ _ Run)).
assert(ReadyAtExit:Yay t top r).
{ pose proof Ready as(L & W & Wide & Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Endian & _).
apply(Yfr s t hp top _ _ _(table_lanes r)_ Content(Grow hp H)W eq_refl Dom Endian).
intros b len x Seg Cell;exact(Keep b len x(or_intror(or_introl Seg))Cell). }
split;[|exists hp,top,r;exact(conj H(conj P(conj Name(conj SameName(conj Ready ReadyAtExit)))))].
intros h xs ys P' B' T' Gr';unfold Yo in P';rewrite P in P';injection P' as <-.
destruct(Ypk t top top bs tx _ _ os fs xs ys _ _ Bo Tf Full B' T' Gr')as(<- & <-).
exists r;split.
- now rewrite SameName.
- split;[exact Width|split;[exact Order|split]].
+ exact ReadyAtExit.
+ split;[|split;[exact Scratch|]].
* intros b len c k Own Seg;destruct Own as[Pfx|[Tx|(q & In & Sq)]].
-- exact(Apart b len c k(or_introl Pfx)Seg).
-- exact(Apart b len c k(or_intror(or_introl Tx))Seg).
-- destruct(proj2(proj1 Full q In)c k b len(or_intror(or_introl Seg))Sq);unfold YS;auto.
* intros b len Piece;destruct(SeparatedRanges b len Piece)as((p & size & Owned & L & U) & Away).
split;[exists p,size;auto|exact Away].
Qed.

Theorem YhWo {F}(s t:state 64 F)bs pl rows n bo arr tx log builder(in_block:bool)row tab key value ret buf segments next records zones(external:word 64->N->Prop):
let owns:=Yda(Ybp bs pl rows n log bo arr builder tx)tx in
YaV s bs pl rows n bo arr tx log builder ->List.In row(if in_block then block_rows++[YaC]else tx_rows) ->
Yj s(if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall hp old fresh,List.Forall2(YaP s bs)(block_rows++[YaC])old ->
List.Forall2(YaP s tx)tx_rows fresh ->YdC s hp owns(old++fresh) ->
forall a,Yct key(record_key_size row)a ->exists b len,(owns b len \/external b len \/exists q,List.In q(old++fresh) /\Yv q<>tab /\YV q b len) /\YA b len a) ->
(forall hp,Yo s hp ->forall b len,external b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
(forall hp old fresh,Yo s hp ->List.Forall2(YaP s bs)(block_rows++[YaC])old ->
List.Forall2(YaP s tx)tx_rows fresh ->YdC s hp owns(old++fresh) ->
forall item,List.In item(old++fresh) ->Yat external item) ->
Yp3 s bs pl rows n bo arr tx log builder buf segments records zones ->
(forall b len,segments b len ->next b len) ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
Yp3 t bs pl rows n bo arr tx log builder buf next records zones.
Proof.
intros owns G Member Slot M T K V Fit Query BoundsExternal ApartExternal Index Ext Run.
exact(proj1(Ydl7 s t bs pl rows n bo arr tx log builder in_block row tab key value ret buf
segments next records zones external G Member Slot M T K V Fit Query BoundsExternal ApartExternal Index Ext Run)).
Qed.

Theorem Yegz {F}(s t:state 64 F)bs pl rows n bo arr tx log builder(in_block:bool)row tab key value ret buf segments next records zones:
let owns:=Yda(Ybp bs pl rows n log bo arr builder tx)tx in
YaV s bs pl rows n bo arr tx log builder ->List.In row(if in_block then block_rows++[YaC]else tx_rows) ->
Yj s(if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall hp old fresh,List.Forall2(YaP s bs)(block_rows++[YaC])old ->
List.Forall2(YaP s tx)tx_rows fresh ->YdC s hp owns(old++fresh) ->
forall a,Yct key(record_key_size row)a ->exists b len,(owns b len \/exists q,List.In q(old++fresh) /\Yv q<>tab /\YV q b len) /\YA b len a) ->
Yp3 s bs pl rows n bo arr tx log builder buf segments records zones ->
(forall b len,segments b len ->next b len) ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
Yp3 t bs pl rows n bo arr tx log builder buf next records zones.
Proof.
intros owns G Member Slot M T K V Fit Query Index Ext Run.
eapply(YhWo s t bs pl rows n bo arr tx log builder in_block row tab key value ret buf segments next records zones
(fun _ _=>False)G Member Slot M T K V Fit);[|intros;contradiction|intros ? ? ? ? ? ? ? ? ? ? ? ? Bad;contradiction|exact Index|exact Ext|exact Run].
intros hp old fresh B Y Gr a Q;destruct(Query hp old fresh B Y Gr a Q)as(b & len & R & W).
exists b,len;split;[tauto|exact W].
Qed.
End Qbm7.

Module QbNK.
Import Qas.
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
Import Qf8 Qaz.
Import alignment.
Import QjG Qc4 QgC QjO QeU Qcb Qbpb.
Import QhA QWZ Qbm7.
Theorem YfAx {F}(s t:state 64 F)bs pl rows n bo arr tx log builder keybuf segments next records zones:
mapped s ->YaV s bs pl rows n bo arr tx log builder ->
Yp3 s bs pl rows n bo arr tx log builder keybuf segments records zones ->
(forall b len,segments b len ->next b len) ->
let addr:=YE bs in w2n addr+64<=dimword 64 ->Ya s(strlit "k")addr ->evaluate(YdR 40 "k",s)=(None,t) ->
Yp3 t bs pl rows n bo arr tx log builder keybuf next records zones.
Proof.
intros M G Index Ext addr FitKey Addr Run.
pose proof G as(hp & old & fresh & _ & _ & _ & BsFit & TxFit & Bs & Ts & Block & Tx & _ & Gr & Bounds).
set(row:=Build_record_table 40 52 56 8).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct(Ybg s tx tx_rows fresh row Tx Member)as(pre & item & post & _ & (Slot & _)).
destruct(YkP s t 40 "k" tx(Yv item)addr(proj1 M)Ts Slot Addr Run)
as(en & fin & rv & T & K & V & Entry & Body & Exit).
assert(Ge:YaV en bs pl rows n bo arr tx log builder)
by(change(YaV(Yl en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(Se:Yj en tx(record_offset row)=Word(Yv item))
by(change(Yj(Yl en)tx(record_offset row)=Word(Yv item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Covered:forall a,Yct addr(record_key_size row)a ->exists b len,Yda(Ybp bs pl rows n log bo arr builder tx)tx b len /\YA b len a).
{ intros cell(j & J & ->);change(j<52)in J;exists addr,64;split;[apply active_key_region|].
unfold YA;rewrite(Ynn addr 52 j ltac:(lia)J).
assert(A:aligned 3 addr)by(apply aligned_align);apply aligned_w2n in A;change(w2n addr mod 8=0)in A.
pose proof(N.div_mod(w2n addr)8 ltac:(discriminate));lia. }
assert(Ie:Yp3 en bs pl rows n bo arr tx log builder keybuf segments records zones)
by(exact(Yalj s en bs pl rows n bo arr tx log builder keybuf segments records zones Entry Index)).
refine(Yalj fin t bs pl rows n bo arr tx log builder keybuf next records zones Exit _).
refine(Yegz en fin bs pl rows n bo arr tx log builder false row(Yv item)addr(n2w 1)rv keybuf segments next records zones
Ge Member Se Me T K V ltac:(change(w2n addr+52<=dimword 64);lia)_ Ie Ext Body).
intros h xs ys B Y Group a Q;destruct(Covered a Q)as(b & len & R & C);exists b,len;auto.
Qed.
End QbNK.

Module Qtn.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QdV QbI QaO Qco QeQ Qad Qae Qac QaI QU Qaq Qe2 QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qda QfJ Qf4 QfL Qhg QiA Qzl Qdk.
Import Qds QcD QfT QcT QaF QpO Qpn QkX Qc9 Qfu.
Import lemmas.
Import Qbs QaB Qfw Qat Qtc QkX.
Import panLang.
Import QlY Qe2 QbT Qah Qtl.
Import Parameters.
Import alignment.
Import Qf0 QaZ Qir Qcp Qx0 Qdy QaT.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qev Qaq QfL.
Import Qbd Qam QWI QKr Qbe Qag Qaf Qab Qdl Qui QcQ QbD Qgh.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QLH QjW Qbc.
Import Q5C QPd.
Import QBy Qth.
Import Q1r.
Import QgJ Qf8 Q4A QbX Qaz.
Import QF3 QbGa QbNI QbNJ QA0.
Import Qpv QjG Qc4 QgC Qr1 QmA Qe4.
Import Q78 QaEy QeU.
Import QbCI QhA QbNK.
Import QSj Qb5 Qbn.
Theorem YhWt {F}(s t:state 64 F)hp tab segments records zones bs pl rows n bo arr tx log builder keybuf rv:
let buf:=YE bs in mapped s ->YcF s hp tab segments records zones ->
YaV s bs pl rows n bo arr tx log builder ->
Yp3 s bs pl rows n bo arr tx log builder keybuf segments records zones ->
Yla s hp bs pl rows n bo arr tx log builder segments records zones ->
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->w2n buf+64<=w2n arr+128 ->
Ywc segments buf 52 ->Yaoh records zones buf 52 ->
evaluate(getcode,s)=(Some(panSem.Return rv),t) ->
exists top more,w2n hp<=w2n top /\YoA hp segments records zones more records zones /\YcF t top tab more records zones /\
Yla t top bs pl rows n bo arr tx log builder more records zones /\YaV t bs pl rows n bo arr tx log builder /\
Yp3 t bs pl rows n bo arr tx log builder keybuf more records zones /\YJ8 s t bs pl rows n bo arr tx log builder /\
(forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a).
Proof.
intros buf M Dir G Index Snapshot Sk Lo End Early Covered Away Run.
pose proof Dir as(P & _);pose proof G as(h & old & fresh & H & Al & High & BsFit & TxFit & Rest);unfold Yo in H;rewrite P in H;injection H as <-.
refine(YchG s t hp tab segments records zones buf rv
(fun x stop more=>Yla x stop bs pl rows n bo arr tx log builder more records zones /\
YaV x bs pl rows n bo arr tx log builder /\
Yp3 x bs pl rows n bo arr tx log builder keybuf more records zones /\YJ8 s x bs pl rows n bo arr tx log builder /\
(forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory x a=memory s a))
M Dir Sk ltac:(pose proof(w2n_lt tx);lia)Covered Away(conj Snapshot(conj G(conj Index(conj(fun _ H=>H)(fun _ _ _=>eq_refl)))))_ _ Run).
- intros x y stop more Grow Data Dom Byte(Snap & Gr & Ix & Retained & Earlier).
assert(Keep:YdA x y(w2n buf)52)
by(intros a _;rewrite(f_equal fst Data:memory y=memory x);reflexivity).
assert(Gl:globals y=globals x)by(exact(f_equal snd Data)).
destruct(Ya2R x y stop bs pl rows n bo arr tx log builder more records zones Snap Lo End ltac:(lia)Dom Byte Keep)
as(Tables & Retains).
split;[exact Tables|].
split.
+ exact(Y2C x y bs pl rows n bo arr tx log builder Gr Lo End Gl Dom Byte Keep).
+ split.
* exact(YbPH x y bs pl rows n bo arr tx log builder keybuf more records zones Lo End Early Gr Ix Gl Dom Byte Keep).
* split.
-- intros r Present;exact(Retains r(Retained r Present)).
-- intros a L E;rewrite(f_equal fst Data:memory y=memory x);exact(Earlier a L E).
- intros u mid At Key D Gl Dom Byte W Mark.
pose proof(path_mapped _ _ _ _ M At)as Me.
pose proof(Y2C s u bs pl rows n bo arr tx log builder G Lo End Gl Dom Byte W)as Gu.
pose proof(YbPH s u bs pl rows n bo arr tx log builder keybuf segments records zones Lo End Early G Index Gl Dom Byte W)as Iu.
assert(Fit:w2n buf+64<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct(Ya2R s u hp bs pl rows n bo arr tx log builder segments records zones Snapshot Lo End TxFit Dom Byte W)
as(TablesU & Retained).
destruct(YchF u mid hp tab segments records zones bs pl rows n bo arr tx log builder Me D Gu
TablesU Fit Key Mark)
as(top & more & Grow & Progress & Final & Tables & Retains).
exists top,more;split;[exact Grow|split;[exact Progress|split;[exact Final|split;[exact Tables|split]]]].
+ exact(proj1(YaCl u mid bs pl rows n bo arr tx log builder Me Gu Fit Key Mark)).
+ split.
* exact(YfAx u mid bs pl rows n bo arr tx log builder keybuf segments more records zones Me Gu Iu(proj1 Progress)Fit Key Mark).
* split.
-- intros r Present;exact(Retains r(Retained r Present)).
-- intros a L E.
destruct(YaCl u mid bs pl rows n bo arr tx log builder Me Gu Fit Key Mark)as(_ & Words).
assert(Prefix:Yda(Ybp bs pl rows n log bo arr builder tx)tx
(n2w 88)(w2n bs+80-88))by(left;unfold Ybp;right;right;right;right;right;auto).
rewrite(Words _ _ a Prefix);[apply W;left;lia|].
unfold YA;change(w2n(n2w 88:word 64))with 88;lia.
Qed.

Theorem Ybcn {F}(s t:state 64 F)hp tab segments records zones bs pl rows n bo arr tx log builder keybuf rv:
let buf:=YE bs in mapped s ->YcF s hp tab segments records zones ->
YaV s bs pl rows n bo arr tx log builder ->
Yp3 s bs pl rows n bo arr tx log builder keybuf segments records zones ->
Yla s hp bs pl rows n bo arr tx log builder segments records zones ->
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->w2n buf+64<=w2n arr+128 ->
Ywc segments buf 52 ->Yaoh records zones buf 52 ->
evaluate(getcode,s)=(Some(panSem.Return rv),t) ->
exists top more,w2n hp<=w2n top /\YoA hp segments records zones more records zones /\YcF t top tab more records zones /\
Yla t top bs pl rows n bo arr tx log builder more records zones /\YaV t bs pl rows n bo arr tx log builder /\
Yp3 t bs pl rows n bo arr tx log builder keybuf more records zones /\YJ8 s t bs pl rows n bo arr tx log builder.
Proof.
intros buf M Dir G Index Snapshot Sk Lo End Early Covered Away Run.
destruct(YhWt s t hp tab segments records zones bs pl rows n bo arr tx log builder keybuf rv
M Dir G Index Snapshot Sk Lo End Early Covered Away Run)as(top & more & Span & Growth & Final & Tables & Stable & Ix & Write & _).
exists top,more;exact(conj Span(conj Growth(conj Final(conj Tables(conj Stable(conj Ix Write)))))).
Qed.
End Qtn.

Module QaZX.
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
Import QN QT QU Qak QY QaX QaF QaJ Qkr Qa7 QiG.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qqq QIJ Qat QQ Qad Qae QfZ Qbc QnG QZ Qav QaC.
Import QNn QaB.
Import QSp.
Import QSB QaL QfB.
Import QrJ QwR.
Import QQq QrA Qg0.
Import QDS QaF Qak QY.
Import Qti QO7 QJ Qbs Qac.
Import alignment.
Import Parameters.
Import Qg7 QaO QbI QaI QfZ QZ.
Import QRU Qde.
Import QRf.

Import Qdk Qco QfL QkA Qh6 Qaq QfJ QQ.
Import Qab Qaa Qaf QUT QPj Qr1 QXW QS5 Qew Qah.
Import list.
Import QxM Qbd.
Local Opaque guestAst.
Import QWF QcD QdF Qjb.
Import Qs5 QFe.
Import QbSo QbJq Qch Qax Qao QagK QbJ QcG.
Import Qbwh.
Import Qc2 Qdy QaU Qo2.
Definition YcyI(storage:bool):list(exp 64):=if storage then
[RField 1(loc "sl");Const(n2w 40);loc "idx"]else
[panLang.Load One(Op Add[RField 1(loc "m");loc "which"]);loc "esz";loc "idx"].
Definition Yahp storage:=Call(Some(None,None))(strlit "bal_list_remove_idx")(YcyI storage).
Definition Yc5l(p:prog 64):=match p with
|Dec n _ _(Dec ptr _ _(Dec i _ _(Seq(While _(Seq(If _(Seq(If _(Call _ f _)_)_)_)_) ) (panLang.Return _))))=>
bool_decide(n=strlit "n" /\ptr=strlit "p" /\i=strlit "i" /\f=strlit "memcpy")
|_=>false end.
Definition YgSq(f:funname):=bool_decide(f=strlit "bal_list_remove_idx").
Example removal_callers_checked:
forallb(YqF Yc5l YgSq)(functions guestAst)=true /\
forallb(YaE(YhI Yc5l(fun _=>false))(fun _=>true))(functions guestAst)=true /\
(YeS(Qdy.invokes_name(strlit "bal_list_remove_idx"))Ybk=
[Yahp true;Yahp false] \/YeS(Qdy.invokes_name(strlit "bal_list_remove_idx"))Ybk=[Yahp false;Yahp true]).
Proof. vm_compute;split;[reflexivity|split;[reflexivity|first[left;reflexivity|right;reflexivity]]]. Qed.
End QaZX.

Module QYj.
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
Import QaZX Qc2 Qag8 QaZ QUh QFe QG QbJ QJ Qaf QN QT QU Qs5 Qac.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition YaDC(storage:bool):=if storage then strlit "sl" else strlit "m".
Definition Yc5o(storage:bool):exp 64:=if storage then loc "t" else Var Global(strlit "bal_accounts").
Definition Yc5m(storage:bool):exp 64:=if storage then loc "slot" else loc "addr".
Definition Ybxw:prog 64:=panLang.Return(Const(n2w 0)).
Definition YaQ4 storage:=If(Cmp Equal(RField 0(Var Local(YaDC storage)))(Const(n2w 0)))Ybxw Skip.
Definition YeZL(storage:bool):=if storage then
Seq(If(Cmp Equal(panLang.Load One(Op Add[RField 1(loc "sl");Const(n2w 8)]))(Const(n2w 0)))
(Call(Some(None,None))(strlit "htab_del")[loc "t";loc "slot"])Skip)Ybxw else Ybxw.
Definition YaQ5 storage:=Seq(Yahp storage)(YeZL storage).
Definition Yb8P storage:=Seq(YaQ4 storage)(YaQ5 storage).
Definition Yahq storage:=DecCall(YaDC storage)(Comb[One;One])(strlit "htab_get")[Yc5o storage;Yc5m storage](Yb8P storage).
Definition Yc5n:=[binding_tail;seq_second;seq_first].
Definition Yb8Q storage(p:prog 64):=match p with
|Call _ f[panLang.Load _ _;_;_]=>negb storage &&bool_decide(f=strlit "bal_list_remove_idx")
|Call _ f[RField _ _;_;_]=>storage &&bool_decide(f=strlit "bal_list_remove_idx")
|_=>false end.
Example removal_route_checked storage:unique_route Yc5n(Yb8Q storage)(Yahq storage)(Yahp storage) /\scope_route Yc5n(Yb8Q storage)Ybk.
Proof. destruct storage;vm_compute;repeat split;reflexivity. Qed.
End QYj.

Module Qdow.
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
Import QN QT QU Qak QY QaX QaF QaJ Qkr Qa7 QiG.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qqq QIJ Qat QQ Qad Qae QfZ Qbc QnG QZ Qav QaC.
Import QNn QaB.
Import QSp.
Import QSB QaL QfB.
Import QrJ QwR.
Import QQq QrA Qg0.
Import QDS QaF Qak QY.
Import Qti QO7 QJ Qbs Qac.
Import alignment.
Import Parameters.
Import Qg7 QaO QbI QaI QfZ QZ.
Import QRU Qde.
Import QRf.

Import Qdk Qco QfL QkA Qh6 Qaq QfJ QQ.
Import Qab Qaa Qaf QUT QPj Qr1 QXW QS5 Qew Qah.
Import list.
Import QxM Qbd.
Local Opaque guestAst.
Import QWF QcD QdF Qjb.
Import Qs5 QFe.
Import QbSo QbJq Qch Qax Qao QagK QbJ QcG.
Import Qbwh.
Import Qc2 Qdy QaU Qo2.
Import QaZX QYj QaiP.
Import Qbi Qaf Qaa Qaum QatW.
Definition Ycll(p:prog 64):=match p with
|DecCall _ _ f[Var Global tab;Var Local arg]_=>bool_decide(f=strlit "htab_get" /\tab=strlit "bal_accounts" /\arg=strlit "addr")
|_=>false end.
Definition Ydse f:=YaSy f &&negb(existsb(fun k=>bool_decide(k=f))(strlit "bal_ensure_account"::Yfhm)).
Example directory_lookup_excluded:forallb(YaE Ycll Ydse)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YglE {F} dst sh args tail(s t:state 64 F)q:
code s=Yi ->excludes_site Ycll Ydse tail=true ->
reached(DecCall dst sh(strlit "htab_get")args tail)s q t ->Ycll q=true ->t=s.
Proof.
intros C Safe At Mark;destruct(Ya5 _ _ _ _ At)as[(_ & E)|(p & u & Edge & More)];[congruence|].
assert(Cu:code u=Yi)by(eapply YN;[exact C|eapply reached_child;[apply reached_root|exact Edge]]).
assert(X:excludes_site Ycll Ydse p=true).
{ inversion Edge;subst;[eapply Yeh;[exact directory_lookup_excluded|exact C|eassumption|reflexivity]|assumption]. }
pose proof(YaT _ _ directory_lookup_excluded _ _ _ _ Cu X More);congruence.
Qed.
Definition first_tail(p:prog 64):=match p with DecCall _ _ _ _ next=>next|_=>Skip end.
Local Abbreviation ensure := (Yh guestFn_bal_ensure_account).
Lemma YlIj {F} root(s t:state 64 F)q key:
List.In root YYT ->code s=Yi ->Ya s(strlit "addr")key ->
reached root s q t ->(q=ensure \/q=Yahq false) ->
Yl t=Yl s /\Ya t(strlit "addr")key.
Proof.
intros V C Key At Which.
assert(Mark:Ycll q=true)by(destruct Which as[->| ->];reflexivity).
assert(Tail:excludes_site Ycll Ydse(first_tail root)=true)by(destruct V as[<-|[<-|[<-|[<-|[]]]]];reflexivity).
assert(Entry:root=Yahq false \/root=DecCall(strlit "ad")One(strlit "bal_ensure_account")[loc "addr"](first_tail root))
by(destruct V as[<-|[<-|[<-|[<-|[]]]]];first[left;reflexivity|right;reflexivity]).
destruct Entry as[->|R].
- assert(E:t=s)by(eapply YglE;[exact C|exact Tail|exact At|exact Mark]);subst;auto.
- remember(first_tail root)as tail;clear Heqtail;subst root.
destruct(Ya5 _ _ _ _ At)as[(E & _)|(p & u & Edge & More)];[subst q;discriminate Mark|].
assert(Cu:code u=Yi)by(eapply YN;[exact C|eapply reached_child;[apply reached_root|exact Edge]]).
inversion Edge;subst.
+ match goal with H:QJ.entry_call _ _ _ _ _ _ |- _=>destruct H as(vals & Args & Look & Tick)end.
change(extra.OPT_MMAP(eval s)[loc "addr"]=Some vals)in Args;cbn[extra.OPT_MMAP]in Args;change(eval s(loc "addr")=Some(ValWord key))in Key;rewrite Key in Args;injection Args as <-.
assert(Decl:FLOOKUP Yi(strlit "bal_ensure_account")=Some([(strlit "addr",One)],(ensure,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- _|discriminate Look].
lazymatch type of More with reached(DecCall ?dst ?sh _ ?args ?body) ?en _ _=>assert(E:t=en)by(exact(YglE dst sh args body en t q Cu eq_refl More Mark))end;subst t;split;reflexivity.
+ pose proof(YaT _ _ directory_lookup_excluded _ _ _ _ Cu Tail More);congruence.
Qed.
End Qdow.

Module QavK.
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
Import QN QT QU Qak QY QaX QaF QaJ Qkr Qa7 QiG.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qqq QIJ Qat QQ Qad Qae QfZ Qbc QnG QZ Qav QaC.
Import QNn QaB.
Import QSp.
Import QSB QaL QfB.
Import QrJ QwR.
Import QQq QrA Qg0.
Import QDS QaF Qak QY.
Import Qti QO7 QJ Qbs Qac.
Import alignment.
Import Parameters.
Import Qg7 QaO QbI Qco QaI QfZ QZ.
Import QRU Qde.
Import QRf QPj QS5.

Import QacZ Qs5.
Import QkA QxM QUT Qaa Qr1 Qew Qah.
Local Opaque guestAst.
Import QzI QaWJ Qx1 QaVZ QG QbT Qaq.
Import Qab QaZU QaZV.
Import Qak7 Qa39 QmA QaZW QajD Qiz.
Import QamV Qbwh Qax Qch QaL QrJ.
Import QcW3 QatW.
Import Qaum Qdow QaiP QYj.
Theorem YamH {F} root(s t:state 64 F)q frame:
List.In root YYT ->code s=Yi ->Yaan s frame ->reached root s q t ->
(q=Yh guestFn_bal_ensure_account \/q=Yahq false) ->Yaan t frame.
Proof.
intros V C(hp & tab & key & segments & regions & H & A & Hi & Lo & Name & Key & I & Bounds & Query & Fit & Bound & Away & Coverage)At Which.
destruct(YlIj root s t q key V C Key At Which)as(Fr & K).
exists hp,tab,key,segments,regions;split;[change(Yo(Yl t)hp);rewrite Fr;exact H|split;[exact A|split;[exact Hi|split;[exact Lo|split]]]].
- change(FLOOKUP(globals(Yl t))(strlit "bal_accounts")=Some(ValWord tab));rewrite Fr;exact Name.
- split;[exact K|split;[change(Ym3(Yl t)hp tab 20 24 segments(fun u=>YEP u regions));rewrite Fr;exact I|]].
exact(conj Bounds(conj Query(conj Fit(conj Bound(conj Away Coverage))))).
Qed.
End QavK.

Module Qdox.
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
Import QN QT QU Qak QY QaX QaF QaJ Qkr Qa7 QiG.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qqq QIJ Qat QQ Qad Qae QfZ Qbc QnG QZ Qav QaC.
Import QNn QaB.
Import QSp.
Import QSB QaL QfB.
Import QrJ QwR.
Import QQq QrA Qg0.
Import QDS QaF Qak QY.
Import Qti QO7 QJ Qbs Qac.
Import alignment.
Import Parameters.
Import Qg7 QaO QbI QaI QfZ QZ.
Import QRU Qde.
Import QRf.

Import Qdk Qco QfL QkA Qh6 Qaq QfJ QQ.
Import Qab Qaa Qaf QUT QPj Qr1 QXW QS5 Qew Qah.
Import list.
Import QxM Qbd.
Local Opaque guestAst.
Import QWF QcD QdF Qjb.
Import Qs5 QFe.
Import QbSo QbJq Qch Qax Qao QagK QbJ QcG.
Import Qbwh.
Import Qiz QDI Qc9 QmG.
Import QajT.
Import QaY Qc2 QacZ.
Import QbN.
Import Qag8 QaZ QUh QG.
Import Q9d QPi QdB.
Definition YdHS:=Dec(strlit "l")One(YkL(strlit "ad")24)YawW.
Definition nonce_route:=[binding_tail;declaration_tail].
Definition YeLC(p:prog 64):=match p with
|Dec n _ _(Dec ptr _ _(Dec i _ _(Seq(While _ _) (DecCall _ _ f[Var Local _;Const sz]_))))=>
bool_decide(n=strlit "n" /\ptr=strlit "p" /\i=strlit "i" /\f=strlit "lst_push" /\w2n sz=16)
|_=>false end.
Example nonce_route_checked:unique_route nonce_route YeLC(Yh guestFn_add_nonce_change)YawW /\scope_route nonce_route YeLC Ybk.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qdox.

Module Qdoy.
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
Import QN QT QU Qak QY QaX QaF QaJ Qkr Qa7 QiG.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qqq QIJ Qat QQ Qad Qae QfZ Qbc QnG QZ Qav QaC.
Import QNn QaB.
Import QSp.
Import QSB QaL QfB.
Import QrJ QwR.
Import QQq QrA Qg0.
Import QDS QaF Qak QY.
Import Qti QO7 QJ Qbs Qac.
Import alignment.
Import Parameters.
Import Qg7 QaO QbI QaI QfZ QZ.
Import QRU Qde.
Import QRf.

Import Qdk Qco QfL QkA Qh6 Qaq QfJ QQ.
Import Qab Qaa Qaf QUT QPj Qr1 QXW QS5 Qew Qah.
Import list.
Import QxM Qbd.
Local Opaque guestAst.
Import QWF QcD QdF Qjb.
Import Qs5 QFe.
Import QbSo QbJq Qch Qax Qao QagK QbJ QcG.
Import Qbwh.
Import Qiz QDI Qc9 QmG.
Import QajT.
Import QaY Qc2 QacZ.
Import QbN.
Import Qag8 QaZ QUh QG.
Import Q9d QPi QdB.
Import Qdox QaiP.
Theorem YlIp {F} root(start before caller:state 64 F)l:
List.In root YYT ->code start=Yi ->reached QG.entry_call start root before ->
reached root before YawW caller ->Ya caller(strlit "l")l ->
exists en fin ad,reached root before(Yh guestFn_bal_ensure_account)en /\
evaluate(Yh guestFn_bal_ensure_account,en)=(Some(panSem.Return(ValWord ad)),fin) /\
Yl caller=Yl fin /\Yj fin ad 24=Word l.
Proof.
intros V C Enter Here L.
assert(Scope:scope_route nonce_route YeLC root)by(destruct V as[<-|[<-|[<-|[<-|[]]]]];vm_compute;repeat split;reflexivity).
destruct(Ybxg _ _ _ _ _ _ _ _(proj1 nonce_route_checked)Scope C Enter Here)
as(x & X & p & a & D & Bind & q & b & E & DecStep & Id & End).
change(Some YdHS=Some p)in D;injection D as <-.
change(Some YawW=Some q)in E;injection E as <-;subst b.
unfold YdHS in DecStep;inversion DecStep;subst.
match goal with H:eval _ _=Some ?v |- _=>unfold Ya in L;cbn[set_var set_locals locals]in L;rewrite FLOOKUP_UPDATE in L;change(Some v=Some(ValWord l))in L;injection L as -> end.
change(child_run(DecCall(strlit "ad")One(strlit "bal_ensure_account")[loc "addr"]YdHS)x YdHS a)in Bind.
inversion Bind;subst.
all:match goal with H:QJ.entry_call _ _ _ _ _ _ |- _=>pose proof H as Ent;destruct H as(vs & Args & Look & Tick);unfold lookup_code in Look;rewrite(YN _ _(YN _ _ C _ _ Enter)_ _ X)in Look end.
all:assert(Decl:FLOOKUP Yi(strlit "bal_ensure_account")=Some([(strlit "addr",One)],(Yh guestFn_bal_ensure_account,One)))by(vm_compute;reflexivity);rewrite Decl in Look;destruct(_ && _)%bool in Look;[|discriminate Look].
- discriminate Look.
- injection Look as <- _ Ty;destruct val as[[ad]| |];try discriminate Ty.
match goal with H:eval ?u _=Some(ValWord l) |- _=>destruct(YJV u(strlit "ad")24 l H)as(other & A & Slot)end.
unfold Ya in A;cbn[set_var set_locals locals]in A;rewrite FLOOKUP_UPDATE in A;injection A as <-.
eexists _,_,_;split;[eapply reached_child;[exact X|eapply bound_run;exact Ent]|split;[eassumption|split;[reflexivity|exact Slot]]].
Qed.
End Qdoy.

Module Qdoz.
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
Import QN QT QU Qak QY QaX QaF QaJ Qkr Qa7 QiG.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qqq QIJ Qat QQ Qad Qae QfZ Qbc QnG QZ Qav QaC.
Import QNn QaB.
Import QSp.
Import QSB QaL QfB.
Import QrJ QwR.
Import QQq QrA Qg0.
Import QDS QaF Qak QY.
Import Qti QO7 QJ Qbs Qac.
Import alignment.
Import Parameters.
Import Qg7 QaO QbI Qco QaI QfZ QZ.
Import QRU Qde.
Import QRf QPj QS5.

Import QacZ Qs5.
Import QkA QxM QUT Qaa Qr1 Qew Qah.
Local Opaque guestAst.
Import QzI QaWJ Qx1 QaVZ QG QbT Qaq.
Import Qab QaZU QaZV.
Import Qak7 Qa39 QmA QaZW QajD Qiz.
Import QamV Qbwh Qax Qch QaL QrJ.
Import QatW Qdoy QaiP Q9d.
Theorem YkKZ {F} root(start before:state 64 F)frame:
List.In root YYT ->mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start root before ->
(forall en,reached root before(Yh guestFn_bal_ensure_account)en ->YaDI en frame) ->
forall u l,reached root before YawW u ->Ya u(strlit "l")l ->forall h,Yo u h ->YeLG u l h frame.
Proof.
intros Root M B Enter Directory u l At L h Ptr.
destruct(YlIp root start before u l Root(proj1 M)Enter At L)
as(en & fin & ad & Here & Run & Fr & Slot).
destruct(Directory en Here)as(hp & accounts & key & segments & residents & H & A & Hi & Lo & Table & Key & I & Bounds & Query & Fit & Bound & Away).
destruct(YfTK start en fin hp accounts key ad segments residents M B(Yn _ _ _ _ _ _ Enter Here)
H A Hi Lo Table Key I Bounds Query Fit Run)as(next & more & regions & P & Align & Room & Ext & Sized & Index & (_ & Nonce & _) & G).
assert(P':Yo u next)by(change(Yo(Yl u)next);rewrite Fr;exact P).
unfold Yo in Ptr,P';rewrite Ptr in P';injection P' as <-.
destruct(Yc5W fin regions ad 24 16 l h frame Nonce Slot)as(data & n & cap & Before & Layout).
- intros x X;specialize(Bound x X);lia.
- intros x X b len R;destruct G as[->|(stop & Size & ->)];[exact(Away x X b len R)|].
destruct R as[R|(-> & ->)];[exact(Away x X b len R)|left;exact(Bound x X)].
- exists data,n,cap;change(YAE(Yl u)l data h n cap 16 frame);rewrite Fr;exact Layout.
Qed.
End Qdoz.

Module QdoA.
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
Import QN QT QU Qc2 QfZ QZ QaJ QaX QaB Qav QaF Qpi Qbc QbN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q5e QcE Qf2 QaY.
Import Q3T QaP Qac QmM Qd3.
Import QrJ Q94 Qak QY Qkr Qqq QaL QfB QQ Qae Qbs Qaa Qad QaF Qat.
Import Qbd Q23 Qe4 Qam QJ Qaf.
Import QaiQ QaNi QaOA.
Import Qb9i QbF9 QcN.
Import Qao QagK Qdy QaU Qax Qch QbJ QcG.
Import QbJq QaiP Qbwh.
Definition storage_upsert(p:prog 64):=match p with
|DecCall _ _ f[Var Local _;_;_]_=>bool_decide(f=strlit "lst_upsert_idx")|_=>false end.
Example storage_upsert_closed:forallb(YaE storage_upsert YaSy)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YlIx root:List.In root YYT ->
excludes_site(YhI YddW(fun _=>false))(fun _=>true)root=true /\YddW root=false /\
excludes_site storage_upsert YaSy root=true /\
List.Forall(fun p=>exists kind,p=Y17 kind)(collect_sites(Qdy.invokes_name(strlit "lst_upsert_idx"))root).
Proof.
intros[<-|[<-|[<-|[<-|[]]]]];repeat split;try reflexivity;
repeat constructor;first[exists BalanceRow;reflexivity|exists CodeRow;reflexivity].
Qed.
Theorem YlIw {F} root(before en:state 64 F)l:
List.In root YYT ->code before=Yi ->reached root before(Yh guestFn_lst_upsert_idx)en ->Ya en(strlit "l")l ->
exists kind caller,reached root before(Y17 kind)caller /\eval caller(Yala kind)=Some(ValWord l) /\
Ya en(strlit "esz")(n2w(Yatv kind)) /\Yl en=Yl caller /\kind<>StorageRow.
Proof.
intros Root C At L;pose proof(YlIx _ Root)as(Safe & Off & NoStorage & Sites);destruct upsert_entry_checked as(D & Parents).
destruct(Ygb YddW(fun _=>false)Yhmi D Parents root before en _ C Safe Off At eq_refl)
as(site & caller & Visit & _ & [Bad|(fn & args & ls & rt & Name & Here & (vals & A & Look & Tick) & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
assert(Mark:Qdy.invokes_name(strlit "lst_upsert_idx")site=true).
{ destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];reflexivity. }
pose proof(Yc9 _ _ _ _ _ C Visit Mark)as Member.
assert(Kind:exists kind,site=Y17 kind).
{ apply in_app_or in Member;destruct Member as[Own|Global].
- rewrite List.Forall_forall in Sites;exact(Sites site Own).
- assert(All:List.In site(YeS(Qdy.invokes_name(strlit "lst_upsert_idx"))Ybk))by(apply in_or_app;right;exact Global).
pose proof upsert_calls_checked as AllKinds;rewrite List.Forall_forall in AllKinds;exact(AllKinds site All). }
destruct Kind as(kind & ->).
assert(K:kind<>StorageRow)by(intro E;subst kind;pose proof(YaT storage_upsert YaSy storage_upsert_closed root before _ caller C NoStorage Visit)as Abs;discriminate Abs).
change(strlit "lst_upsert_idx"=strlit "lst_upsert_idx" /\[Yala kind;Const(n2w(Yatv kind));loc "idx"]=args)in Here;destruct Here as[_ <-].
cbn[extra.OPT_MMAP]in A;destruct(eval caller(Yala kind))as[v|]eqn:Arg in A;[|discriminate A];destruct(eval caller(loc "idx"))as[idx|]in A;[injection A as <-|discriminate A].
assert(Decl:FLOOKUP Yi(strlit "lst_upsert_idx")=Some([(strlit "l",One);(strlit "esz",One);(strlit "idx",One)],(Yh guestFn_lst_upsert_idx,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YN _ _ C _ _ Visit),Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- _|discriminate Look].
change(Some v=Some(ValWord l))in L;injection L as ->.
exists kind,caller;repeat split;try assumption;reflexivity.
Qed.
End QdoA.

Module QdoB.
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
Import QN QT QU Qc2 QfZ QZ QaJ QaX QaB Qav QaF Qpi Qbc QbN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q5e QcE Qf2 QaY.
Import Q3T QaP Qac QmM Qd3.
Import QrJ Q94 Qak QY Qkr Qqq QaL QfB QQ Qae Qbs Qaa Qad QaF Qat.
Import Qbd Q23 Qe4 Qam QJ Qaf.
Import QaiQ QaNi QaOA.
Import Qb9i QbF9 QcN.
Import Qao QagK Qdy QaU Qax Qch QbJ QcG.
Import QbJq QaiP Qbwh.
Import QdoA QatW QbSo QG Qab.
Theorem YkK0 {F} root(start before:state 64 F)frame:
List.In root YYT ->mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start root before ->
(forall en,reached root before(Yh guestFn_bal_ensure_account)en ->YaDI en frame) ->
forall width,width=24 \/width=40 ->forall u l,reached root before(Yh guestFn_lst_upsert_idx)u ->
Ya u(strlit "l")l ->Ya u(strlit "esz")(n2w width) ->forall hp,Yo u hp ->
exists data count cap,YAE u l data hp count cap width frame.
Proof.
intros Root M B Enter Directory width Width u l Here L W hp Ptr.
destruct(YlIw root before u l Root(proj1(path_mapped _ _ _ _ M Enter))Here L)
as(kind & caller & At & Arg & Size & Fr & Kind).
assert(Eq:width=Yatv kind).
{ unfold Ya in W,Size;rewrite W in Size;injection Size as E;destruct Width as[->| ->];destruct kind;try reflexivity;discriminate E. }
subst width;assert(Safe:excludes_site(YhI Ya1J YbTe)(fun _=>true)root=true /\Ya1J root=false)
by(destruct Root as[<-|[<-|[<-|[<-|[]]]]];split;reflexivity).
pose proof(YkV1 kind caller l Arg)as Src.
destruct kind;[| |contradiction];destruct Src as(ad & Ad & Slot).
- destruct(YgTV root start before caller(Y17 BalanceRow)frame ad 16 40 l M B Enter(proj1 Safe)(proj2 Safe)Directory At eq_refl Ad(or_introl(conj eq_refl eq_refl))Slot)as(h & data & n & cap & P & Order & Layout).
assert(P':Yo u h)by(change(Yo(Yl u)h);rewrite Fr;exact P);unfold Yo in Ptr,P';rewrite Ptr in P';injection P' as <-;exists data,n,cap;change(YAE(Yl u)l data hp n cap 40 frame);rewrite Fr;exact Layout.
- destruct(YgTV root start before caller(Y17 CodeRow)frame ad 32 24 l M B Enter(proj1 Safe)(proj2 Safe)Directory At eq_refl Ad(or_intror(conj eq_refl eq_refl))Slot)as(h & data & n & cap & P & Order & Layout).
all:assert(P':Yo u h)by(change(Yo(Yl u)h);rewrite Fr;exact P);
unfold Yo in Ptr,P';rewrite Ptr in P';injection P' as <-;
exists data,n,cap;change(YAE(Yl u)l data hp n cap 24 frame);rewrite Fr;exact Layout.
Qed.
End QdoB.

Module QahT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaiP Qa5m Qb9h QLU QarJ QrJ Q23 Q9d Q2m QDI QcG Qd8 QU QQ Qab QN QT QJ Qaf Qaa QaL Qae Qad.
Open Scope N_scope.
Local Abbreviation setter := (Yh guestFn_htab_set).
Import QwO QaG Qar.
Import Parameters.
Import Qcg Qaum QatW Qdoz QdoB QG QcG QfC Qaq9 Qa8c Qa8d Qa9r QaNi QaOA QdF QC4.
Theorem Ybqy {F}(start b u z:state 64 F)frame f(vs:list(panSem.v 64))cmd ls rt rv hp:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YbG b ->
List.In f Yfhm ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->reached YbG b cmd u ->
Yo u hp ->w2n hp<=w2n Yy ->
(forall en,reached cmd u(Yh guestFn_bal_ensure_account)en ->Yaan en frame) ->
(forall en,reached cmd u(Yh guestFn_bal_list_remove_idx)en ->YdRt en frame) ->
evaluate(cmd,u)=(Some(panSem.Return rv),z) ->forall a,cells frame a ->memory z a=memory u a.
Proof.
intros M B Enter Names Look At H Hi Directory Remove Run.
pose proof(path_mapped _ _ _ _ M Enter)as Mb;pose proof(path_mapped _ _ _ _ Mb At)as Mu.
pose proof(Yn _ _ _ _ _ _ Enter At)as Root.
assert(V:List.In cmd YYT).
{ destruct Names as[<-|[<-|[<-|[<-|[]]]]];first[lookup_merge_table_body Look(Yh guestFn_add_balance_change)|lookup_merge_table_body Look(Yh guestFn_add_nonce_change)|lookup_merge_table_body Look(Yh guestFn_add_code_change)|lookup_merge_table_body Look(Yh guestFn_bal_remove_change)];cbn[YYT map List.In];tauto. }
assert(Read:forall en,reached cmd u(Yh guestFn_bal_ensure_account)en ->YaDI en frame)
by(intros en Here;apply Ybe3;apply Directory;assumption).
assert(Ensure:forall en fin ret,reached cmd u(Yh guestFn_bal_ensure_account)en ->evaluate(Yh guestFn_bal_ensure_account,en)=(Some(panSem.Return ret),fin) ->forall a,cells frame a ->memory fin a=memory en a).
{ intros en fin ret Here;exact(Yhvu start en fin frame ret M B(Yn _ _ _ _ _ _ Root Here)(Directory en Here)). }
destruct(YhmP cmd V)as(_ & _ & _ & Safe & _).
assert(Floor:forall q en,reached cmd u q en ->YeeQ q=true ->exists h,Yo en h /\w2n hp<=w2n h<=w2n Yy).
{ intros q en Here Obs;exact(Yo8 YeeQ cmd u en q(w2n hp)builder_list_observed(proj1 Mu)Safe(ex_intro _ hp(conj H(conj(N.le_refl _)Hi)))Here Obs). }
assert(Push:forall width,width=24 \/width=40 ->forall en fin ret l idx,reached cmd u(Yh guestFn_lst_upsert_idx)en ->
Ya en(strlit "l")l ->Ya en(strlit "idx")idx ->Ya en(strlit "esz")(n2w width) ->evaluate(Yh guestFn_lst_upsert_idx,en)=(Some(panSem.Return ret),fin) ->YcEQ en fin width frame ret).
{ intros width W en fin ret l idx Here L I Size Eval;destruct(Floor _ en Here eq_refl)as(h & Ptr & Grow & Top).
destruct(YkK0 cmd start u frame V M B Root Read width W en l Here L Size h Ptr)as(d & n & cap & Layout).
exact(YcJ3 en fin l d h n cap width frame idx ret(path_mapped _ _ _ _ Mu Here)Ptr Top L Size I Layout Eval). }
assert(Nonce:forall en l,reached cmd u YawW en ->Ya en(strlit "l")l ->exists h,Yo en h /\w2n h<=w2n Yy /\YeLG en l h frame).
{ intros en l Here L;destruct(Floor _ en Here eq_refl)as(h & Ptr & Grow & Top);exists h;exact(conj Ptr(conj Top(YkKZ cmd start u frame V M B Root Read en l Here L h Ptr))). }
pose proof(reached_root cmd u)as Self;destruct Names as[<-|[<-|[<-|[<-|[]]]]].
- lookup_merge_table_body Look(Yh guestFn_add_balance_change).
destruct(YkrP b u(proj1 Mb)At)as(payload & Value & Shape).
exact(YhQJ _ u u z frame payload rv(proj1 Mu)Self Value Shape Ensure(Push 40(or_intror eq_refl))Run).
- lookup_merge_table_body Look(Yh guestFn_add_nonce_change).
destruct(Yks6 b u(proj1 Mb)At)as(idx & val & Id & N).
exact(YhQM _ u u z frame idx val rv Mu Self Id N Ensure Nonce Run).
- lookup_merge_table_body Look(Yh guestFn_add_code_change).
destruct(Ykr4 b u(proj1 Mb)At)as(c & n & C & Nn).
exact(YhQK _ u u z frame c n rv(proj1 Mu)Self C Nn Ensure(Push 24(or_introl eq_refl))Run).
- lookup_merge_table_body Look(Yh guestFn_bal_remove_change).
refine(YhRn _ u z frame rv(or_introl eq_refl) (proj1 Mu)Remove _ Run).
intros en fin Here;exact(False_rect _(YlIo _ u en V(proj1 Mu)Here)).
Qed.
End QahT.

Module QcW9.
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
Import QaZX Qc2 Qag8 QaZ QUh QFe QG QbJ QJ Qaf QN QT QU Qs5 Qac.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QYj Qbz.
Lemma YgSn {F} p q(s t:state 64 F):q<>p ->child_run(Seq p q)s p t ->s=t.
Proof. intros Other E;inversion E;subst;congruence. Qed.
Lemma YgSo {F} p q(s t:state 64 F):p<>q ->child_run(Seq p q)s q t ->evaluate(p,s)=(None,t).
Proof. intros Other E;inversion E;subst;congruence. Qed.
Theorem Yk3q {F} root storage(start before caller:state 64 F)ptr:
scope_route Yc5n(Yb8Q storage)root ->code start=Yi ->reached QG.entry_call start root before ->
reached root before(Yahp storage)caller ->eval caller(RField 1(Var Local(YaDC storage)))=Some(ValWord ptr) ->
exists x en ret tab key,reached root before(Yahq storage)x /\
eval x(Yc5o storage)=Some(ValWord tab) /\eval x(Yc5m storage)=Some(ValWord key) /\
reached root before(Yh guestFn_htab_get)en /\
Ya en(strlit "t")tab /\Ya en(strlit "key")key /\Yl en=Yl x /\
evaluate(Yh guestFn_htab_get,en)=(Some(panSem.Return(panSem.RStruct[ValWord(n2w 1);ValWord ptr])),ret) /\Yl caller=Yl x.
Proof.
intros Scope C Enter Here Read.
destruct(Ybxg _ _ _ _ _ _ _ _(proj1(removal_route_checked storage))Scope C Enter Here)
as(x & X & p & a & D & Bind & q & b & E & SeqStep & j & c & J & LeftStep & Id & End).
change(Some(Yb8P storage)=Some p)in D;injection D as <-.
change(Some(YaQ5 storage)=Some q)in E;injection E as <-.
change(Some(Yahp storage)=Some j)in J;injection J as <-;subst c.
pose proof(YgSn(Yahp storage)(YeZL storage)_ _ ltac:(intro Eq;destruct storage;discriminate Eq)LeftStep)as Same;subst b.
pose proof(YgSo(YaQ4 storage)(YaQ5 storage)_ _ ltac:(discriminate)SeqStep)as GuardRun.
pose proof(YN _ _(YN _ _ C _ _ Enter)_ _ X)as Cx.
destruct(YoS _ _ _ _ _ _ _ _ x a(proj1(removal_route_checked storage))Cx Bind)
as(body & ls & rt & val & u & Ent & Get & ->).
pose proof Ent as(vs & Args & Look & Tick);unfold lookup_code in Look;rewrite Cx,get_decl in Look.
cbn[extra.OPT_MMAP]in Args;destruct(eval x(Yc5o storage))as[tv|]eqn:T in Args;[|discriminate Args];destruct(eval x(Yc5m storage))as[kv|]eqn:K in Args;[injection Args as <-|discriminate Args].
destruct(_ && _)%bool eqn:B in Look;[injection Look as <- <- <-|discriminate Look].
apply Bool.andb_true_iff in B as(_ & S);apply bool_decide_spec in S;inversion S as[|? ? ? ? Ty Rest];subst;inversion Rest as[|? ? ? ? Ky _];subst.
destruct tv as[[tab]| |];try discriminate Ty;destruct kv as[[key]| |];try discriminate Ky.
lazymatch type of Get with evaluate(_,?en)=_=>set(get:=en)in * end.
lazymatch type of GuardRun with evaluate(_,?choice)=_=>set(bound:=choice)in * end.
assert(Row:FLOOKUP(locals bound)(YaDC storage)=Some val)by(unfold bound;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence);
destruct(YOj get u val Get)as[Missing|(st & v & Site & Value & Hit)];
rewrite evaluate_eqn in GuardRun;cbn[YaQ4 evaluate_body eval]in GuardRun;rewrite Row in GuardRun.
+ rewrite Missing in GuardRun;change(evaluate(Ybxw,bound)=(None,caller))in GuardRun.
unfold Ybxw in GuardRun;rewrite(evaluate_eqn(panLang.Return _))in GuardRun;discriminate GuardRun.
+ rewrite Hit in GuardRun;change(evaluate(Skip,bound)=(None,caller))in GuardRun;rewrite evaluate_eqn in GuardRun;injection GuardRun as <-.
rewrite Hit in Row.
cbn[eval]in Read;rewrite Row in Read;change(Some v=Some(ValWord ptr))in Read;injection Read as ->.
rewrite Hit in *;exists x,get,u,tab,key;split;[exact X|split;[exact T|split;[exact K|split;[eapply reached_child;[exact X|unfold Yahq;eapply bound_run;exact Ent]|]]]].
split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[eassumption|]]]].
exact(YAJ get u _(YN _ _(YN _ _ C _ _ Enter)_ _ X)ltac:(eassumption)).
Qed.
End QcW9.

Module QbaO.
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
Import Qc2 QN QT QJ Qaf QU Qdy QaU Qch Qax Qao QbJ.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition account_change_args off width:list(exp 64):=[loc "addr";Const(n2w off);Const(n2w width);loc "idx"].
Definition account_change_call off width:=Call(Some(None,None))(strlit "bal_remove_change")(account_change_args off width).
Definition Ydgb(p:prog 64):=match p with
|DecCall _ _ f _(Seq(If _ _ _) (Seq(Call _ g _) (panLang.Return _)))=>bool_decide(f=strlit "htab_get" /\g=strlit "bal_list_remove_idx")
|_=>false end.
Definition YfBs(f:funname):=bool_decide(f=strlit "bal_remove_change").
Definition Ydmq off width:=(off=16 /\width=40) \/(off=24 /\width=16) \/(off=32 /\width=24).
Example change_origins:forallb(YqF Ydgb YfBs)(functions guestAst)=true /\
forallb(YaE(YhI Ydgb(fun _=>false))(fun _=>true))(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Example change_calls:YeS(Qdy.invokes_name(strlit "bal_remove_change"))Ybk=
[account_change_call 16 40;account_change_call 24 16;account_change_call 32 24].
Proof. vm_compute;reflexivity. Qed.
Theorem Ydga {F}(before en:state 64 F):
code before=Yi ->reached Ybk before(Yh guestFn_bal_remove_change)en ->
exists off width,Ydmq off width /\Ya en(strlit "which")(n2w off) /\Ya en(strlit "esz")(n2w width).
Proof.
intros C At;destruct change_origins as(D & Parents).
destruct(Ygb Ydgb(fun _=>false)YfBs D Parents Ybk before en _ C eq_refl eq_refl At eq_refl)
as(site & caller & Visit & _ & [Bad|(fn & args & ls & rt & Name & Here & (vals & A & Look & Tick) & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
assert(Mark:Qdy.invokes_name(strlit "bal_remove_change")site=true).
{ destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];reflexivity. }
pose proof(Yc9 _ _ _ _ _ C Visit Mark)as Member;rewrite change_calls in Member.
assert(Caller:exists off width,Ydmq off width /\site=account_change_call off width).
{ destruct Member as[<-|[<-|[<-|[]]]];[exists 16,40|exists 24,16|exists 32,24];unfold Ydmq;intuition. }
destruct Caller as(off & width & Shape & ->);change(strlit "bal_remove_change"=strlit "bal_remove_change" /\account_change_args off width=args)in Here;destruct Here as[_ <-].
assert(Decl:FLOOKUP Yi(strlit "bal_remove_change")=Some([(strlit "addr",One);(strlit "which",One);(strlit "esz",One);(strlit "idx",One)],(Yh guestFn_bal_remove_change,One)))by(vm_compute;reflexivity).
cbn[account_change_args extra.OPT_MMAP loc eval]in A;destruct(FLOOKUP(locals caller)(strlit "addr"))in A;[|discriminate A];destruct(FLOOKUP(locals caller)(strlit "idx"))in A;[injection A as <-|discriminate A].
unfold lookup_code in Look;rewrite(YN _ _ C _ _ Visit),Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- _|discriminate Look].
exists off,width;split;[exact Shape|split;reflexivity].
Qed.
End QbaO.

Module QdoC.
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
Import QaZX Qc2 Qag8 QaZ QUh QFe QG QbJ QJ Qaf QN QT QU Qs5 Qac.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaP QcW9 QY QYj QbaO Qbz Qfb Qou QdB Qak.
Lemma YgSk {F}storage(x caller:state 64 F)k:
k<>YaDC storage ->code x=Yi ->
follows_route Yc5n(Yahq storage)x(Yahp storage)caller ->
FLOOKUP(locals caller)k=FLOOKUP(locals x)k.
Proof.
intros Different C(p & a & D & Bind & q & b & E & Step & j & c & J & LeftStep & Id & End).
change(Some(Yb8P storage)=Some p)in D;injection D as <-.
change(Some(YaQ5 storage)=Some q)in E;injection E as <-.
change(Some(Yahp storage)=Some j)in J;injection J as <-;subst c.
pose proof(YgSn(Yahp storage)(YeZL storage)_ _ ltac:(intro Eq;destruct storage;discriminate Eq)LeftStep)as Same;subst b.
pose proof(YgSo(YaQ4 storage)(YaQ5 storage)_ _ ltac:(discriminate)Step)as Run.
rewrite(Ybl k(YaQ4 storage)eq_refl _ _ _ Run Logic.I).
destruct(YoS _ _ _ _ _ _ _ _ x a(proj1(removal_route_checked storage))C Bind)
as(body & ls & rt & val & u & Ent & Get & ->).
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Theorem YkGH {F}(start before caller:state 64 F)l w idx:
code start=Yi ->reached QG.entry_call start Ybk before ->
reached Ybk before(Yahp false)caller ->
extra.OPT_MMAP(eval caller)(YcyI false)=Some[ValWord l;ValWord w;ValWord idx] ->
exists ad off width,Ydmq off width /\w=n2w width /\eval caller(RField 1(loc "m"))=Some(ValWord ad) /\Yj caller ad off=Word l.
Proof.
intros C Enter Here Args.
destruct(Ybxg _ _ _ _ _ _ _ _(proj1(removal_route_checked false))(proj2(removal_route_checked false))C Enter Here)as(x & X & Path).
destruct(Ydga before x(YN _ _ C _ _ Enter)X)as(off & width & Shape & O & W).
pose proof(YN _ _(YN _ _ C _ _ Enter)_ _ X)as Cx.
assert(Off:Ya caller(strlit "which")(n2w off)).
{ unfold Ya;rewrite(YgSk false x caller(strlit "which")ltac:(discriminate)Cx Path);exact O. }
assert(Width:Ya caller(strlit "esz")(n2w width)).
{ unfold Ya;rewrite(YgSk false x caller(strlit "esz")ltac:(discriminate)Cx Path);exact W. }
change(extra.OPT_MMAP(eval caller)[panLang.Load One(Op Add[RField 1(loc "m");loc "which"]);loc "esz";loc "idx"]=Some[ValWord l;ValWord w;ValWord idx])in Args.
cbn[extra.OPT_MMAP]in Args;change(eval caller(loc "esz")=Some(ValWord(n2w width)))in Width;rewrite Width in Args.
destruct(eval caller(panLang.Load One _))as[v|]eqn:Read in Args;[|discriminate Args];destruct(eval caller(loc "idx"))in Args;[injection Args as -> <- _|discriminate Args].
destruct(YarT caller _ l Read)as(a & Addr & _ & Cell).
destruct(YDM caller _ _ _ Addr)as(ad & delta & A & D & Eq).
change(eval caller(loc "which")=Some(ValWord(n2w off)))in Off;rewrite Off in D;injection D as <-;injection Eq as ->.
exists ad,off,width;auto 8.
Qed.
End QdoC.

Module QdoD.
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
Import QN QT QU Qak QY QaX QaF QaJ Qkr Qa7 QiG.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qqq QIJ Qat QQ Qad Qae QfZ Qbc QnG QZ Qav QaC.
Import QNn QaB.
Import QSp.
Import QSB QaL QfB.
Import QrJ QwR.
Import QQq QrA Qg0.
Import QDS QaF Qak QY.
Import Qti QO7 QJ Qbs Qac.
Import alignment.
Import Parameters.
Import Qg7 QaO QbI QaI QfZ QZ.
Import QRU Qde.
Import QRf.

Import Qdk Qco QfL QkA Qh6 Qaq QfJ QQ.
Import Qab Qaa Qaf QUT QPj Qr1 QXW QS5 Qew Qah.
Import list.
Import QxM Qbd.
Local Opaque guestAst.
Import QWF QcD QdF Qjb.
Import Qs5 QFe.
Import QbSo QbJq Qch Qax Qao QagK QbJ QcG.
Import Qbwh.
Import Qc2 Qdy QaU Qo2.
Import QaZX QYj QaiP.
Example vector_storage_removal_closed:forallb(YaE(Yb8Q true)YaSy)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YlIr root:List.In root YYT ->
excludes_site(YhI Yc5l(fun _=>false))(fun _=>true)root=true /\Yc5l root=false /\
excludes_site(Yb8Q true)YaSy root=true /\
List.Forall(fun p=>p=Yahp false)(collect_sites(Qdy.invokes_name(strlit "bal_list_remove_idx"))root).
Proof. intros[<-|[<-|[<-|[<-|[]]]]];repeat split;try reflexivity;repeat constructor. Qed.
Theorem YlIs {F} root(before en:state 64 F):
List.In root YYT ->code before=Yi ->reached root before(Yh guestFn_bal_list_remove_idx)en ->
exists caller l width idx,reached root before(Yahp false)caller /\
extra.OPT_MMAP(eval caller)(YcyI false)=Some[ValWord l;ValWord width;ValWord idx] /\
Ya en(strlit "l")l /\Ya en(strlit "esz")width /\Yl en=Yl caller.
Proof.
intros V C At;pose proof(YlIr _ V)as(Safe & Off & NoStorage & Local);destruct removal_callers_checked as(D & Parents & Sites).
destruct(Ygb Yc5l(fun _=>false)YgSq D Parents root before en _ C Safe Off At eq_refl)
as(site & caller & Visit & _ & [Bad|(fn & args & ls & rt & Name & Here & (vals & A & Look & Tick) & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
assert(Mark:Qdy.invokes_name(strlit "bal_list_remove_idx")site=true).
{ destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];reflexivity. }
pose proof(Yc9 _ _ _ _ _ C Visit Mark)as Member.
assert(Caller:site=Yahp false).
{ apply in_app_or in Member;destruct Member as[Own|Global].
- rewrite List.Forall_forall in Local;exact(Local site Own).
- assert(All:List.In site(YeS(Qdy.invokes_name(strlit "bal_list_remove_idx"))Ybk))by(apply in_or_app;right;exact Global).
assert(K:site=Yahp true \/site=Yahp false)by(destruct Sites as[S|S];rewrite S in All;destruct All as[<-|[<-|[]]];auto).
destruct K as[->|E];[|exact E].
pose proof(YaT(Yb8Q true)YaSy vector_storage_removal_closed root before _ caller C NoStorage Visit)as Abs;discriminate Abs. }
subst site;change(strlit "bal_list_remove_idx"=strlit "bal_list_remove_idx" /\YcyI false=args)in Here;destruct Here as[_ <-].
assert(Decl:FLOOKUP Yi(strlit "bal_list_remove_idx")=Some([(strlit "l",One);(strlit "esz",One);(strlit "idx",One)],(Yh guestFn_bal_list_remove_idx,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YN _ _ C _ _ Visit),Decl in Look;destruct(_ && _)%bool eqn:B in Look;[injection Look as <- _|discriminate Look].
apply Bool.andb_true_iff in B as(_ & Sh);apply bool_decide_spec in Sh.
inversion Sh as[|? a ? ? Ta R];subst;inversion R as[|? b ? ? Tb R2];subst;inversion R2 as[|? c ? tail Tc R3];subst;inversion R3;subst.
destruct a as[[l]| |];try discriminate Ta;destruct b as[[w]| |];try discriminate Tb;destruct c as[[i]| |];try discriminate Tc.
exists caller,l,w,i;repeat split;try assumption;reflexivity.
Qed.
End QdoD.

Module QavL.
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
Import QaZX Qc2 Qag8 QaZ QUh QFe QG QbJ QJ Qaf QN QT QU Qs5 Qac.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaP QcW9 QY QYj QbaO Qbz Qfb Qou QdB Qak.
Import Qaa QdoC QdoD QaiP QatW QmA QajD Q2m QrJ QQ QaL Qae.
Theorem Ybqx {F} root(start merge before en:state 64 F)frame:
List.In root YYT ->code start=Yi ->
reached QG.entry_call start Ybk merge ->reached Ybk merge root before ->
(forall x,reached root before(Yahq false)x ->YaDI x frame) ->
reached root before(Yh guestFn_bal_list_remove_idx)en ->YdRt en frame.
Proof.
intros V C Start Enter Directory Here.
pose proof(YN _ _ C _ _ Start)as Cm;pose proof(YN _ _ Cm _ _ Enter)as Cb.
destruct(YlIs root before en V Cb Here)as(caller & l & w & idx & Visit & Args & L & W & Frame).
destruct(YkGH start merge caller l w idx C Start(Yn _ _ _ _ _ _ Enter Visit)Args)
as(ad & off & width & Shape & -> & Read & Cell).
assert(Scope:scope_route Yc5n(Yb8Q false)root)by(destruct V as[<-|[<-|[<-|[<-|[]]]]];vm_compute;repeat split;reflexivity).
destruct(Yk3q root false start before caller ad Scope C(Yn _ _ _ _ _ _ Start Enter)Visit Read)
as(x & get & ret & tab & addr & Site & T & K & At & Te & Ke & Pre & Run & Post).
destruct(Directory x Site)as(hp & accounts & key & segments & regions & H & A & Hi & Lo & Name & Key & I & Bounds & Query & Fit & Bound & Away).
change(FLOOKUP(globals x)(strlit "bal_accounts")=Some(ValWord tab))in T;rewrite Name in T;injection T as <-.
destruct(YbbZ x hp accounts 20 24 segments(fun u=>YEP u regions)I)as(Layout & Values).
assert(Rows:Ywi get accounts(YEP x regions))by(change(Ywi(Yl get)accounts(YEP x regions));rewrite Pre;exact Values).
destruct(YQM get ret accounts addr ad _(YN _ _ Cb _ _ At)Te Ke Rows Run)as(Bal & Nonce & Code).
assert(Field:YJv x regions ad off width)by(destruct Shape as[(-> & ->)|[(-> & ->)|(-> & ->)]];assumption).
change(Yj(Yl caller)ad off=Word l)in Cell;rewrite Post in Cell.
destruct(Yc5W x regions ad off width l hp frame Field Cell Bound Away)as(data & n & cap & Before & List).
assert(Same:Yl en=Yl x)by(congruence).
change(YAE(Yl x)l data hp n cap width frame)in List;rewrite <-Same in List.
destruct List as((Data & Count & Capacity) & Nn & Positive & Nonzero & Fits & Apart).
exists l,data,n,width;split;[exact L|split;[exact W|split;[exact Data|split;[exact Count|split;[exact Nonzero|split]]]]].
- destruct Shape as[(_ & ->)|[(_ & ->)|(_ & ->)]];vm_compute;reflexivity.
- split;[pose proof(w2n_lt Yy);nia|].
intros a Own;destruct(Apart a Own)as(_ & Sep & Different);split;[apply Different;cbn;auto|].
unfold QrJ.outside_bytes in Sep;destruct Sep;[left;assumption|right;nia].
Qed.
End QavL.

Module QavM.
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
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Import alignment.
Import QgJ QcV.
Import Parameters.
Import Qaym QLU QarJ QdF QaiP Qa5m QaL QbO QfC Qah Qdw QfE Qao QcA Qcm Qcu Qaw QG QaN Qan Qf1 Qcg Qrw Qth Qax Qba Qd8 Qaq9 Q7m Qag.
Import QbJ QC4 QF3 Qaqo Qcb Qjo QbM QUa Qas.
Definition YcT4 bs tx cell pins members r x:=
active_record_cells bs tx members x \/YD5 tx cell pins x \/YCM r x.


Import QatW Qaum QavK QahT QavL QYj.


Definition YlIm:=Eval vm_compute in call_closure 5000[] (map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]).
Definition Y9v f:=existsb(fun k=>bool_decide(k=f))YlIm.
Example vector_index_closed:forallb(Qah.entry_ok(Yae false)Y9v)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
End QavM.

Module QaxS.
Import Qas.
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
Import Qbn Qb5 QjX QdD Qa4 Qcq.
Import alignment.
Import QFq.
Import QI9 QbX.
Import Qeb QeB.
Import Qdc QhW Qcb QaLI QjS Qmu Qbg QbM.
Import QF3 Q1P QzI QmA Qx1 Qaum Qaq.
Import Q2K QIu QYi Qaqo QavM QbT QatW QaL.
Theorem Yclk {F}(en:state 64 F)hp tab key segments regions frame bs pl rows n bo arr tx log builder old fresh:
Ye0w en hp tab segments regions ->aligned 3 hp ->96<=w2n hp<=w2n Yy ->Ya en(strlit "addr")key ->
w2n key+20<=dimword 64 ->YvI en bs pl rows n bo arr tx log builder key 20 ->
List.Forall2(YaP en bs)(block_rows++[YaC])old ->List.Forall2(YaP en tx)tx_rows fresh ->
YdC en hp(Yda(Ybp bs pl rows n log bo arr builder tx)tx)(old++fresh) ->
(forall r b len,List.In r fresh ->YV r b len ->Ywc segments b len) ->
(forall x,cells frame x ->exists b len,segments b len /\YA b len x) ->
(forall x,cells frame x ->forall b len,regions b len ->QrJ.outside_bytes x b len) ->
Yaan en frame.
Proof.
intros(H & Name & Base & I & Bounds & Resident)Align(Low & High)Key Fit Words Bl Tx Gr Arrays Covered Away.
exists hp,tab,key,segments,regions;split;[exact H|split;[exact Align|split;[exact High|split;[exact Low|split;[exact Name|split;[exact Key|split;[exact I|split;[exact Bounds|split]]]]]]]].
- intros x Q;destruct(Words hp old fresh Bl Tx Gr x Q)as(r & b & len & R & Seg & Cell).
destruct(Arrays r b len R Seg)as(base & size & Known & Lower & Upper);exists base,size;split;[exact Known|unfold YA in *;lia].
- split;[exact Fit|split;[|exact(conj Away Covered)]].
intros x Own;destruct(Covered x Own)as(b & len & R & Cell);specialize(Bounds b len R);unfold YA in Cell;lia.
Qed.
End QaxS.

Module Qby8.
Import Qas.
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
Import Qjx QfE Qao Qcu QcA Qdw Qcm QfN QfW Qcs Qcp Qjk.
Import alignment.
Import QjW Qbc.
Import Qf8 QjO Qcb.
Import QeU QgC QmA.
Import Qpv QbT QIu Qc4 Qdk.
Import Qd2 QLU QUa QavM QaxS QatW Qaum Qaqo QaL Q7m.
Lemma Yj9D {F}(s:state 64 F)hp bs pl rows n bo arr tx log builder segments records zones cell pins a:
Yla s hp bs pl rows n bo arr tx log builder segments records zones ->
Ycr segments records zones tx 72 ->
Ycr segments records zones cell 8 ->
w2n tx+72<=w2n hp ->YZ2 pins ->YvD s tx pins ->
YD5 tx cell pins a ->
exists b len,Ycr segments records zones b len /\YA b len a.
Proof.
intros(os & fs & B & Y & Group & Sep)Tx Cell Fit Off Pins[->|[->|(offset & tab & In & [->| ->])]].
- exists cell,8;split;[exact Cell|unfold YA;lia].
- exists tx,72;split;[exact Tx|unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
- pose proof(Ydc3 offset(Off offset tab In))as Room.
exists tx,72;split;[exact Tx|unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
- pose proof(Off offset tab In)as Field.
apply in_map_iff in Field as(row & Offset & R).
destruct(Ybg s tx tx_rows fs row Y R)as(pre & item & post & Cut & Slot & _).
pose proof(proj2(proj1(Pins offset tab In)))as At.
rewrite <-Offset,(proj2 Slot)in At;injection At as <-.
assert(Member:List.In item(os++fs))by(apply in_or_app;right;rewrite Cut;apply in_or_app;right;left;reflexivity).
assert(Seg:YV item(Yv item)88)by(left;auto).
exists(Yv item),88;split;[exact(Sep item Member _ _ Seg)|].
pose proof(Yc1 s hp item _ _(proj1(proj1 Group item Member))Seg)as(_ & End).
unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.



Theorem YegK {F}(s:state 64 F)hp directory segments records zones bs pl rows n bo arr tx log builder cell pins old fresh r key:
YcF s hp directory segments records zones ->
Yla s hp bs pl rows n bo arr tx log builder segments records zones ->
Ycr segments records zones bs 80 ->
Ycr segments records zones tx 72 ->
Ycr segments records zones cell 8 ->
Ytz segments records zones r ->
aligned 3 hp ->96<=w2n hp<=w2n Yy ->w2n tx+72<=w2n hp ->YZ2 pins ->
YvD s tx pins ->Ya s(strlit "addr")key ->w2n key+20<=dimword 64 ->
YvI s bs pl rows n bo arr tx log builder key 20 ->
List.Forall2(YaP s bs)(block_rows++[YaC])old ->
List.Forall2(YaP s tx)tx_rows fresh ->
YdC s hp(Yda(Ybp bs pl rows n log bo arr builder tx)tx)(old++fresh) ->
Yaan s(Y4p(YcT4 bs tx cell pins(old++fresh)r)(memory s)).
Proof.
intros Dir Snapshot Block Tx Cell Index Align Bound Fit Off Pins Addr AddrFit Key B Y Group.
pose proof Snapshot as(os & fs & O & Fs & Both & Sep).
destruct(Ypk s hp hp bs tx _ _ os fs old fresh _ _ O Fs Both B Y Group)as(<- & <-).
set(frame:=Y4p(YcT4 bs tx cell pins(os++fs)r)(memory s)).
assert(Geometry:forall a,cells frame a ->exists b len,Ycr segments records zones b len /\YA b len a).
{ intros a[[Bcell|[Tcell|(q & b & len & R & Seg & C)]]|[Pin|(b & len & Seg & C)]].
- exists bs,80;auto.
- exists tx,72;auto.
- exists b,len;exact(conj(Sep q R b len Seg)C).
- exact(Yj9D s hp bs pl rows n bo arr tx log builder segments records zones cell pins a Snapshot Tx Cell Fit Off Pins Pin).
- exists b,len;exact(conj(Index b len Seg)C). }
refine(Yclk s hp directory key segments(YJH records zones)frame bs pl rows n bo arr tx log builder os fs
(YbVA s hp directory segments records zones Dir)Align Bound Addr AddrFit Key O Fs Both _ _ _).
- intros peer b len In S;assert(R:List.In peer(os++fs))by(apply in_or_app;right;exact In);exact(proj1(Sep peer R b len S)).
- intros a A;destruct(Geometry a A)as(b & len & P & C);exact(proj1(YaMP segments records zones b len a P C)).
- intros a A;destruct(Geometry a A)as(b & len & P & C);exact(proj2(YaMP segments records zones b len a P C)).
Qed.
End Qby8.

Module QaD8.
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
Import QN QT QU Qak QY QaX QaF QaJ Qkr Qa7 QiG.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qqq QIJ Qat QQ Qad Qae QfZ Qbc QnG QZ Qav QaC.
Import QNn QaB.
Import QSp.
Import QSB QaL QfB.
Import QrJ QwR.
Import QQq QrA Qg0.
Import QDS QaF Qak QY.
Import Qti QO7 QJ Qbs Qac.
Import alignment.
Import Parameters.
Import Qg7 QaO QbI Qco QaI QfZ QZ.
Import QRU Qde.
Import QRf QPj QS5.

Import QacZ Qs5.
Import QkA QxM QUT Qaa Qr1 Qew Qah.
Local Opaque guestAst.
Import QzI QaWJ Qx1 QaVZ QG QbT Qaq.
Import Qab QaZU QaZV.
Import Qak7 Qa39 QmA QaZW QajD Qiz.
Import Qc4 Qa4a Qagt Qa8e.
Import QbaN.
Import QgC.
Theorem YhWf {F}(start s t:state 64 F)hp tab segments records zones key ptr:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_bal_ensure_account)s ->
YcF s hp tab segments records zones ->aligned 3 hp ->w2n hp<=w2n Yy ->Ya s(strlit "addr")key ->
(forall a,Yct key 20 a ->exists b len,segments b len /\YA b len a) ->w2n key+20<=dimword 64 ->
evaluate(Yh guestFn_bal_ensure_account,s)=(Some(panSem.Return(ValWord ptr)),t) ->
exists stop more rs zs,aligned 3 stop /\w2n hp<=w2n stop<=w2n Yy /\rs ptr /\
(forall b len,segments b len ->more b len) /\Y43 s t segments /\YoA hp segments records zones more rs zs /\YcF t stop tab more rs zs.
Proof.
intros M Base Enter(H & Name & Floor & Bounds & Index & Lists)Al High Key Query Fit Run.
pose proof(path_mapped _ _ _ _ M Enter)as Ms.
destruct(YbbZ s hp tab 20 24 segments(fun _ p=>records p)Index)as(Layout & _).
pose proof(YbU9 s tab hp Ms Layout)as Low.
destruct(YiBF start s t hp tab key ptr segments records zones M Base Enter H Al High ltac:(unfold sourceBase in Low;lia)Name Key Index Lists Bounds Query Fit Run)
as(stop & more & rs & zs & Ptr & Align & Grow & Ext & Sized & Next & Post & Member & Progress & Kept).
exists stop,more,rs,zs;split;[exact Align|split;[exact Grow|split;[exact Member|split;[exact Ext|split;[exact Kept|split;[exact Progress|]]]]]].
split;[exact Ptr|split;[|exact(conj Floor(conj Sized(conj Next Post)))]].
rewrite(Yao _ _(proj1 accounts_key_preserved)(Yh guestFn_bal_ensure_account,s)(proj1 Ms)eq_refl _ _ Run);exact Name.
Qed.
End QaD8.

Module QaZY.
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
Import QN QT QU Qak QY QaX QaF QaJ Qkr Qa7 QiG.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qqq QIJ Qat QQ Qad Qae QfZ Qbc QnG QZ Qav QaC.
Import QNn QaB.
Import QSp.
Import QSB QaL QfB.
Import QrJ QwR.
Import QQq QrA Qg0.
Import QDS QaF Qak QY.
Import Qti QO7 QJ Qbs Qac.
Import alignment.
Import Parameters.
Import Qg7 QaO QbI Qco QaI QfZ QZ.
Import QRU Qde.
Import QRf QPj QS5.

Import QacZ Qs5.
Import QkA QxM QUT Qaa Qr1 Qew Qah.
Local Opaque guestAst.
Import QzI QaWJ Qx1 QaVZ QG QbT Qaq.
Import Qab QaZU QaZV.
Import Qak7 Qa39 QmA QaZW QajD Qiz.
Import Qc4 Qa4a Qagt Qa8e.
Import QbaN.
Import QaD8 QjG Qe4 Qc2 Qbd.
Import QgC.
Lemma bound_account_scalar {F}(s t mid:state 64 F)q key vs b ls rt val rv:
extra.OPT_MMAP(eval s)[loc "addr"]=Some vs ->lookup_code(code s)(strlit "bal_ensure_account")vs=Some(b,(ls,rt)) ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),mid) ->
evaluate(DecCall key One(strlit "bal_ensure_account")[loc "addr"]q,s)=(Some(panSem.Return rv),t) ->
exists ptr,val=ValWord ptr.
Proof.
intros Args Look Call;rewrite evaluate_eqn;cbn[evaluate_body];rewrite Args,Look;destruct(clock s=?0);[discriminate|];rewrite fix_clock_evaluate,Call.
destruct(_ && _)%bool eqn:Ok;[|discriminate]. apply Bool.andb_true_iff in Ok as[X Y];apply bool_decide_spec in X,Y;destruct val as[[ptr]| |];[intros;exists ptr;reflexivity| |];discriminate.
Qed.
Theorem YfAm {F}(start s t:state 64 F)q hp tab segments records zones key rv:
let root:=DecCall(strlit "ad")One(strlit "bal_ensure_account")[loc "addr"]q in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start root s ->
YcF s hp tab segments records zones ->aligned 3 hp ->w2n hp<=w2n Yy ->Ya s(strlit "addr")key ->
(forall a,Yct key 20 a ->exists b len,segments b len /\YA b len a) ->w2n key+20<=dimword 64 ->
evaluate(root,s)=(Some(panSem.Return rv),t) ->
exists caller last ptr stop more rs zs,
reached QG.entry_call start q caller /\evaluate(q,caller)=(Some(panSem.Return rv),last) /\Yl t=Yl last /\
Ya caller(strlit "ad")ptr /\(forall x,x<>strlit "ad" ->FLOOKUP(locals caller)x=FLOOKUP(locals s)x) /\
aligned 3 stop /\w2n hp<=w2n stop<=w2n Yy /\rs ptr /\YoA hp segments records zones more rs zs /\YcF caller stop tab more rs zs.
Proof.
intros root M Base Enter Dir Al Hi Key Query Fit Run.
pose proof(path_mapped _ _ _ _ M Enter)as Ms.
destruct(YeE _ _ _ _ _ _ _ _ _ _ Enter Run)as(vs & b & ls & rt & val & mid & last & Args & Look & At & Call & Post & Tail & Exit & Tick).
destruct(bound_account_scalar s t mid q(strlit "ad")vs b ls rt val rv Args Look Call Run)as(ptr & ->).
cbn[extra.OPT_MMAP loc eval]in Args;rewrite Key in Args;injection Args as <-.
assert(Decl:FLOOKUP Yi(strlit "bal_ensure_account")=Some([(strlit "addr",One)],(Yh guestFn_bal_ensure_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(D:YcF entry hp tab segments records zones)by(exact(Yty s entry hp tab segments records zones eq_refl Dir)).
destruct(YhWf start entry mid hp tab segments records zones key ptr M Base At D Al Hi eq_refl Query Fit Call)
as(stop & more & rs & zs & Align & Grow & Member & Ext & Kept & Progress & After).
lazymatch type of Tail with evaluate(_,?st)=_=>set(caller:=st)in * end.
exists caller,last,ptr,stop,more,rs,zs;split;[exact Post|split;[exact Tail|split;[exact Exit|split;[apply YaS|split]]]].
- intros x N;unfold caller;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- exact(conj Align(conj Grow(conj Member(conj Progress(Yty mid caller stop tab more rs zs eq_refl After))))).
Qed.
End QaZY.

Module QbaP.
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
Import QN QT QU Qak QY QaX QaF QaJ Qkr Qa7 QiG.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qqq QIJ Qat QQ Qad Qae QfZ Qbc QnG QZ Qav QaC.
Import QNn QaB.
Import QSp.
Import QSB QaL QfB.
Import QrJ QwR.
Import QQq QrA Qg0.
Import QDS QaF Qak QY.
Import Qti QO7 QJ Qbs Qac.
Import alignment.
Import Parameters.
Import Qg7 QaO QbI Qco QaI QfZ QZ.
Import QRU Qde.
Import QRf QPj QS5.

Import QacZ Qs5.
Import QkA QxM QUT Qaa Qr1 Qew Qah.
Local Opaque guestAst.
Import Qx1 QPj QO7 Qaq.
Import QzI QXW.
Import Qnd Q2m Q9d.
Import QmA Qxe.
Import QaiO Q2K.
Import Qc4.
Import Qagt Q7m.
Import Qak8 QagK Qak9.
Import Qane QamI Qal8 Qanf.
Import QanC QanU QanV QanW QxM Qew Qah.
Import Qang Qak7 QamV Qr1 QajD.
Import QaZY Qab QbT Qc2 QcJ Qe4.
Import QjG QYj QaZX Q7t Qap Qbs Qav Qaa Qou Qfb QdB.
Lemma YhWU {F}(s t:state 64 F)hp tab segments records zones k ad idx rv:
mapped s ->YcF s hp tab segments records zones ->records ad ->
eval s(RField 1(loc "m"))=Some(ValWord ad) ->Ya s(strlit "which")(n2w(Yvm k)) ->
Ya s(strlit "esz")(n2w(Ywv k)) ->Ya s(strlit "idx")idx ->
evaluate(YaQ5 false,s)=(Some(panSem.Return rv),t) ->YcF t hp tab segments records zones.
Proof.
intros M Dir A Read Off Width Id Run.
destruct(Ydl _ _ _ _ _(YlT(Yahp false)eq_refl)Run)as(u & Step & End).
destruct(YcW s u None(strlit "bal_list_remove_idx")(YcyI false)Step)as(b & ls & sh & v & fin & (vs & Args & Look & Tick) & Call & Frame & Local).
change(extra.OPT_MMAP(eval s)[panLang.Load One(Op Add[RField 1(loc "m");loc "which"]);loc "esz";loc "idx"]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;change(eval s(loc "esz")=Some(ValWord(n2w(Ywv k))))in Width;change(eval s(loc "idx")=Some(ValWord idx))in Id;rewrite Width,Id in Args.
destruct(eval s(panLang.Load One _))as[out|]eqn:E in Args;[|discriminate];injection Args as <-.
destruct(Yhm _ _ _ E)as(l & ->).
destruct(YarT s _ l E)as(a & Addr & _ & Cell);destruct(YDM s _ _ _ Addr)as(p & delta & P & D & Eq).
rewrite Read in P;injection P as <-;change(eval s(loc "which")=Some(ValWord(n2w(Yvm k))))in Off;rewrite Off in D;injection D as <-;injection Eq as ->.
assert(Decl:FLOOKUP Yi(strlit "bal_list_remove_idx")=Some([(strlit "l",One);(strlit "esz",One);(strlit "idx",One)],(Yh guestFn_bal_list_remove_idx,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>set(entry:=en)in * end.
pose proof(YhWg entry fin hp tab segments records zones ad k l v
(Yty s entry hp tab segments records zones eq_refl Dir)A Cell M eq_refl eq_refl Call)as Final.
change(evaluate(panLang.Return(Const(n2w 0)),u)=(Some(panSem.Return rv),t))in End;rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _ <-.
exact(Yty fin(empty_locals u)hp tab segments records zones Frame Final).
Qed.
End QbaP.

Module QbaQ.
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
Import QN QT QU Qak QY QaX QaF QaJ Qkr Qa7 QiG.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qqq QIJ Qat QQ Qad Qae QfZ Qbc QnG QZ Qav QaC.
Import QNn QaB.
Import QSp.
Import QSB QaL QfB.
Import QrJ QwR.
Import QQq QrA Qg0.
Import QDS QaF Qak QY.
Import Qti QO7 QJ Qbs Qac.
Import alignment.
Import Parameters.
Import Qg7 QaO QbI Qco QaI QfZ QZ.
Import QRU Qde.
Import QRf QPj QS5.

Import QacZ Qs5.
Import QkA QxM QUT Qaa Qr1 Qew Qah.
Local Opaque guestAst.
Import Qx1 QPj QO7 Qaq.
Import QzI QXW.
Import Qnd Q2m Q9d.
Import QmA Qxe.
Import QaiO Q2K.
Import Qc4.
Import Qagt Q7m.
Import Qak8 QagK Qak9.
Import Qane QamI Qal8 Qanf.
Import QanC QanU QanV QanW QxM Qew Qah.
Import Qang Qak7 QamV Qr1.
Import QaZY Qab QbT Qc2 QcJ Qe4.
Import QjG QYj QaZX Q7t Qap Qbs Qav Qaa Qou QdB.
Import QbaP Qs5 QFe QWF Qac QajD.
Theorem YcKT {F}(s t:state 64 F)hp tab segments records zones k key idx rv:
mapped s ->YcF s hp tab segments records zones ->Ya s(strlit "addr")key ->
Ya s(strlit "which")(n2w(Yvm k)) ->Ya s(strlit "esz")(n2w(Ywv k)) ->Ya s(strlit "idx")idx ->
evaluate(Yh guestFn_bal_remove_change,s)=(Some(panSem.Return rv),t) ->YcF t hp tab segments records zones.
Proof.
intros M Dir Key Off Width Id Run;pose proof Dir as(H & Name & Floor & Bounds & Index & Lists).
destruct(YeE _ _ _ _ _ _ _ _ _ _(reached_root(Yahq false)s)Run)
as(vs & b & ls & rt & val & z & last & Args & Look & GetAt & Call & At & Tail & Exit & Tick).
cbn[Yc5o Yc5m extra.OPT_MMAP loc eval]in Args;rewrite Name,Key in Args;injection Args as <-.
assert(Decl:FLOOKUP Yi(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>set(get:=en)in * end.
pose proof(YAJ get z _(proj1 M)Call)as Fr.
destruct(YOj _ _ _ Call)as[->|(st & v & Site & LoadedValue & ->)].
- lazymatch type of Tail with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(Row:FLOOKUP(locals entry)(strlit "m")=Some(panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0)]))by(unfold entry;cbn[YaDC set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite evaluate_eqn in Tail;cbn[Yb8P evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(YaQ4 false))in Tail;cbn[YaQ4 YaDC Ybxw evaluate_body eval]in Tail;rewrite Row in Tail.
change(match evaluate(panLang.Return(Const(n2w 0)),entry)with |(Some _ as res,u)=>(res,u)|(None,u)=>evaluate(YaQ5 false,u)end=(Some(panSem.Return rv),last))in Tail.
rewrite(evaluate_eqn(panLang.Return _))in Tail;cbn[evaluate_body eval]in Tail;injection Tail as _ <-.
apply(Yty s t hp tab segments records zones);[rewrite Exit;exact Fr|exact Dir].
- destruct(Yhm _ _ _ LoadedValue)as(ad & ->).
lazymatch type of Tail with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(Row:FLOOKUP(locals entry)(strlit "m")=Some(panSem.RStruct[ValWord(n2w 1);ValWord ad]))by(unfold entry;cbn[YaDC set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite evaluate_eqn in Tail;cbn[Yb8P evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(YaQ4 false))in Tail;cbn[YaQ4 YaDC Ybxw evaluate_body eval]in Tail;rewrite Row in Tail.
change(match evaluate(Skip,entry)with |(Some _ as res,u)=>(res,u)|(None,u)=>evaluate(YaQ5 false,u)end=(Some(panSem.Return rv),last))in Tail.
rewrite(evaluate_eqn Skip)in Tail;change(evaluate(YaQ5 false,entry)=(Some(panSem.Return rv),last))in Tail.
destruct(YbbZ s hp tab 20 24 segments(fun _ p=>records p)Index)as(Layout & Values).
pose proof(YQM get z tab key ad records(proj1 M)eq_refl eq_refl Values Call)as A.
assert(Local:forall x,x<>strlit "m" ->FLOOKUP(locals entry)x=FLOOKUP(locals s)x)by(intros x N;unfold entry;cbn[YaDC set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
apply(Yty last t hp tab segments records zones Exit).
refine(YhWU entry last hp tab segments records zones k ad idx rv(path_mapped _ _ _ _ M At)
(Yty s entry hp tab segments records zones Fr Dir)A _ _ _ _ Tail).
+ cbn[eval loc];rewrite Row;reflexivity.
+ unfold Ya;rewrite Local by discriminate;exact Off.
+ unfold Ya;rewrite Local by discriminate;exact Width.
+ unfold Ya;rewrite Local by discriminate;exact Id.
Qed.
End QbaQ.

Module QbfS.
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
Import QN QT QU Qak QY QaX QaF QaJ Qkr Qa7 QiG.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qqq QIJ Qat QQ Qad Qae QfZ Qbc QnG QZ Qav QaC.
Import QNn QaB.
Import QSp.
Import QSB QaL QfB.
Import QrJ QwR.
Import QQq QrA Qg0.
Import QDS QaF Qak QY.
Import Qti QO7 QJ Qbs Qac.
Import alignment.
Import Parameters.
Import Qg7 QaO QbI Qco QaI QfZ QZ.
Import QRU Qde.
Import QRf QPj QS5.

Import QacZ Qs5.
Import QkA QxM QUT Qaa Qr1 Qew Qah.
Local Opaque guestAst.
Import Qx1 QPj QO7 Qaq.
Import QzI QXW.
Import Qnd Q2m Q9d.
Import QmA Qxe.
Import QaiO Q2K.
Import Qc4.
Import Qagt Q7m.
Import Qak8 QagK Qak9.
Import Qane QamI Qal8 Qanf.
Import QanC QanU QanV QanW QxM Qew Qah.
Import Qang Qak7 QamV Qr1 QajD.
Import QjG QaZY Qab QbT Qc2 QdB QcJ Qe4.
Definition account_row_pair kind k:=(kind=BalanceRow /\k=BalanceList) \/(kind=CodeRow /\k=CodeList).
Import QgC.
Lemma account_row_returned_list {F}kind k(s t:state 64 F)ptr rv:
account_row_pair kind k ->Ya s(strlit "ad")ptr ->evaluate(Y17 kind,s)=(Some(panSem.Return rv),t) ->
exists l,eval s(Yala kind)=Some(ValWord l) /\Yj s ptr(Yvm k)=Word l.
Proof.
intros Pair Ad Run;destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & val & mid & last & Args & Rest).
change(extra.OPT_MMAP(eval s)[Yala kind;Const(n2w(Yatv kind));loc "idx"]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval s(Yala kind))as[v|]eqn:E;[|discriminate].
destruct Pair as[(-> & ->)|(-> & ->)];destruct(Yhm _ _ _ E)as(l & ->);exists l;split;[reflexivity| |reflexivity|].
all:destruct(YJV s _ _ l E)as(p & P & Cell);unfold Ya in P;rewrite Ad in P;injection P as <-;exact Cell.
Qed.
Theorem YfAi {F}kind k(start s t:state 64 F)hp tab segments records zones key idx rv:
account_row_pair kind k ->mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh(Ybyg kind))s ->
YcF s hp tab segments records zones ->aligned 3 hp ->w2n hp<=w2n Yy ->Ya s(strlit "addr")key ->
(forall a,Yct key 20 a ->exists b len,segments b len /\YA b len a) ->w2n key+20<=dimword 64 ->
Ya s(strlit "idx")idx ->row_values kind s ->evaluate(Yh(Ybyg kind),s)=(Some(panSem.Return rv),t) ->
exists stop more rs zs,w2n hp<=w2n stop<=w2n Yy /\YoA hp segments records zones more rs zs /\YcF t stop tab more rs zs.
Proof.
intros Pair M Base At Dir Al High Key Query Fit I V Run.
assert(Body:Yh(Ybyg kind)=DecCall(strlit "ad")One(strlit "bal_ensure_account")[loc "addr"](Y17 kind))by(destruct Pair as[(-> & _)|(-> & _)];reflexivity).
rewrite Body in At,Run.
destruct(YfAm start s t(Y17 kind)hp tab segments records zones key rv M Base At Dir Al High Key Query Fit Run)
as(caller & last & ptr & mid & seg & rs & zs & Here & Tail & Exit & Ad & Locals & Align & Grow & Member & First & Next).
destruct(account_row_returned_list kind k caller last ptr rv Pair Ad Tail)as(l & Arg & Cell).
assert(Id:Ya caller(strlit "idx")idx)by(unfold Ya;rewrite Locals by discriminate;exact I).
assert(Values:row_values kind caller).
{ destruct Pair as[(-> & _)|(-> & _)].
- destruct V as(w & Val & Ty);exists w;rewrite Locals by discriminate;auto.
- destruct V as(c & len & C & L);exists c,len;unfold Ya;rewrite !Locals by discriminate;auto. }
destruct(Yegw kind caller last mid tab seg rs zs ptr k l idx rv Next Member Cell ltac:(destruct Pair as[(-> & ->)|(-> & ->)];reflexivity)
(path_mapped _ _ _ _ M Here)(proj2 Grow)Arg Id Values Tail)as(stop & more & fresh & Room & Second & End).
exists stop,more,rs,fresh;split;[lia|split;[eapply YbFM;[exact(proj1 Grow)|exact First|exact Second]|]];exact(Yty last t stop tab more rs fresh Exit End).
Qed.
End QbfS.

Module QbfT.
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
Import QN QT QU Qak QY QaX QaF QaJ Qkr Qa7 QiG.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qqq QIJ Qat QQ Qad Qae QfZ Qbc QnG QZ Qav QaC.
Import QNn QaB.
Import QSp.
Import QSB QaL QfB.
Import QrJ QwR.
Import QQq QrA Qg0.
Import QDS QaF Qak QY.
Import Qti QO7 QJ Qbs Qac.
Import alignment.
Import Parameters.
Import Qg7 QaO QbI Qco QaI QfZ QZ.
Import QRU Qde.
Import QRf QPj QS5.

Import QacZ Qs5.
Import QkA QxM QUT Qaa Qr1 Qew Qah.
Local Opaque guestAst.
Import Qx1 QPj QO7 Qaq.
Import QzI QXW.
Import Qnd Q2m.
Import QmA Qxe.
Import QaiO Q2K.
Import Qc4.
Import Qagt Q7m.
Import Qak8 QagK Qak9.
Import Qane QamI Qal8 Qanf.
Import QanC QanU QanV QanW QxM Qew Qah.
Import Qang Qak7 QamV Qr1 QajD.
Import QjG QaZY Qab QbT Qc2 QdB QcJ Qe4.
Import Qbd Q9d QaM.
Import QgC.
Theorem YhWB {F}(start s t:state 64 F)hp tab segments records zones key idx val rv:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_add_nonce_change)s ->
YcF s hp tab segments records zones ->aligned 3 hp ->w2n hp<=w2n Yy ->Ya s(strlit "addr")key ->
(forall a,Yct key 20 a ->exists b len,segments b len /\YA b len a) ->w2n key+20<=dimword 64 ->
Ya s(strlit "idx")idx ->Ya s(strlit "new_nonce")val ->evaluate(Yh guestFn_add_nonce_change,s)=(Some(panSem.Return rv),t) ->
exists stop more rs zs,w2n hp<=w2n stop<=w2n Yy /\YoA hp segments records zones more rs zs /\YcF t stop tab more rs zs.
Proof.
intros M Base At Dir Al High Key Query Fit I V Run.
destruct(YfAm start s t _ hp tab segments records zones key rv M Base At Dir Al High Key Query Fit Run)
as(caller & last & ptr & mid & seg & rs & zs & Here & Tail & Exit & Ad & Locals & Align & Grow & Member & First & Next).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v & u & Read & Rest & ->);destruct(Yhm _ _ _ Read)as(l & ->).
destruct(YJV caller _ _ l Read)as(p & P & Cell);unfold Ya in P;rewrite Ad in P;injection P as <-.
lazymatch type of Rest with evaluate(_,?st)=_=>set(scan:=st)in * end.
assert(Same:Yl scan=Yl caller)by reflexivity.
assert(D:YcF scan mid tab seg rs zs)by(exact(Yty caller scan mid tab seg rs zs Same Next)).
assert(Id:Ya scan(strlit "idx")idx /\Ya scan(strlit "new_nonce")val).
{ unfold scan,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,!Locals by discriminate;auto. }
destruct(Yegv scan u mid tab seg rs zs ptr l idx val rv D Member Cell(path_mapped _ _ _ _ M Here)(proj2 Grow)(YaS _ _ _)(proj1 Id)(proj2 Id)Rest)
as(stop & more & fresh & Room & Second & End).
exists stop,more,rs,fresh;split;[lia|split;[eapply YbFM;[exact(proj1 Grow)|exact First|exact Second]|]].
apply(Yty u t stop tab more rs fresh);[rewrite Exit;reflexivity|exact End].
Qed.
End QbfT.

Module QcXa.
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
Import Qc2 QN QT QJ Qaf QU Qdy QaU Qch Qax Qao QbJ.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition account_change_args off width:list(exp 64):=[loc "addr";Const(n2w off);Const(n2w width);loc "idx"].
Definition account_change_call off width:=Call(Some(None,None))(strlit "bal_remove_change")(account_change_args off width).
Import QaiP QbaO QagK Qbwh.
Definition Yfhr(p:prog 64):N:=match p with
|DecCall _ One f _(DecCall _ One g[panLang.Load _ _;Const w;_]_)=>
if bool_decide(f=strlit "bal_ensure_account" /\g=strlit "lst_upsert_idx")then
if bool_decide(w=n2w 40)then 1 else if bool_decide(w=n2w 24)then 2 else 0 else 0
|DecCall _ One f _(Dec n _(panLang.Load _ _) (Dec _ _ _(Dec _ _ _ _)))=>
if bool_decide(f=strlit "bal_ensure_account" /\n=strlit "l")then 3 else 0
|_=>if Ydgb p then 4 else 0 end.
Definition Ybrc(body p:prog 64):=negb(Yfhr p=?0) &&(Yfhr p=?Yfhr body).
Definition YbSg(name:funname)(body:prog 64):=
forallb(YqF(Ybrc body)(fun f=>bool_decide(f=name)))(functions guestAst) &&
forallb(YaE(YhI(Ybrc body)(fun _=>false))(fun _=>true))(functions guestAst) &&
excludes_site(YhI(Ybrc body)(fun _=>false))(fun _=>true)Ybk &&
negb(Ybrc body Ybk) && Ybrc body body.
Example vector_origin_checks:
YbSg(strlit "add_balance_change")(Yh guestFn_add_balance_change)=true /\
YbSg(strlit "add_nonce_change")(Yh guestFn_add_nonce_change)=true /\
YbSg(strlit "add_code_change")(Yh guestFn_add_code_change)=true /\
YbSg(strlit "bal_remove_change")(Yh guestFn_bal_remove_change)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Yd36 {F}name body(before en:state 64 F):
YbSg name body=true ->code before=Yi ->reached Ybk before body en ->
exists vs ls rt,lookup_code Yi name vs=Some(body,(ls,rt)) /\locals en=ls.
Proof.
intros Check C At;unfold YbSg in Check;repeat rewrite Bool.andb_true_iff in Check;destruct Check as((((D & Parents) & Safe) & Off) & Yes);apply negb_true_iff in Off.
destruct(Ygb(Ybrc body)(fun _=>false)(fun f=>bool_decide(f=name))D Parents Ybk before en body C Safe Off At Yes)
as(site & caller & Visit & _ & [Bad|(fn & args & ls & rt & Name & Here & (vals & A & Look & Tick) & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn;exists vals,ls,rt;rewrite(YN _ _ C _ _ Visit)in Look;auto.
Qed.
End QcXa.

Module Qaqp.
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
Import Qc2 QN QT QJ Qaf QU Qdy QaU Qch Qax Qao QbJ.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaiP QbaO QagK Qbwh.
Import QcXa QbD.
Import list.
Ltac vector_lookup_types Look Locals Decl :=
revert Locals;unfold lookup_code in Look;rewrite Decl in Look;destruct(_ && _)%bool eqn:OK in Look;[|discriminate Look];
apply Bool.andb_true_iff in OK as[_ Rel];apply bool_decide_spec in Rel;
repeat match type of Rel with list.LIST_REL _(_::_)_=>inversion Rel;subst;clear Rel;match goal with H:list.LIST_REL _ _ _|-_=>rename H into Rel end end;
inversion Rel;subst;clear Rel;injection Look as <-;let Loc := fresh in intro Loc;unfold Ya;rewrite Loc;
cbn[snd]in *;repeat match goal with H:One=shape_of ?x |- _=>destruct(Ye4 x(eq_sym H))as[? ->];clear H end.
Lemma Ya1e {F}(before en:state 64 F):
code before=Yi ->reached Ybk before(Yh guestFn_add_balance_change)en ->exists key idx,Ya en(strlit "addr")key /\Ya en(strlit "idx")idx /\row_values BalanceRow en.
Proof.
intros C At;destruct(Yd36 _ _ before en(proj1 vector_origin_checks)C At)as(vs & ls & rt & Look & Locals).
assert(Decl:FLOOKUP Yi(strlit "add_balance_change")=Some([(strlit "addr",One);(strlit "idx",One);(strlit "post_balance",Comb[One;One;One;One])],(Yh guestFn_add_balance_change,One)))by(vm_compute;reflexivity).
unfold row_values;vector_lookup_types Look Locals Decl;repeat eexists;try reflexivity;auto.
Qed.
Lemma Ya1g {F}(before en:state 64 F):
code before=Yi ->reached Ybk before(Yh guestFn_add_nonce_change)en ->exists key idx val,Ya en(strlit "addr")key /\Ya en(strlit "idx")idx /\Ya en(strlit "new_nonce")val.
Proof.
intros C At;destruct(Yd36 _ _ before en(proj1(proj2 vector_origin_checks))C At)as(vs & ls & rt & Look & Locals).
assert(Decl:FLOOKUP Yi(strlit "add_nonce_change")=Some([(strlit "addr",One);(strlit "idx",One);(strlit "new_nonce",One)],(Yh guestFn_add_nonce_change,One)))by(vm_compute;reflexivity).
vector_lookup_types Look Locals Decl;repeat eexists;try reflexivity;auto.
Qed.
Lemma Ya1f {F}(before en:state 64 F):
code before=Yi ->reached Ybk before(Yh guestFn_add_code_change)en ->exists key idx,Ya en(strlit "addr")key /\Ya en(strlit "idx")idx /\row_values CodeRow en.
Proof.
intros C At;destruct(Yd36 _ _ before en(proj1(proj2(proj2 vector_origin_checks)))C At)as(vs & ls & rt & Look & Locals).
assert(Decl:FLOOKUP Yi(strlit "add_code_change")=Some([(strlit "addr",One);(strlit "idx",One);(strlit "code",One);(strlit "code_len",One)],(Yh guestFn_add_code_change,One)))by(vm_compute;reflexivity).
unfold row_values;vector_lookup_types Look Locals Decl;repeat eexists;try reflexivity;auto.
Qed.
Lemma Ya1h {F}(before en:state 64 F):
code before=Yi ->reached Ybk before(Yh guestFn_bal_remove_change)en ->exists key idx,Ya en(strlit "addr")key /\Ya en(strlit "idx")idx.
Proof.
intros C At;destruct(Yd36 _ _ before en(proj2(proj2(proj2 vector_origin_checks)))C At)as(vs & ls & rt & Look & Locals).
assert(Decl:FLOOKUP Yi(strlit "bal_remove_change")=Some([(strlit "addr",One);(strlit "which",One);(strlit "esz",One);(strlit "idx",One)],(Yh guestFn_bal_remove_change,One)))by(vm_compute;reflexivity).
vector_lookup_types Look Locals Decl;repeat eexists;try reflexivity;auto.
Qed.
End Qaqp.

Module QawL.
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
Import QN QT QU Qak QY QaX QaF QaJ Qkr Qa7 QiG.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qqq QIJ Qat QQ Qad Qae QfZ Qbc QnG QZ Qav QaC.
Import QNn QaB.
Import QSp.
Import QSB QaL QfB.
Import QrJ QwR.
Import QQq QrA Qg0.
Import QDS QaF Qak QY.
Import Qti QO7 QJ Qbs Qac.
Import alignment.
Import Parameters.
Import Qg7 QaO QbI Qco QaI QfZ QZ.
Import QRU Qde.
Import QRf QPj QS5.

Import QacZ Qs5.
Import QkA QxM QUT Qaa Qr1 Qew Qah.
Local Opaque guestAst.
Import Qx1 QPj QO7 Qaq.
Import QzI QXW.
Import Qnd Q2m Q9d.
Import QmA Qxe.
Import QaiO Q2K.
Import Qc4.
Import Qagt Q7m.
Import Qak8 QagK Qak9.
Import Qane QamI Qal8 Qanf.
Import QanC QanU QanV QanW QxM Qew Qah.
Import Qang Qak7 QamV Qr1 QajD.
Import QjG QaZY Qab QbT Qc2 QdB QcJ Qe4.
Import QbaQ QbfS QbfT QgC Qaqp Qaf QbJ QaiP QbaO.
Theorem YfAS {F}(start before s t:state 64 F)cmd hp tab segments records zones rv:
List.In cmd YYT ->mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ybk before ->
reached Ybk before cmd s ->YcF s hp tab segments records zones ->aligned 3 hp ->w2n hp<=w2n Yy ->
(forall key,Ya s(strlit "addr")key ->(forall a,Yct key 20 a ->exists b len,segments b len /\YA b len a) /\w2n key+20<=dimword 64) ->
evaluate(cmd,s)=(Some(panSem.Return rv),t) ->
exists stop more rs zs,w2n hp<=w2n stop<=w2n Yy /\YoA hp segments records zones more rs zs /\YcF t stop tab more rs zs.
Proof.
intros Choices M Base Start At Dir Al High Query Run.
pose proof(YN _ _(proj1 M)_ _ Start)as C;pose proof(Yn _ _ _ _ _ _ Start At)as Enter.
destruct Choices as[<-|[<-|[<-|[<-|[]]]]].
- destruct(Ya1e before s C At)as(key & idx & K & I & V);destruct(Query key K)as(Q & Fit).
exact(YfAi BalanceRow BalanceList start s t hp tab segments records zones key idx rv(or_introl(conj eq_refl eq_refl))M Base Enter Dir Al High K Q Fit I V Run).
- destruct(Ya1g before s C At)as(key & idx & v & K & I & V);destruct(Query key K)as(Q & Fit).
exact(YhWB start s t hp tab segments records zones key idx v rv M Base Enter Dir Al High K Q Fit I V Run).
- destruct(Ya1f before s C At)as(key & idx & K & I & V);destruct(Query key K)as(Q & Fit).
exact(YfAi CodeRow CodeList start s t hp tab segments records zones key idx rv(or_intror(conj eq_refl eq_refl))M Base Enter Dir Al High K Q Fit I V Run).
- destruct(Ya1h before s C At)as(key & idx & K & I).
destruct(Ydga before s C At)as(off & width & Shape & O & W).
exists hp,segments,records,zones;split;[lia|split;[apply Y0Z|]].
destruct Shape as[(-> & ->)|[(-> & ->)|(-> & ->)]];[apply(YcKT s t hp tab segments records zones BalanceList key idx rv)|apply(YcKT s t hp tab segments records zones NonceList key idx rv)|apply(YcKT s t hp tab segments records zones CodeList key idx rv)];try assumption;exact(path_mapped _ _ _ _ M Enter).
Qed.
End QawL.

Module QZA.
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
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Import alignment.
Import QgJ QcV.
Import Parameters.
Import Qaym QLU QarJ QdF QaiP Qa5m QaL QbO QfC Qah Qdw QfE Qao QcA Qcm Qcu Qaw QG QaN Qan Qf1 Qcg Qrw Qth Qax Qba Qd8 Qaq9 Q7m Qag.
Import QbJ QC4 QF3 Qaqo Qcb Qjo QbM QUa Qas.
Import QavM QhA Qby8 Qd2 QawL QasK QeU QgC Qc4 QjO Qaqp QavK QahT QavL QYj QatW Qaum QIu.
Import QSj.
Theorem YhWv {F}(start en b u z:state 64 F)bs pl rows n bo arr tx log buf cell pins
hp directory segments records zones f(vs:list(panSem.v 64))cmd ls rt rv:
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ybk en ->
w2n YF<=w2n cell ->w2n cell+8<=w2n bs ->YZ2 pins ->
List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]) ->
lookup_code Yi f vs=Some(cmd,(ls,rt)) ->
reached Ybk en YbG b ->
reached YbG b cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->
YaV u bs pl rows n bo arr tx log builder ->
Yp3 u bs pl rows n bo arr tx log builder buf segments records zones ->YvD u tx pins ->
YcF u hp directory segments records zones ->
Yla u hp bs pl rows n bo arr tx log builder segments records zones ->
Ycr segments records zones bs 80 ->
Ycr segments records zones tx 72 ->
Ycr segments records zones cell 8 ->
(forall key,Ya u(strlit "addr")key ->w2n key+20<=dimword 64 /\YvI u bs pl rows n bo arr tx log builder key 20) ->
exists stop more rs zs,w2n hp<=w2n stop /\YoA hp segments records zones more rs zs /\
YcF z stop directory more rs zs /\Yla z stop bs pl rows n bo arr tx log builder more rs zs /\
YaV z bs pl rows n bo arr tx log builder /\
Yp3 z bs pl rows n bo arr tx log builder buf more rs zs /\
(forall a,YD5 tx cell pins a ->memory z a=memory u a) /\YJ8 u z bs pl rows n bo arr tx log builder.
Proof.
intros builder M Base Root Floor Before Off Names Look Bsite At Run Group Index Pin Dir Snapshot BlockOwned TxOwned CellOwned Operand.
pose proof(Yn _ _ _ _ _ _ Root Bsite)as ToB;pose proof(path_mapped _ _ _ _ M ToB)as Mb;pose proof(YN _ _(proj1 Mb)_ _ At)as C.
assert(Vec:List.In f YaME)by(change(List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"add_storage_write";"bal_remove_change";"remove_storage_write"]));cbn[map List.In]in *;tauto).
assert(Full:List.In f QC4.YOM)by(cbn[QC4.YOM map List.In]in *;tauto).
pose proof(Ybm8 f vs cmd ls rt Full Vec Look)as Vbody.
assert(Safe:YjK[]cmd=true /\YhO cmd=true /\excludes_site YlV Yl9 cmd=true /\
keeps_key(strlit "bs")Ydm cmd=true /\keeps_key(strlit "ts")Yz1 cmd=true).
{ destruct Vec as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];
first[lookup_merge_table_body Look(Yh guestFn_add_balance_change)
|lookup_merge_table_body Look(Yh guestFn_add_nonce_change)
|lookup_merge_table_body Look(Yh guestFn_add_code_change)
|lookup_merge_table_body Look(Yh guestFn_add_storage_write)
|lookup_merge_table_body Look(Yh guestFn_bal_remove_change)
|lookup_merge_table_body Look(Yh guestFn_remove_storage_write)];
repeat split;reflexivity. }
destruct Safe as(Marks & Pure & NoInit & Block & Tx).
pose proof Group as(front & old & fresh & H & A & Hi & BL & TL & _ & _ & B & T & _ & Gr & _).
unfold Yo in H;rewrite(proj1 Dir)in H;injection H as <-;pose proof(proj1 Dir)as H.
destruct(Yhk cmd u z(w2n hp)rv C Marks Pure NoInit
(ex_intro _ hp(conj H(conj(N.le_refl _)Hi)))Run)as(stop & Ptr & Grow).
assert(Range:Yf4 u).
{ exists hp;split;[exact H|unfold YsP;change(w2n hp<=scratchStart)in Hi;assert(sourceBase<=w2n YF)by(vm_compute;discriminate);split;[lia|exact(conj Hi A)]]. }
destruct(Yvw QG.entry_call start 0(proj1 M)Base(YuT start M Base)(cmd,u)
(Yn _ _ _ _ _ _ ToB At)Pure _ _ Run Logic.I(N.le_0_l _)Range)as(h & P & _ & _ & Align).
rewrite Ptr in P;injection P as <-;destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
destruct(Index hp old fresh H B T Gr)as(r & Name & Width & Order & Ready & Apart & Scratch & SeparatedRanges).
set(frame:=Y4p(YcT4 bs tx cell pins(old++fresh)r)(memory u)).
assert(SafeWord:owned_below frame hp).
{ intros a[Inside|[Pinned|(q & len & Seg & Cell)]].
- destruct Inside as[[_ Bound]|[[_ Bound]|(peer & base & len & R & Seg & _ & Bound)]];try lia.
pose proof(Yc1 u hp peer base len(proj1(proj1 Gr peer R))Seg);lia.
- apply(proj2(YdL8 u bs pl rows n bo arr tx log builder hp cell pins Group H ltac:(change(w2n YF)with 2701132496 in Floor;lia)Before ltac:(lia)Off(fun off tab I=>proj2(proj1(Pin off tab I)))a Pinned)).
- pose proof(Yc1 u hp r q len Ready Seg);unfold YA in Cell;lia. }
assert(Keep:forall a,cells frame a ->memory z a=memory u a).
{ assert(Key:exists key,Ya u(strlit "addr")key).
{ destruct Vbody as[<-|[<-|[<-|[<-|[]]]]].
- destruct(Ya1e en u(YN _ _(proj1 M)_ _ Root) (Yn _ _ _ _ _ _ Bsite At))as(key & _ & K & _ & _);eauto.
- destruct(Ya1g en u(YN _ _(proj1 M)_ _ Root) (Yn _ _ _ _ _ _ Bsite At))as(key & _ & _ & K & _ & _);eauto.
- destruct(Ya1f en u(YN _ _(proj1 M)_ _ Root) (Yn _ _ _ _ _ _ Bsite At))as(key & _ & K & _ & _);eauto.
- destruct(Ya1h en u(YN _ _(proj1 M)_ _ Root) (Yn _ _ _ _ _ _ Bsite At))as(key & _ & K & _);eauto. }
destruct Key as(key & K);destruct(Operand key K)as(Fit & Words).
assert(Bound:96<=w2n hp<=w2n Yy)by(change(w2n YF)with 2701132496 in Floor;lia).
pose proof(YegK u hp directory segments records zones bs pl rows n bo arr tx log builder cell pins old fresh r key
Dir Snapshot BlockOwned TxOwned CellOwned SeparatedRanges A Bound TL Off Pin K Fit Words B T Gr)as EntryDir.
assert(Setup:forall x,reached cmd u(Yh guestFn_bal_ensure_account)x ->Yaan x frame)by(intros x Here;exact(YamH cmd u x _ frame Vbody C EntryDir Here(or_introl eq_refl))).
assert(Removal:forall x,reached cmd u(Yahq false)x ->YaDI x frame)by(intros x Here;apply Ybe3;exact(YamH cmd u x _ frame Vbody C EntryDir Here(or_intror eq_refl))).
refine(Ybqy start b u z frame f vs cmd ls rt rv hp M Base ToB Names Look At H Hi Setup _ Run).
intros x Here;exact(Ybqx cmd start en u x frame Vbody(proj1 M)Root(Yn _ _ _ _ _ _ Bsite At)Removal Here). }
assert(Words:forall a,active_record_cells bs tx(old++fresh)a ->memory z a=memory u a)by(intros;apply Keep;left;assumption).
destruct(YfAS start en u z cmd hp directory segments records zones rv Vbody M Base Root
(Yn _ _ _ _ _ _ Bsite At)Dir A Hi
ltac:(intros key K;destruct(Operand key K)as(Fit & Q);split;[exact(YegI u hp bs pl rows n bo arr tx log builder segments records zones key 20 Snapshot Q)|exact Fit])Run)
as(top & more & rs & zs & Large & Progress & Final).
pose proof(proj1 Final)as PFinal;unfold Yo in Ptr,PFinal;rewrite Ptr in PFinal;injection PFinal as <-.
assert(Kept:Yla z stop bs pl rows n bo arr tx log builder more rs zs /\YJ8 u z bs pl rows n bo arr tx log builder).
{ refine(YaF6 u z hp stop bs pl rows n bo arr tx log builder segments records zones more rs zs Snapshot Progress
(proj1 Grow)ltac:(pose proof(w2n_lt hp);lia)ltac:(pose proof(w2n_lt hp);lia)Dom Byte _ _ _).
- split;[exact Dom|intros a Own;apply Words;left;exact Own].
- split;[exact Dom|intros a Own;apply Words;right;left;exact Own].
- intros xs ys X Y All peer base len a Inside Seg Own.
destruct(Ypk u hp hp bs tx _ _ old fresh xs ys _ _ B T Gr X Y All)as(<- & <-).
apply Words;right;right;exists peer,base,len;auto. }
exists stop,more,rs,zs;split;[exact(proj1 Grow)|split;[exact Progress|split;[exact Final|split;[exact(proj1 Kept)|]]]].
split.
- refine(YcGR u z bs pl rows n bo arr tx log builder hp stop Group H Ptr Align Grow _ _ Dom Byte _).
+ exact(Yao _ _(proj1 block_pointer_after_init)(cmd,u)C Block _ _ Run).
+ exact(Yao _ _(proj1 message_transaction_pointer)(cmd,u)C Tx _ _ Run).
+ intros xs ys X Y All;destruct(Ypk u hp hp bs tx _ _ old fresh xs ys _ _ B T Gr X Y All)as(<- & <-);exact Words.
- split;[|split;[intros a Own;apply Keep;right;left;exact Own|exact(proj2 Kept)]].
intros h xs ys Ph B' T' Gr';unfold Yo in Ph;rewrite Ptr in Ph;injection Ph as <-.
destruct(Ya0l u z bs tx hp stop _ old fresh xs ys ltac:(lia)TL(proj1 Grow)B T Gr Dom Byte Words B' T' Gr')as(<- & <-).
exists r;split.
+ assert(Key:keeps_key(Yae false)Y9v cmd=true).
{ destruct Names as[<-|[<-|[<-|[<-|[]]]]];first[lookup_merge_table_body Look(Yh guestFn_add_balance_change)|lookup_merge_table_body Look(Yh guestFn_add_nonce_change)|lookup_merge_table_body Look(Yh guestFn_add_code_change)|lookup_merge_table_body Look(Yh guestFn_bal_remove_change)];reflexivity. }
rewrite(Yao _ _ vector_index_closed(cmd,u)C Key _ _ Run);exact Name.
+ split;[exact Width|split;[exact Order|split;[|split;[exact Apart|split;[exact Scratch|]]]]].
* destruct Ready as(L & W & Wide & Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(Yfr u z hp stop _ _ _(table_lanes r)_ Content(proj1 Grow)W eq_refl Dom Byte _).
intros base len a Seg Cell;apply Keep;right;right;exists base,len;auto.
* exact(YboO u hp r segments records zones more rs zs Ready SeparatedRanges Progress).
Qed.

Theorem YbVB {F}(start en b u z:state 64 F)bs pl rows n bo arr tx log buf cell pins
hp directory segments records zones f(vs:list(panSem.v 64))cmd ls rt rv:
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ybk en ->
w2n YF<=w2n cell ->w2n cell+8<=w2n bs ->map fst pins=[24;32;48] ->
List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]) ->
lookup_code Yi f vs=Some(cmd,(ls,rt)) ->
reached Ybk en YbG b ->
reached YbG b cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->
YaV u bs pl rows n bo arr tx log builder ->
Yp3 u bs pl rows n bo arr tx log builder buf segments records zones ->YvD u tx pins ->
YcF u hp directory segments records zones ->
Yla u hp bs pl rows n bo arr tx log builder segments records zones ->
Ycr segments records zones bs 80 ->
Ycr segments records zones tx 72 ->
Ycr segments records zones cell 8 ->
(forall key,Ya u(strlit "addr")key ->w2n key+20<=dimword 64 /\YvI u bs pl rows n bo arr tx log builder key 20) ->
exists stop more rs zs,w2n hp<=w2n stop /\YoA hp segments records zones more rs zs /\
YcF z stop directory more rs zs /\Yla z stop bs pl rows n bo arr tx log builder more rs zs /\
YaV z bs pl rows n bo arr tx log builder /\
Yp3 z bs pl rows n bo arr tx log builder buf more rs zs /\
(forall a,YD5 tx cell pins a ->memory z a=memory u a) /\YJ8 u z bs pl rows n bo arr tx log builder.
Proof.
intros builder M B Root Low Before Off.
exact(YhWv start en b u z bs pl rows n bo arr tx log buf cell pins
hp directory segments records zones f vs cmd ls rt rv M B Root Low Before(Ya1n pins Off)).
Qed.
End QZA.

Module QaWK.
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
Import QN QT QU Qc2 QfZ QZ QaJ QaX QaB Qav QaF Qpi Qbc QbN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q5e QcE Qf2 QaY.
Import Q3T Qac QmM Qd3.
Import QrJ Q94 Qak QY Qkr Qqq QaL QfB QQ Qae Qaa Qad QaF Qat.
Import Qbd Q23 Qe4 Qam QJ Qaf.
Import Qc7 Q3n QaP Qdr Qbw QapV.
Import Qazj QM0 Qbs Qab.
Import QaHT Qew QdF Q21.
Import QaHV QbtR QKs Qs5 QaM.
Section BuilderIndex.
Context {F:Type}(storage:bool)(start:state 64 F)(buf:word 64)(P:state 64 F->Prop).
Local Abbreviation index_body:=(builder_index_body storage).
Definition YbL2 p:=forall s t rv,reached index_body start p s ->Ya s(strlit "kb")buf ->
P(Yl s) ->evaluate(p,s)=(Some(panSem.Return rv),t) ->P(Yl t).
Hypothesis M:mapped start.
Hypothesis Key:forall p s t,YAK p ->reached index_body start p s ->Ya s(strlit "kb")buf ->
evaluate(p,s)=(None,t) ->P(Yl s) ->locals t=locals s /\P(Yl t).
Hypothesis Miss:YbL2(Yq2 storage).
Lemma YhQ2 p q:YAK p ->falls_through p=true ->YbL2 q ->YbL2(Seq p q).
Proof.
intros Piece Fall Next s t rv At K Live Run;destruct(YaB _ _ _ _ _ Fall Run)as(mid & Put & Tail).
destruct(Key p s mid Piece(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))K Put Live)as(L & G).
apply(Next mid t rv(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Put)));[unfold Ya;rewrite L;exact K|exact G|exact Tail].
Qed.
Lemma YhQ3 retshape args g e:
YbL2(DecCall(strlit "m")retshape(strlit "htab_get")args(Seq(If g(panLang.Return e)Skip)(Yq2 storage))).
Proof.
intros s t rv At K Live Run;destruct(YeE _ _ _ _ _ _ _ _ _ _ At Run)as(vs & body & ls & rt & val & mid & last & Args & Look & Enter & Get & Post & Tail & Exit & Cl).
rewrite(YN _ _(proj1 M)_ _ At)in Look;lookup_merge_table_body Look(Yh guestFn_htab_get).
pose proof(YAJ _ mid val(YN _ _(proj1 M)_ _ Enter)Get)as Frame.
lazymatch type of Tail with evaluate(_,?x)=_=>set(pre:=x)in * end.
assert(Fr:Yl pre=Yl s)by(exact Frame);rewrite Exit.
destruct(Yb03 _ _ _ _ _ _ _ _ Post Tail)as[H|(Visit & Body)].
- now rewrite H,Fr.
- apply(Miss pre last rv Visit);[unfold pre,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K|now rewrite Fr|exact Body].
Qed.
End BuilderIndex.

Theorem YhQY {F}storage(start:state 64 F)(buf:word 64)(P:state 64 F->Prop):
mapped start ->
(forall p s t,YAK p ->reached(builder_index_body storage)start p s ->Ya s(strlit "kb")buf ->
evaluate(p,s)=(None,t) ->P(Yl s) ->locals t=locals s /\P(Yl t)) ->
YbL2 storage start buf P(Yq2 storage) ->
forall t rv,FLOOKUP(globals start)Ybz=Some(ValWord buf) ->
P(Yl start) ->evaluate(builder_index_body storage,start)=(Some(panSem.Return rv),t) ->P(Yl t).
Proof.
intros M Key Miss t rv B Live Run.
assert(At:reached(builder_index_body storage)start(builder_index_body storage)start)by(apply reached_root).
destruct storage;cbn[builder_index_body]in At,Run.
all:destruct(YES _ _ _ _ _ _ _ _ _ At Run)as(x & last & Read & _ & Visit & Tail).
all:destruct(returned_decl _ _ _ _ _ _ _ Run)as(w & z & R & E & Final).
all:rewrite Read in R;injection R as <-;rewrite Tail in E;injection E as <-.
all:change(FLOOKUP(globals start)Ybz=Some x)in Read;rewrite B in Read;injection Read as <-.
all:rewrite Final;change(P(Yl last)).
all:lazymatch type of Tail with evaluate(?q,?en)=_=>
lazymatch type of Miss with YbL2 ?mode _ _ _ _=>
assert(Prefix:YbL2 mode start buf P q);
[|exact(Prefix en last rv Visit(YaS _ _ _)Live Tail)]end end.
all:repeat first[solve[eapply YhQ3;[exact M|exact Miss]]|
eapply YhQ2;[exact Key|unfold YAK;auto 6|reflexivity|]].
Qed.

Theorem YceB {F}(start:state 64 F)(buf:word 64)(P:state 64 F->Prop):
mapped start ->
(forall p s t,YAK p ->reached(builder_index_body false)start p s ->Ya s(strlit "kb")buf ->
evaluate(p,s)=(None,t) ->P(Yl s) ->locals t=locals s /\P(Yl t)) ->
YbL2 false start buf P(Yq2 false) ->
forall t rv,FLOOKUP(globals start)Ybz=Some(ValWord buf) ->
P(Yl start) ->evaluate(builder_index_body false,start)=(Some(panSem.Return rv),t) ->P(Yl t).
Proof. exact(YhQY false start buf P). Qed.
End QaWK.

Module Qby9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qas.
Import Qy2 Qfv Qar Qbx Qa4 Qaq QaI Qad QZ Qb5 Qbn QaT Qa9 Qcq Qbm QaO Qbb QuA QbX QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdc QoG.
Import QRt.
Import QUa.
Open Scope N_scope.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Import alignment.
Import QgJ QcV.
Import Qaym Q3n ProtectedGlobal Qc7 Qa2X QLU QaL.
Lemma YhQZ {F}(s t:state 64 F)p buf bs pl rows n bo arr tx log builder cell pins:
YAK p ->mapped s ->Ya s(strlit "kb")buf ->
w2n bs+80<=w2n buf ->YbDi builder buf ->w2n buf+64<=w2n tx ->w2n cell+8<=w2n bs ->
YZ2 pins ->YaV s bs pl rows n bo arr tx log builder ->
YvD s tx pins ->evaluate(p,s)=(None,t) ->
locals t=locals s /\YaV t bs pl rows n bo arr tx log builder /\
(forall a,YD5 tx cell pins a ->memory t a=memory s a).
Proof.
intros Piece M K Low Lo Hi Prior Off G Pins Run.
pose proof G as(hp & xs & ys & H & A & Max & BL & TL & _).
destruct(YKu s t buf p Piece(proj1 M)K ltac:(pose proof(w2n_lt tx);lia)Run)as(Loc & Around).
assert(Same:forall k,FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intro k;refine(ProtectedGlobal.globals_check_sound k _(Yvk k 5)p _ s t _(proj1 M)Run).
destruct Piece as[->|[->| ->]];reflexivity. }
destruct(active_key_region bs pl rows n log bo arr builder tx buf Lo Hi)as(base0 & size0 & Cover & Bl & Bh).
assert(Region:Yda(Ybp bs pl rows n log bo arr builder tx)tx base0 size0)by(left;exact Cover).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
split;[exact Loc|split].
- refine(YcGR s t bs pl rows n bo arr tx log builder hp hp G H _ A ltac:(lia) (Same _) (Same _)Dom Byte _).
+ unfold Yo;rewrite Same;exact H.
+ intros old fresh B T Gr a[Bound|[Bound|(r & base & len & R & Seg & Cell)]];apply Around.
* unfold YA in Bound;lia.
* unfold YA in Bound;lia.
* destruct(proj1 Gr r R)as(_ & Apart);pose proof(Apart _ _ _ _ Region Seg)as Away.
unfold YS in Away;unfold YA in Cell;lia.
- assert(Scratch:exists b len,Yda(Ybp bs pl rows n log bo arr builder tx)tx b len /\w2n b<=w2n buf /\w2n buf+64<=w2n b+len)
by(exists base0,size0;split;[exact Region|lia]).
intros a Owned;apply Around;exact(proj2(YeRy s bs pl rows n bo arr tx log builder buf hp cell pins G H Scratch Hi ltac:(lia)
Off(fun off tab I=>proj2(proj1(Pins off tab I)))a Owned)).
Qed.
End Qby9.

Module QbtT.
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
Import QRt.
Open Scope N_scope.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Import QbT QfS Qii QdV QCp.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QIu Qrx QlY QLU.
Import SourceSemantics.
Import QYa Qnn QUa QYh Qip Qcp QfN QfW Qai Qan Qcs Qaj QaW.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Import Qau QXm QYF QYi Qew Qvd QKs Qcp.
Import QaWK Qby9 QF3 QaLI QbfR Qar Qas.
Import alignment.
Import Parameters.
Definition YcTU {F}(en:state 64 F)bs pl rows n bo arr tx log builder:=
(forall u,reached index_body en(Yq2 false)u ->exists item finish aw i addr value,
Ya u(strlit "addr")addr /\YeTk item u bs pl rows n bo arr tx log builder aw /\
Ya item(strlit "t")aw /\Ya item(strlit "ordinal")i /\
evaluate(Yh guestFn_htab_item,item)=(Some(panSem.Return(panSem.RStruct[ValWord(n2w 1);ValWord addr;value])),finish)).
End QbtT.

Module QbCJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qas.
Import Qy2 Qfv Qar Qbx Qa4 Qaq QaI Qad QZ Qb5 Qbn QaT Qa9 Qcq Qbm QaO Qbb QuA QbX QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdc QoG.
Import QRt.
Open Scope N_scope.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Import alignment.
Import QgJ QcV.
Import Qaym Q3n ProtectedGlobal Qc7 Qa2X QLU QaL.
Import QasK Qaxp Qpv QeU Qc4 QgC QmA Qf8.
Import QSj.
Lemma YhV4 {F}(s t:state 64 F)p hp directory segments records zones buf bs pl rows n bo arr tx log:
let builder:=BuilderKeyBuffer buf in
YAK p ->mapped s ->Ya s(strlit "kb")buf ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->w2n tx+72<=w2n hp ->
YcF s hp directory segments records zones ->
Yla s hp bs pl rows n bo arr tx log builder segments records zones ->
Ywc segments buf 64 ->Yaoh records zones buf 64 ->
evaluate(p,s)=(None,t) ->
YcF t hp directory segments records zones /\
Yla t hp bs pl rows n bo arr tx log builder segments records zones /\YJ8 s t bs pl rows n bo arr tx log builder.
Proof.
intros builder Piece M Key Low High TxFit Dir Snap Covered(RecordsAway & ListsAway)Run.
destruct(YKu s t buf p Piece(proj1 M)Key ltac:(pose proof(w2n_lt hp);lia)Run)as(Loc & Around).
assert(Same:forall k,FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intro k;refine(ProtectedGlobal.globals_check_sound k _(Yvk k 5)p _ s t _(proj1 M)Run).
destruct Piece as[->|[->| ->]];reflexivity. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Ptr:Yo t hp)by(unfold Yo;rewrite Same;exact(proj1 Dir)).
destruct(YfAu s t hp hp directory segments segments records zones(fun b len=>b=buf /\len=64)
Dir M Dom Byte Ptr(N.le_refl _) (or_introl eq_refl) (Same _)ltac:(intros a Bound Out;apply Around;exact(Out buf 64(conj eq_refl eq_refl)))
ltac:(intros b len(-> & ->);exact Covered)ltac:(intros ad b len R(-> & ->);exact(RecordsAway ad R))
ltac:(intros ad k b len z cap A Z(-> & ->);exact(ListsAway ad k b len A Z)))as(Final & Grow).
split;[exact Final|].
refine(YaF6 s t hp hp bs pl rows n bo arr tx log builder segments records zones segments records zones Snap Grow(N.le_refl _)
ltac:(pose proof(w2n_lt hp);lia)ltac:(pose proof(w2n_lt hp);lia)Dom Byte _ _ _).
- split;[exact Dom|intros a Bound;unfold YA in Bound;apply Around;lia].
- split;[exact Dom|intros a Bound;unfold YA in Bound;apply Around;lia].
- intros old fresh B Y Gr r b len a In Seg Bound.
assert(Reservation:Yda(Ybp bs pl rows n log bo arr builder tx)tx buf 64).
{ left;unfold Ybp,builder;cbn[YoM Ypo].
right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt hp);lia);lia]. }
pose proof(proj2(proj1 Gr r In)buf 64 b len Reservation Seg)as Away.
unfold YS in Away;unfold YA in Bound;apply Around;lia.
Qed.
End QbCJ.

Module QbJr.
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
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Import QbT QfS Qii QdV QCp.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QIu Qrx QlY QLU.
Import Qby7 QF3 Qcb.
Import Qbpb QeU Qc4 QgC QjG QhA QWZ Qbm7.
Import QSj.
Theorem YhV3 {F}(s t:state 64 F)hp directory segments records zones bs pl rows n bo arr tx log builder addr ret keybuf:
mapped s ->YaV s bs pl rows n bo arr tx log builder ->
YcF s hp directory segments records zones ->
Yp3 s bs pl rows n bo arr tx log builder keybuf segments records zones ->
Yla s hp bs pl rows n bo arr tx log builder segments records zones ->Ya s(strlit "addr")addr ->w2n addr+20<=dimword 64 ->
YvI s bs pl rows n bo arr tx log builder addr 20 ->
evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
exists top more,w2n hp<=w2n top /\YoA hp segments records zones more records zones /\
YcF t top directory more records zones /\Yla t top bs pl rows n bo arr tx log builder more records zones /\
Yp3 t bs pl rows n bo arr tx log builder keybuf more records zones /\YJ8 s t bs pl rows n bo arr tx log builder.
Proof.
intros M G Dir Index Snapshot Addr Fit Query Run.
pose proof G as(front & old & fresh & H & Al & End & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Gr & Bounds).
unfold Yo in H;rewrite(proj1 Dir)in H;injection H as <-.
set(row:=YaC).
assert(Member:List.In row(block_rows++[YaC]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybg s bs _ old row Block Member)as(pre & item & post & Cut & (Slot & _)).
destruct(Yoj s t bs(Yv item)ret(proj1 M)Bs Slot Run)as(en & fin & rv & key & Entry & Exit & Input & T & K & V & Body).
unfold Ya in Input,Addr;rewrite Addr in Input;injection Input as <-.
assert(Ge:YaV en bs pl rows n bo arr tx log builder)
by(change(YaV(Yl en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(Se:Yj en bs(record_offset row)=Word(Yv item))
by(change(Yj(Yl en)bs(record_offset row)=Word(Yv item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Q:YvI en bs pl rows n bo arr tx log builder addr 20)
by(change(YvI(Yl en)bs pl rows n bo arr tx log builder addr 20);rewrite Entry;exact Query).
assert(De:YcF en hp directory segments records zones)
by(exact(Yty s en hp directory segments records zones Entry Dir)).
assert(Snap:Yla en hp bs pl rows n bo arr tx log builder segments records zones)
by(change(Yla(Yl en)hp bs pl rows n bo arr tx log builder segments records zones);rewrite Entry;exact Snapshot).
destruct(Snap)as(os & fs & B & Y & Group & Sep).
assert(Cover:forall h xs ys,List.Forall2(YaP en bs)(block_rows++[YaC])xs ->
List.Forall2(YaP en tx)tx_rows ys ->YdC en h(Yda(Ybp bs pl rows n log bo arr builder tx)tx)(xs++ys) ->
forall x,Yct addr(record_key_size row)x ->exists b len,
(Yda(Ybp bs pl rows n log bo arr builder tx)tx b len \/exists q,List.In q(xs++ys) /\Yv q<>Yv item /\YV q b len) /\YA b len x).
{ intros h xs ys B' T' Gr' x Key.
destruct(Q h xs ys B' T' Gr' x Key)as(q & b & len & InQ & Seg & Cell).
assert(Gr0:YdC en hp(Yda(Ybp bs pl rows n log bo arr builder tx)tx)(old++fresh))
by(change(YdC(Yl en)hp(Yda(Ybp bs pl rows n log bo arr builder tx)tx) (old++fresh));rewrite Entry;exact Gr).
assert(B0:List.Forall2(YaP en bs)(block_rows++[YaC])old)
by(change(List.Forall2(YaP(Yl en)bs)(block_rows++[YaC])old);rewrite Entry;exact Block).
assert(T0:List.Forall2(YaP en tx)tx_rows fresh)
by(change(List.Forall2(YaP(Yl en)tx)tx_rows fresh);rewrite Entry;exact Tx).
destruct(Ypk en hp h bs tx _ _ old fresh xs ys _ _ B0 T0 Gr0 B' T' Gr')as(<- & <-).
exists b,len;split;[right;exists q;split;[apply in_or_app;right;exact InQ|split;[|exact Seg]]|exact Cell].
intros Eq;rewrite Cut,<-app_assoc,map_app in Unique;cbn[map]in Unique.
apply(List.NoDup_remove_2(map Yv pre)(map Yv(post++fresh))(Yv item)Unique).
apply in_or_app;right;rewrite <-Eq;apply in_map;apply in_or_app;right;exact InQ.
}
destruct(YfAL en fin hp directory segments records zones bs pl rows n bo arr tx log builder true row(Yv item)addr(n2w 1)rv De Ge Member Se Me T K V Fit Cover
ltac:(intros xs ys B' Y' Gr';destruct(Ypk en hp hp bs tx _ _ os fs xs ys _ _ B Y Group B' Y' Gr')as(<- & <-);exact Sep)Body)
as(top & more & Grow & Progress & Final & Tables & Retains).
exists top,more;split;[exact Grow|split;[exact Progress|split;[exact(Yty fin t top directory more records zones Exit Final)|split]]].
- change(Yla(Yl t)top bs pl rows n bo arr tx log builder more records zones);rewrite Exit;exact Tables.
- split.
2:{ intros r Present;change(YRt(Yl t)bs pl rows n bo arr tx log builder r);rewrite Exit.
apply Retains.
- change(YRt(Yl en)bs pl rows n bo arr tx log builder r);rewrite Entry;exact Present.
- assert(InR:List.In r fresh)by(exact(Yazx s hp bs pl rows n bo arr tx log builder old fresh r Present Block Tx Gr)).
intro E;rewrite Cut,<-app_assoc,map_app in Unique;cbn[map]in Unique.
apply(List.NoDup_remove_2(map Yv pre)(map Yv(post++fresh))(Yv item)Unique).
apply in_or_app;right;rewrite <-E;apply in_map;apply in_or_app;right;exact InR. }
refine(Yalj fin t bs pl rows n bo arr tx log builder keybuf more records zones Exit _).
refine(Yegz en fin bs pl rows n bo arr tx log builder true row(Yv item)addr(n2w 1)rv keybuf segments more records zones
Ge Member Se Me T K V Fit Cover _(proj1 Progress)Body).
exact(Yalj s en bs pl rows n bo arr tx log builder keybuf segments records zones Entry Index).
Qed.
End QbJr.

Module Qrc.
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
Import Qjx QfE Qao Qcu QcA Qdw Qcm QfN QfW Qcs Qcp Qjk.
Import alignment.
Import QgJ.
Import QasK QeU Qc4 QgC QiI QdJ Qas.
Example witness_accounts_key:
forallb(Qah.entry_ok(strlit "bal_accounts")Yq1)(functions guestAst)=true /\
keeps_key(strlit "bal_accounts")Yq1 after_block_read=true.
Proof. vm_compute;split;reflexivity. Qed.

Import QSj.
Theorem YaMO input ctxt s0 k en last lower hp directory segments records zones bs pl rows n bo arr tx log builder nib rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaD=Some(ValWord nib) ->w2n nib+64<=w2n bs ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
YaV en bs pl rows n bo arr tx log builder ->w2n YF<=w2n bs ->
YcF en hp directory segments records zones ->
Yla en hp bs pl rows n bo arr tx log builder segments records zones ->
(forall b len,Yea en hp directory segments records zones b len ->w2n nib+64<=w2n b /\w2n YF<=w2n b) ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
exists top,w2n hp<=w2n top /\YcF last top directory segments records zones /\
Yla last top bs pl rows n bo arr tx log builder segments records zones /\YJ8 en last bs pl rows n bo arr tx log builder.
Proof.
intros D start At Nib Nlo U P G Floor Dir Snap Geo Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Me;pose proof(proj1 Me)as C.
pose proof G as(h & old & fresh & Hp & Al & Hi & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Gr & Bounds).
unfold Yo in Hp;rewrite(proj1 Dir)in Hp;injection Hp as <-.
assert(Keep:forall a,w2n nib+64<=w2n a ->w2n YF<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory en a).
{ intros a A B Top;apply(YjH en last a rv C);[|exact Run].
exact(initialized_witness_word input ctxt s0 k en last hp nib a lower rv D At(proj1 Dir)Hi Top Nib A B U P Run Time). }
destruct(Yhk after_block_read en last(w2n hp)rv C eq_refl eq_refl eq_refl(ex_intro _ hp(conj(proj1 Dir)(conj(N.le_refl _)Hi)))Run)as(top & Ptr & Grow).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exists top;split;[lia|split].
- refine(YoN en last hp top directory segments segments records zones Dir Me Dom Byte Ptr(proj1 Grow) (or_introl eq_refl)
(Yao _ _(proj1 witness_accounts_key)(after_block_read,en)C(proj2 witness_accounts_key)_ _ Run)_).
intros b len Piece a Cell;destruct(Geo b len Piece)as(NibFit & Old).
pose proof(YmL en hp directory segments records zones Dir b len Piece)as(_ & _ & End).
unfold YA in Cell;apply Keep;lia.
- refine(YaF6 en last hp top bs pl rows n bo arr tx log builder segments records zones segments records zones
Snap(Y0Z _ _ _ _) (proj1 Grow)ltac:(pose proof(w2n_lt hp);lia)ltac:(pose proof(w2n_lt hp);lia)Dom Byte _ _ _).
+ split;[exact Dom|intros a Cell;unfold YA in Cell;apply Keep;lia].
+ split;[exact Dom|intros a Cell;unfold YA in Cell;apply Keep;lia].
+ intros xs ys X Y All r b len a In Seg Cell;destruct(proj1 All r In)as(Ready & Apart).
destruct(Yc1 en hp r b len Ready Seg)as(Lo & End).
assert(Prefix:YS(n2w 88)(w2n bs+80-88)b len).
{ apply Apart;[left;unfold Ybp;right;right;right;right;right;auto|exact Seg]. }
unfold YS in Prefix;change(w2n(n2w 88:word 64))with 88 in Prefix.
unfold YA in Cell;destruct Prefix;apply Keep;try lia.
all:destruct Ready as(Base & _);unfold sourceBase in Base;lia.
Qed.
End Qrc.

Module QAn.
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
Import Qjx QfE Qao Qcu QcA Qdw Qcm QfN QfW Qcs Qcp Qjk.
Import alignment.
Import QgJ.
Import QbGa QF3 QbM.
Example witness_preserves_index:forallb(Qah.entry_ok(Yae false)Yq1)(functions guestAst)=true /\keeps_key(Yae false)Yq1 after_block_read=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YhpY input ctxt s0 k en last lower bs pl rows n bo arr tx log builder nib rv buf:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaD=Some(ValWord nib) ->w2n nib+64<=w2n bs ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
YaV en bs pl rows n bo arr tx log builder ->YC6 en bs pl rows n bo arr tx log builder buf ->w2n YF<=w2n bs ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
YC6 last bs pl rows n bo arr tx log builder buf.
Proof.
intros D start At Nib Nlo U P G Index Floor Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yad _ _ _ D)as Base;pose proof(YN _ _(proj1 M)_ _ At)as C.
pose proof G as(hp & old & fresh & Hp & Al & Hi & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Gr & Bounds).

assert(Old:forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x L H;apply(YjH en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi H Nib);try assumption;lia. }
destruct(Yhk after_block_read en last(w2n hp)rv C eq_refl eq_refl eq_refl(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Run)as(next & H & Span).
assert(Range:Yf4 en).
{ exists hp;split;[exact Hp|unfold YsP;change(w2n hp<=scratchStart)in Hi;assert(sourceBase<=w2n YF)by(vm_compute;discriminate);split;[lia|exact(conj Hi Al)]]. }
destruct(Yvw QG.entry_call start 0(proj1 M)Base(YuT start M Base)(after_block_read,en)At eq_refl _ _ Run Logic.I(N.le_0_l _)Range)as(other & Ptr & _ & _ & Align).
unfold Yo in H;rewrite H in Ptr;injection Ptr as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Gl:Y0y en last).
{ intros g In;pose proof witness_withdrawal_globals as All;rewrite forallb_forall in All;specialize(All g In);apply andb_true_iff in All as(OK & Check);exact(Yao _ _ OK(_,en)C Check _ _ Run). }
apply(YezG en last bs pl rows n bo arr tx log builder hp next buf G Hp H Align Span);try assumption.
- apply Gl;unfold Yv2;cbn[List.map List.In];tauto.
- apply Gl;unfold Yv2;cbn[List.map List.In];tauto.
- exact(Yao _ _(proj1 witness_preserves_index)(after_block_read,en)C(proj2 witness_preserves_index)_ _ Run).
Qed.
End QAn.

Module QqY.
Import Qas.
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
Import Qjx QfE Qao Qcu QcA Qdw Qcm QfN QfW Qcs Qcp Qjk.
Import alignment.
Import QF3 Qcb QbM QjS.
Import QhA QAn.
Lemma Yc8Z {F}(en last:state 64 F)bs pl rows n bo arr tx log builder hp next buf segments records zones:
YaV en bs pl rows n bo arr tx log builder ->Yo en hp ->
Yo last next ->aligned 3 next ->w2n hp<=w2n next<=w2n Yy ->
FLOOKUP(globals last)(strlit "bs")=FLOOKUP(globals en)(strlit "bs") ->
FLOOKUP(globals last)(strlit "ts")=FLOOKUP(globals en)(strlit "ts") ->
memaddrs last=memaddrs en ->be last=be en ->
(forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x) ->
FLOOKUP(globals last)(Yae false)=FLOOKUP(globals en)(Yae false) ->
Yp3 en bs pl rows n bo arr tx log builder buf segments records zones ->
Yp3 last bs pl rows n bo arr tx log builder buf segments records zones.
Proof.
intros(h & old & fresh & Ptr & Al & Hi & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Gr & Bounds)Hp H Align Span G T Dom Byte Old Name Index.
unfold Yo in Ptr;rewrite Hp in Ptr;injection Ptr as <-.
set(owns:=Yda(Ybp bs pl rows n log bo arr builder tx)tx).
assert(Bo:List.Forall2(YaP last bs)(block_rows++[YaC])old).
{ apply(transfer_table_bindings en last bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Old;lia]|exact Block].
intros r InR;apply in_app_or in InR as[I|[<-|[]]];[exact(Yif _ _ block_rows_checked _ I)|reflexivity]. }
assert(Tf:List.Forall2(YaP last tx)tx_rows fresh).
{ apply(transfer_table_bindings en last tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Old;lia]|exact Tx].
intros r InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity || (vm_compute;discriminate). }
assert(Full:YdC last next owns(old++fresh)).
{ apply(YwA en last hp next _ _ Gr(proj1 Span)Dom Byte).
intros r b len a R Sg[L E];destruct(proj1 Gr r R)as(Ready & Apart).
destruct(Yc1 en hp r b len Ready Sg)as(Lo & End).
assert(ApartPrefix:YS(n2w 88)(w2n bs+80-88)b len).
{ apply Apart;[left;unfold Ybp;right;right;right;right;right;auto|exact Sg]. }
unfold YS in ApartPrefix;change(w2n(n2w 88:word 64))with 88 in ApartPrefix;destruct ApartPrefix;apply Old;try lia.
destruct Ready as(BaseR & _);unfold sourceBase in BaseR;lia. }
intros h xs ys P B' T' Gr';unfold Yo in P;rewrite H in P;injection P as <-.
destruct(Ypk last next next bs tx _ _ old fresh xs ys _ _ Bo Tf Full B' T' Gr')as(<- & <-).
destruct(Index hp old fresh Hp Block Tx Gr)as(r & Global & Width & Order & Ready & Apart & Scratch & Catalog).
exists r;split;[now rewrite Name|split;[exact Width|split;[exact Order|split;[|exact(conj Apart(conj Scratch Catalog))]]]].
pose proof Ready as(L & W & Wide & Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(Yfr en last hp next _ _ _(table_lanes r)_ Content(proj1 Span)W eq_refl Dom Byte _).
intros b len x Seg[Cell End];pose proof(Yc1 en hp r b len Ready Seg).
pose proof(Apart(n2w 88)(w2n bs+80-88)b len(or_introl(conj eq_refl eq_refl))Seg)as Away.
unfold YS in Away;change(w2n(n2w 88:word 64))with 88 in Away;unfold sourceBase in L;apply Old;lia.
Qed.

Theorem YaTM input ctxt s0 k en last lower bs pl rows n bo arr tx log builder nib rv buf segments records zones:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaD=Some(ValWord nib) ->w2n nib+64<=w2n bs ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
YaV en bs pl rows n bo arr tx log builder ->Yp3 en bs pl rows n bo arr tx log builder buf segments records zones ->w2n YF<=w2n bs ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
Yp3 last bs pl rows n bo arr tx log builder buf segments records zones.
Proof.
intros D start At Nib Nlo U P G Index Floor Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yad _ _ _ D)as Base;pose proof(YN _ _(proj1 M)_ _ At)as C.
pose proof G as(hp & old & fresh & Hp & Al & Hi & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Gr & Bounds).

assert(Old:forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x L H;apply(YjH en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi H Nib);try assumption;lia. }
destruct(Yhk after_block_read en last(w2n hp)rv C eq_refl eq_refl eq_refl(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Run)as(next & H & Span).
assert(Range:Yf4 en).
{ exists hp;split;[exact Hp|unfold YsP;change(w2n hp<=scratchStart)in Hi;assert(sourceBase<=w2n YF)by(vm_compute;discriminate);split;[lia|exact(conj Hi Al)]]. }
destruct(Yvw QG.entry_call start 0(proj1 M)Base(YuT start M Base)(after_block_read,en)At eq_refl _ _ Run Logic.I(N.le_0_l _)Range)as(other & Ptr & _ & _ & Align).
unfold Yo in H;rewrite H in Ptr;injection Ptr as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Gl:Y0y en last).
{ intros g In;pose proof witness_withdrawal_globals as All;rewrite forallb_forall in All;specialize(All g In);apply andb_true_iff in All as(OK & Check);exact(Yao _ _ OK(_,en)C Check _ _ Run). }
apply(Yc8Z en last bs pl rows n bo arr tx log builder hp next buf segments records zones G Hp H Align Span);try assumption.
- apply Gl;unfold Yv2;cbn[List.map List.In];tauto.
- apply Gl;unfold Yv2;cbn[List.map List.In];tauto.
- exact(Yao _ _(proj1 witness_preserves_index)(after_block_read,en)C(proj2 witness_preserves_index)_ _ Run).
Qed.
End QqY.

Module QbCK.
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
Import QUa.
Open Scope N_scope.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Import QbT QfS Qii QdV QCp.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QIu Qrx QlY QLU.
Import SourceSemantics.
Import QYa Qnn QUa QYh Qip Qcp QfN QfW Qai Qan Qcs Qaj QaW.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Import QbJr Qrc QdU QjG Qc4 QeU QgC QdJ QhA QqY QWZ.
Import QSj.
Theorem YhWK input ctxt s0 k entry s t bs pl rows n bo arr tx log builder addr nib(cell:word64)pins lower rv hp directory segments records zones floor keybuf:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start index_body entry ->reached index_body entry block_lookup_tail s ->
FLOOKUP(globals entry)YaD=Some(ValWord nib) ->w2n nib+64<=w2n cell ->
w2n YF<=w2n cell ->w2n cell+8<=w2n bs ->YZ2 pins ->
YaV s bs pl rows n bo arr tx log builder ->YvD s tx pins ->
YcF s hp directory segments records zones ->
Yp3 s bs pl rows n bo arr tx log builder keybuf segments records zones ->
Yla s hp bs pl rows n bo arr tx log builder segments records zones ->
Yvr directory records zones floor ->w2n nib+64<=floor ->w2n YF<=floor ->
Ya s(strlit "addr")addr ->w2n addr+20<=dimword 64 ->YvI s bs pl rows n bo arr tx log builder addr 20 ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(block_lookup_tail,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
exists top more,w2n hp<=w2n top /\YoA hp segments records zones more records zones /\
YcF t top directory more records zones /\Yla t top bs pl rows n bo arr tx log builder more records zones /\
Yp3 t bs pl rows n bo arr tx log builder keybuf more records zones /\YJ8 s t bs pl rows n bo arr tx log builder.
Proof.
intros D start Root At Nib Nlo Floor Prior Off G Pin Dir Index Snap HeapFloor DirectoryNib DirectorySponge Addr Fit Query U P Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YN _ _(proj1 M)_ _ Root)as Ce;pose proof(YN _ _ Ce _ _ At)as Cs.
destruct(YoL block_lookup_tail s s t addr rv(reached_root _ _)Cs Addr Run)
as[Fr|(en & fin & before & last & val & Visit & Eq & Arg & Mark & Back & _ & Reach & Read & Exit)].
- exists hp,segments;split;[lia|split;[apply Y0Z|]].
split.
+ exact(Yty s t hp directory segments records zones Fr Dir).
+ split.
* change(Yla(Yl t)hp bs pl rows n bo arr tx log builder segments records zones);rewrite Fr;exact Snap.
* split.
-- exact(Yalj s t bs pl rows n bo arr tx log builder keybuf segments records zones Fr Index).
-- exact(YbTk s t bs pl rows n bo arr tx log builder Fr).
- assert(Low:88<=w2n cell)by(change(w2n YF)with 2701132496 in Floor;lia).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ At Visit)))as Me.
assert(Ge:YaV en bs pl rows n bo arr tx log builder)
by(change(YaV(Yl en)bs pl rows n bo arr tx log builder);rewrite Eq;exact G).
assert(Q:YvI en bs pl rows n bo arr tx log builder addr 20)
by(change(YvI(Yl en)bs pl rows n bo arr tx log builder addr 20);rewrite Eq;exact Query).
destruct(YcJb en fin bs pl rows n bo arr tx log builder addr cell pins val Me Ge Low Prior Off
ltac:(change(YvD(Yl en)tx pins);rewrite Eq;exact Pin)Arg Fit Q Mark)as(New & Keep).
assert(Gb:YaV before bs pl rows n bo arr tx log builder)
by(change(YaV(Yl before)bs pl rows n bo arr tx log builder);rewrite Back;exact New).
destruct(YhV3 en fin hp directory segments records zones bs pl rows n bo arr tx log builder addr val keybuf Me Ge
(Yty s en hp directory segments records zones Eq Dir)
(Yalj s en bs pl rows n bo arr tx log builder keybuf segments records zones Eq Index)
ltac:(change(Yla(Yl en)hp bs pl rows n bo arr tx log builder segments records zones);rewrite Eq;exact Snap)
Arg Fit Q Mark)as(mid & more & Grow & Progress & Mid & Snapshot & MidIndex & MarkWrite).
assert(MidDir:YcF before mid directory more records zones)
by(exact(Yty fin before mid directory more records zones Back Mid)).
assert(MidSnap:Yla before mid bs pl rows n bo arr tx log builder more records zones)
by(change(Yla(Yl before)mid bs pl rows n bo arr tx log builder more records zones);rewrite Back;exact Snapshot).
pose proof(Yn _ _ _ _ _ _ At Reach)as A;pose proof(Yn _ _ _ _ _ _ Root A)as Full.
destruct index_witness_checked as(_ & _ & _ & Closed & Key).
assert(Nb:FLOOKUP(globals before)YaD=Some(ValWord nib))by(rewrite(proj2(Yam _ _ Closed _ _ _ _ Ce Key A));exact Nib).
assert(Time:lower<=clock last)by(pose proof(YaN _ _ _ _ Reach)as T;rewrite Run,Read in T;cbn[snd]in T;lia).
assert(Geo:forall b len,Yea before mid directory more records zones b len ->w2n nib+64<=w2n b /\w2n YF<=w2n b).
{ intros b len Piece.
pose proof(Yun before mid directory more records zones floor
(proj2(proj2(proj2(proj2(proj2 MidDir)))))HeapFloor b len Piece);lia. }
destruct(YaMO input ctxt s0 k before last lower mid directory more records zones bs pl rows n bo arr tx log builder nib rv
D Full Nb ltac:(lia)U P Gb ltac:(lia)MidDir MidSnap Geo Read Time)as(top & End & Final & Tables & WitnessWrite).
exists top,more;split;[lia|split;[exact Progress|split]].
+ exact(Yty last t top directory more records zones Exit Final).
+ split.
* change(Yla(Yl t)top bs pl rows n bo arr tx log builder more records zones);rewrite Exit;exact Tables.
* split.
-- refine(Yalj last t bs pl rows n bo arr tx log builder keybuf more records zones Exit _).
refine(YaTM input ctxt s0 k before last lower bs pl rows n bo arr tx log builder nib rv keybuf more records zones
D Full Nb ltac:(lia)U P Gb _ ltac:(lia)Read Time).
exact(Yalj fin before bs pl rows n bo arr tx log builder keybuf more records zones Back MidIndex).
-- intros r Present;apply(YbTk last t bs pl rows n bo arr tx log builder Exit).
apply WitnessWrite,(YbTk fin before bs pl rows n bo arr tx log builder Back),MarkWrite.
exact(YbTk s en bs pl rows n bo arr tx log builder Eq r Present).
Qed.
End QbCK.

Module Qbwi.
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
Import QRt.
Open Scope N_scope.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Import QbT QfS Qii QdV QCp.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QIu Qrx QlY QLU.
Import SourceSemantics.
Import QYa Qnn QUa QYh Qip Qcp QfN QfW Qai Qan Qcs Qaj QaW.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Import Qau QXm QYF QYi Qew Qvd QKs Qcp.
Import QaWK Qby9 QF3 QaLI QbfR Qar Qas.
Import alignment.
Import Parameters.
Import QbtT QbCJ QbCK QhA QWZ QjG Qc4 QeU QgC Qd2 QdU.
Import QSj.
Import Q3n Qazj.
Theorem Ycpv input ctxt s0 k s t bs pl rows n bo arr tx log buf nib cell pins lower rv
hp directory segments records zones floor(I:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
reached QG.entry_call start index_body s ->
FLOOKUP(globals s)Ybz=Some(ValWord buf) ->FLOOKUP(globals s)YaD=Some(ValWord nib) ->
w2n nib+64<=w2n cell ->w2n YF<=w2n cell ->w2n cell+8<=w2n bs ->
w2n bs+80<=w2n buf ->aligned 3 buf ->w2n buf+64<=w2n tx ->YZ2 pins ->
YaV s bs pl rows n bo arr tx log builder ->YvD s tx pins ->
Yp3 s bs pl rows n bo arr tx log builder buf segments records zones ->
YcF s hp directory segments records zones ->
Yla s hp bs pl rows n bo arr tx log builder segments records zones ->
Ycr segments records zones buf 64 ->
Yvr directory records zones floor ->w2n nib+64<=floor ->w2n YF<=floor ->
YcTU s bs pl rows n bo arr tx log builder ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(index_body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
I(Yl s) ->
(forall p x y,YAK p ->mapped x ->Ya x(strlit "kb")buf ->
YaV x bs pl rows n bo arr tx log builder ->
evaluate(p,x)=(None,y) ->I(Yl x) ->I(Yl y)) ->
(forall x y addr val,reached index_body s block_lookup_tail x ->
YaV x bs pl rows n bo arr tx log builder ->Ya x(strlit "addr")addr ->
w2n addr+20<=dimword 64 ->YvI x bs pl rows n bo arr tx log builder addr 20 ->
evaluate(block_lookup_tail,x)=(Some(panSem.Return val),y) ->I(Yl x) ->I(Yl y)) ->
(forall x y val,reached index_body s(Yhh false)x ->
Ya x(strlit "kb")buf ->YaV x bs pl rows n bo arr tx log builder ->
YC6 x bs pl rows n bo arr tx log builder buf ->
evaluate(Yhh false,x)=(Some(panSem.Return val),y) ->I(Yl x) ->I(Yl y)) ->
I(Yl t) /\exists top more,w2n hp<=w2n top /\YoA hp segments records zones more records zones /\
YaV t bs pl rows n bo arr tx log builder /\
Yp3 t bs pl rows n bo arr tx log builder buf more records zones /\
YcF t top directory more records zones /\
Yla t top bs pl rows n bo arr tx log builder more records zones /\
(forall a,YD5 tx cell pins a ->memory t a=memory s a) /\YJ8 s t bs pl rows n bo arr tx log builder.
Proof.
intros D start builder Root KB Nib NL Floor Before Low Align Hi Off G Pin Index Dir Snap BufOwned FloorHeap NibHeap SpongeHeap Source U P Run Cut InitialI KeyI ReadI AllocI.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
assert(FrameId:forall x:state 64 HostMemory.HostMemory,Yl(Yl x)=Yl x)
by(intros[];reflexivity).
set(Pred:=fun x:state 64 HostMemory.HostMemory=>I x /\exists h more,w2n hp<=w2n h /\
YoA hp segments records zones more records zones /\
YaV x bs pl rows n bo arr tx log builder /\
Yp3 x bs pl rows n bo arr tx log builder buf more records zones /\
YvD x tx pins /\YcF x h directory more records zones /\
Yla x h bs pl rows n bo arr tx log builder more records zones /\
Ycr more records zones buf 64 /\
(forall a,YD5 tx cell pins a ->memory x a=memory s a) /\YJ8 s x bs pl rows n bo arr tx log builder).
assert(Initial:Pred(Yl s)).
{ split;[exact InitialI|exists hp,segments];split;[lia|split;[apply Y0Z|]].
split;[exact G|split;[exact Index|split;[exact Pin|split;[|split;[exact Snap|split;[exact BufOwned|split;[intros;reflexivity|intros r Present;exact Present]]]]]]].
exact(Yty s(Yl s)hp directory segments records zones(FrameId s)Dir). }
assert(Result:Pred(Yl t)).
{ refine(YceB s buf Pred Ms _ _ t rv KB Initial Run).
- intros p x y Piece At Key Do(Ix0 & h & more & Larger & Grow & Gu & Ix & Pu & DirX & SnapX & Owned & Previous & Retained).
pose proof(path_mapped _ _ _ _ Ms At)as Mx.
destruct(YhQZ x y p buf bs pl rows n bo arr tx log builder cell pins Piece Mx Key Low eq_refl Hi Before Off Gu Pu Do)
as(Loc & G1 & Keep).
pose proof(Yg4y x y p buf bs pl rows n bo arr tx log more records zones Piece Mx Key Low Hi Gu Ix Do)as I1.
pose proof Gu as(front & _ & _ & Ptr & _ & _ & _ & TxFit & _).
unfold Yo in Ptr;rewrite(proj1 DirX)in Ptr;injection Ptr as <-.
destruct(YhV4 x y p h directory more records zones buf bs pl rows n bo arr tx log Piece Mx Key Low Hi TxFit
(Yty(Yl x)x h directory more records zones(eq_sym(FrameId x))DirX)SnapX
(proj1 Owned)(proj2 Owned)Do)as(DirY & SnapY & Retains).
split;[exact Loc|split;[exact(KeyI p x y Piece Mx Key Gu Do Ix0)|exists h,more]].
split;[exact Larger|split;[exact Grow|split;[exact G1|split;[exact I1|split]]]].
+ exact(YaQf x y tx cell pins Pu(proj1(evaluate_invariants _ _ _ _ Do))Keep).
+ split;[exact(Yty y(Yl y)h directory more records zones(FrameId y)DirY)|split;[exact SnapY|split;[exact Owned|]]].
split;[intros a Own;exact(eq_trans(Keep a Own)(Previous a Own))|].
intros r Present;exact(Retains r(Retained r Present)).
- intros u z v At Key(Iu0 & current & parts & Earlier & SoFar & Gu & Iu & Pu & DirU & SnapU & BufU & Previous & Retained)Do.
destruct(Source u At)as(item & finish & aw & i & addr & value & Addr & Row & Tab & Ord & Item).
destruct(YlAW item finish u bs pl rows n bo arr tx log builder aw i addr value Gu Row Tab Ord Item)as(Fit & Words).
destruct(Yamc false index_body s u z addr buf v(proj1 Ms)At Addr Key Do)
as(getter & mid & pre & last & got & Get & Entry & Arg & Read & A & After & Buf & Alloc & Exit & Cl & Time).
assert(Time0:lower<=clock mid)by(pose proof(YaN _ _ _ _ Get)as E;rewrite Run,Read in E;cbn[snd]in E;lia).
destruct(YkgZ input ctxt s0 k s getter mid bs pl rows n bo arr tx log builder addr nib cell pins lower got D Root Get Nib NL Floor Before Off
ltac:(change(YaV(Yl getter)bs pl rows n bo arr tx log builder);rewrite Entry;exact Gu)
ltac:(change(YvD(Yl getter)tx pins);rewrite Entry;exact Pu)Arg Fit
ltac:(change(YvI(Yl getter)bs pl rows n bo arr tx log builder addr 20);rewrite Entry;exact Words)U P Read Time0)as(New & Keep).
assert(Gp:YaV pre bs pl rows n bo arr tx log builder)
by(change(YaV(Yl pre)bs pl rows n bo arr tx log builder);rewrite After;exact New).
assert(Pp:YvD pre tx pins).
{ change(YvD(Yl pre)tx pins);rewrite After;change(YvD mid tx pins).
apply(YaQf getter mid tx cell pins);[change(YvD(Yl getter)tx pins);rewrite Entry;exact Pu|exact(proj1(evaluate_invariants _ _ _ _ Read))|exact Keep]. }

assert(Gg:YaV getter bs pl rows n bo arr tx log builder)
by(change(YaV(Yl getter)bs pl rows n bo arr tx log builder);rewrite Entry;exact Gu).
assert(Pg:YvD getter tx pins)by(change(YvD(Yl getter)tx pins);rewrite Entry;exact Pu).
assert(Q:YvI getter bs pl rows n bo arr tx log builder addr 20)
by(change(YvI(Yl getter)bs pl rows n bo arr tx log builder addr 20);rewrite Entry;exact Words).
destruct(YhWK input ctxt s0 k s getter mid bs pl rows n bo arr tx log builder addr nib cell pins lower got current directory parts records zones floor buf
D Root Get Nib NL Floor Before Off Gg Pg
(Yty(Yl u)getter current directory parts records zones ltac:(rewrite FrameId;exact Entry)DirU)
(Yalj u getter bs pl rows n bo arr tx log builder buf parts records zones Entry Iu)
ltac:(change(Yla(Yl getter)current bs pl rows n bo arr tx log builder parts records zones);rewrite Entry;exact SnapU)
FloorHeap NibHeap SpongeHeap Arg Fit Q U P Read Time0)as(h & more & Later & Growth & DirM & SnapM & IxM & ReadWrite).
assert(IndexAt:Yp3 pre bs pl rows n bo arr tx log builder buf more records zones)
by(exact(Yalj mid pre bs pl rows n bo arr tx log builder buf more records zones After IxM)).
assert(Ip:YC6 pre bs pl rows n bo arr tx log builder buf)
by(exact(Yaem pre bs pl rows n bo arr tx log builder buf more records zones IndexAt)).
pose proof(Yn _ _ _ _ _ _ Root A)as ToAlloc.
assert(LowBs:sourceBase<=w2n bs)by(change(w2n YF)with 2701132496 in Floor;unfold sourceBase;lia).
assert(Site:Yfjm pre bs pl rows n bo arr tx log builder cell pins).
{ apply(YhQP pre bs pl rows n bo arr tx log builder cell pins(YN _ _(proj1 M)_ _ ToAlloc)ltac:(change(w2n YF)with 2701132496 in Floor;lia)Before Off Gp Pp).
apply(Yf8N pre bs pl rows n bo arr tx log builder buf(path_mapped _ _ _ _ M ToAlloc)Buf ltac:(pose proof(w2n_lt tx);lia)Gp).
exact(Yfm4 pre bs pl rows n bo arr tx log builder buf Ip). }
destruct(Yhwu start pre last bs pl rows n bo arr tx log builder buf cell pins v M(Yad _ _ _ D)
ToAlloc Floor Before Low eq_refl Hi Buf Off Gp Pp Site Alloc)as(End & Frame).
pose proof Gu as(front & _ & _ & Ph & _ & _ & _ & TxFit & _).
unfold Yo in Ph;rewrite(proj1 DirU)in Ph;injection Ph as <-.
assert(Protected:Ycr more records zones buf 64)
by(exact(YVE current parts records zones more records zones buf 64 BufU ltac:(lia)Growth)).
destruct(YhWm start pre last h directory more records zones bs pl rows n bo arr tx log buf v
M(Yad _ _ _ D)ToAlloc LowBs Low Hi Align Buf Gp IndexAt
(Yty mid pre h directory more records zones After DirM)
ltac:(change(Yla(Yl pre)h bs pl rows n bo arr tx log builder more records zones);rewrite After;exact SnapM)
(proj1 Protected)(proj2 Protected)Alloc)as(top & final & Larger & Extend & DirLast & Tables & Idx & AllocWrite).
assert(Kept:forall a,YD5 tx cell pins a ->memory z a=memory u a).
{ intros a Own;change(memory(Yl z)a=memory(Yl u)a);rewrite Exit,<-Entry;change(memory last a=memory getter a).
rewrite(Frame a Own);change(memory(Yl pre)a=memory getter a);rewrite After;exact(Keep a Own). }
assert(Im:I(Yl mid)).
{ apply(ReadI getter mid addr got Get Gg Arg Fit Q Read);now rewrite Entry. }
split;[rewrite Exit;apply(AllocI pre last v A Buf Gp Ip Alloc);now rewrite After|].
exists top,final;split;[lia|split].
+ exact(YbFM hp h segments records zones more records zones final records zones ltac:(lia)
(YbFM hp current segments records zones parts records zones more records zones Earlier SoFar Growth)Extend).
+ split;[change(YaV(Yl z)bs pl rows n bo arr tx log builder);rewrite Exit;exact End|split].
* exact(Yalj last(Yl z)bs pl rows n bo arr tx log builder buf final records zones
ltac:(rewrite FrameId;exact Exit)Idx).
* split;[exact(YaQf u z tx cell pins Pu(proj1(evaluate_invariants _ _ _ _ Do))Kept)|split].
-- exact(Yty last(Yl z)top directory final records zones ltac:(rewrite FrameId;exact Exit)DirLast).
-- split.
++ change(Yla(Yl z)top bs pl rows n bo arr tx log builder final records zones);rewrite Exit;exact Tables.
++ split.
** exact(YVE h more records zones final records zones buf 64 Protected ltac:(lia)Extend).
** split;[intros a Own;exact(eq_trans(Kept a Own)(Previous a Own))|].
intros r Present;apply(YbTk last z bs pl rows n bo arr tx log builder Exit).
apply AllocWrite,(YbTk mid pre bs pl rows n bo arr tx log builder After),ReadWrite.
exact(YbTk u getter bs pl rows n bo arr tx log builder Entry r(Retained r Present)). }
destruct Result as(It0 & top & more & Grow & Progress & Gt & It & Pt & DirT & Tables & Owned & Kept & Retains).
split;[exact It0|exists top,more];split;[exact Grow|split;[exact Progress|split;[exact Gt|split;[exact It|split;[|exact(conj Tables(conj Kept Retains))]]]]].
exact(Yty(Yl t)t top directory more records zones(eq_sym(FrameId t))DirT).
Qed.

Theorem Yjcu input ctxt s0 k s t bs pl rows n bo arr tx log buf nib cell pins lower rv
hp directory segments records zones floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
reached QG.entry_call start index_body s ->
FLOOKUP(globals s)Ybz=Some(ValWord buf) ->FLOOKUP(globals s)YaD=Some(ValWord nib) ->
w2n nib+64<=w2n cell ->w2n YF<=w2n cell ->w2n cell+8<=w2n bs ->
w2n bs+80<=w2n buf ->aligned 3 buf ->w2n buf+64<=w2n tx ->YZ2 pins ->
YaV s bs pl rows n bo arr tx log builder ->YvD s tx pins ->
Yp3 s bs pl rows n bo arr tx log builder buf segments records zones ->
YcF s hp directory segments records zones ->
Yla s hp bs pl rows n bo arr tx log builder segments records zones ->
Ycr segments records zones buf 64 ->
Yvr directory records zones floor ->w2n nib+64<=floor ->w2n YF<=floor ->
YcTU s bs pl rows n bo arr tx log builder ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(index_body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
exists top more,w2n hp<=w2n top /\YoA hp segments records zones more records zones /\
YaV t bs pl rows n bo arr tx log builder /\
Yp3 t bs pl rows n bo arr tx log builder buf more records zones /\
YcF t top directory more records zones /\
Yla t top bs pl rows n bo arr tx log builder more records zones /\
(forall a,YD5 tx cell pins a ->memory t a=memory s a) /\YJ8 s t bs pl rows n bo arr tx log builder.
Proof.
intros D start builder Root KB Nib NL Floor Before Low Align Hi Off G Pin Index Dir Snap BufOwned FloorHeap NibHeap SpongeHeap Source U P Run Cut.
exact(proj2(Ycpv input ctxt s0 k s t bs pl rows n bo arr tx log buf nib cell pins lower rv hp directory segments records zones floor(fun _=>True)D Root KB Nib NL Floor Before Low Align Hi Off G Pin Index Dir Snap BufOwned FloorHeap NibHeap SpongeHeap Source U P Run Cut I ltac:(intros;exact I)ltac:(intros;exact I)ltac:(intros;exact I))).
Qed.

Theorem Ygaw input ctxt s0 k s t bs pl rows n bo arr tx log buf nib cell pins lower rv
hp directory segments records zones floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
reached QG.entry_call start index_body s ->
FLOOKUP(globals s)Ybz=Some(ValWord buf) ->FLOOKUP(globals s)YaD=Some(ValWord nib) ->
w2n nib+64<=w2n cell ->w2n YF<=w2n cell ->w2n cell+8<=w2n bs ->
w2n bs+80<=w2n buf ->aligned 3 buf ->w2n buf+64<=w2n tx ->map fst pins=[24;32;48] ->
YaV s bs pl rows n bo arr tx log builder ->YvD s tx pins ->
Yp3 s bs pl rows n bo arr tx log builder buf segments records zones ->
YcF s hp directory segments records zones ->
Yla s hp bs pl rows n bo arr tx log builder segments records zones ->
Ycr segments records zones buf 64 ->
Yvr directory records zones floor ->w2n nib+64<=floor ->w2n YF<=floor ->
YcTU s bs pl rows n bo arr tx log builder ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(index_body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
exists top more,w2n hp<=w2n top /\YoA hp segments records zones more records zones /\
YaV t bs pl rows n bo arr tx log builder /\
Yp3 t bs pl rows n bo arr tx log builder buf more records zones /\
YcF t top directory more records zones /\
Yla t top bs pl rows n bo arr tx log builder more records zones /\
(forall a,YD5 tx cell pins a ->memory t a=memory s a) /\YJ8 s t bs pl rows n bo arr tx log builder.
Proof.
intros D start builder Root KB Nib NL Floor Before Low Align Hi Off.
exact(Yjcu input ctxt s0 k s t bs pl rows n bo arr tx log buf nib cell pins lower rv hp directory segments records zones floor D Root KB Nib NL Floor Before Low Align Hi(Ya1n pins Off)).
Qed.
End Qbwi.

Module Q0A.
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
Import QRt.
Open Scope N_scope.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Import QbT QfS Qii QdV QCp.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QIu Qrx QlY QLU.
Import SourceSemantics.
Import QYa Qnn QUa QYh Qip Qcp QfN QfW Qai Qan Qcs Qaj QaW.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Import Qau QYF QYi Qvd QKs Qcp.
Import QXm Q0q QTb QWb QV9 QWJ QiO QhV Qew QdF QbJ Qcg QiW QCp Qai Qah Qth Qag Qba.
Import QhO QbtT QTc QF3 Qas.
Import alignment.
Import Qbwi QhA Qc4 QeU Qd2 QdU QgC.
Import QSj.
Theorem YbLv input ctxt s0 k body en fin w pl rows n bo arr idx buf cell pins nib lower b x u z val hp directory segments records zones floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_withdrawals)body ->
reached(Yh guestFn_process_withdrawals)body Ybk en ->
withdrawal_tables en bo arr idx w ->FLOOKUP(globals en)Ybz=Some(ValWord buf) ->
w2n arr+128<=w2n buf ->aligned 3 buf ->w2n buf+64<=w2n(w_ts w) ->
w2n YF<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->
FLOOKUP(globals en)YaD=Some(ValWord nib) ->w2n nib+64<=w2n cell ->map fst pins=[24;32;48] ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Ybk,en)=(None,fin) ->lower<=clock fin ->
reached Ybk en YbG b ->
reached YbG b Ydw x ->reached Ydw x index_body u ->
(forall aw,Ya x(strlit "aw")aw ->Yj x(w_ts w)16=Word aw) ->evaluate(index_body,u)=(Some(panSem.Return val),z) ->
YaV u(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) ->YvD u(w_ts w)pins ->
Yp3 u(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)buf segments records zones ->
YcF u hp directory segments records zones ->
Yla u hp(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)segments records zones ->
Ycr segments records zones buf 64 ->
Yvr directory records zones floor ->w2n nib+64<=floor ->w2n YF<=floor ->
exists top more,w2n hp<=w2n top /\YoA hp segments records zones more records zones /\
YaV z(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) /\
Yp3 z(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)buf more records zones /\
YcF z top directory more records zones /\
Yla z top(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)more records zones /\
(forall a,YD5(w_ts w)cell pins a ->memory z a=memory u a) /\
YJ8 u z(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf).
Proof.
intros D start Root At W KB Arr Align Hi Floor Before Nib NL Off U P Merge Cut B It Visit Aw Run G Pin Index Dir Snap Owned HeapFloor NibFloor SpongeFloor.
pose proof(Yn _ _ _ _ _ _ It Visit)as Site.
pose proof(Yn _ _ _ _ _ _ B Site)as Hit;pose proof(Yn _ _ _ _ _ _ At Hit)as Full.
assert(Cs:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YN _ _ Cs _ _ Root)as Ce;pose proof(YN _ _ Ce _ _ At)as Cm.
assert(Key:FLOOKUP(globals u)Ybz=Some(ValWord buf)).
{ rewrite(YaeQ body u _ Ce Full),<-(YaeQ body en _ Ce At);exact KB. }
assert(Ni:FLOOKUP(globals u)YaD=Some(ValWord nib)).
{ rewrite(proj2(Yam _ _(proj1 nibble_key_checked)_ _ _ _ Cm(eq_refl:keeps_key YaD YsQ Ybk=true)Hit));exact Nib. }
destruct(Y62 en bo arr idx w W(YMi input ctxt s0 k body _ en D Root At))as(Id & First & Last).
destruct W as(frontier & aa & dd & ee & _ & _ & _ & _ & _ & _ & _ & _ & _ & KeyEnd & LogEnd & OutEnd & _).
rewrite <-Id in First.
refine(Ygaw input ctxt s0 k u z(w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf nib cell pins lower val
hp directory segments records zones floor D(Yn _ _ _ _ _ _ Root Full)Key Ni NL Floor Before ltac:(lia)Align Hi Off G Pin
Index Dir Snap Owned HeapFloor NibFloor SpongeFloor _ U P Run _).
- intros pre HH;pose proof G as(h & xs & ys & _ & _ & _ & _ & Fit & _).
assert(M:mapped start)by(split;[exact Cs|exact(YQ guestAst _ s0 D)]).
exact(Yb1Q start x u pre(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)buf M(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ B It)))Visit Aw Key eq_refl Hi ltac:(pose proof(w2n_lt h);lia)HH).
-
pose proof(YaN _ _ _ _ Hit)as T;rewrite Merge,Run in T;cbn[snd]in T;lia.
Qed.
End Q0A.

Module Qchs.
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
Import QRt.
Open Scope N_scope.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Import QbT QfS Qii QdV QCp.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QaD7 QIu Qlw Qdp Qazi.
Local Abbreviation item_body:=(Yh guestFn_htab_item).
Import Q3o QRt.
Import Qac Qcb.
Lemma YjjR {F}(x item finish:state 64 F)hp row ordinal addr value:
Yay x hp row ->Yas row=20 ->Yl item=Yl x ->
Ya item(strlit "t")(Yv row) ->Ya item(strlit "ordinal")ordinal ->
evaluate(item_body,item)=(Some(panSem.Return(panSem.RStruct[ValWord(n2w 1);ValWord addr;value])),finish) ->
w2n addr+20<=dimword 64 /\forall a,Yct addr 20 a ->exists b len,YV row b len /\YA b len a.
Proof.
intros R Width Entry T I Run.
assert(Dom:memaddrs item=memaddrs x)by(change(memaddrs(Yl item)=memaddrs(Yl x));now rewrite Entry).
pose proof(YcR0 x hp row R item Dom ltac:(intros b len a Seg Cell;change(memory(Yl item)a=memory(Yl x)a);now rewrite Entry))as Classified.
destruct(Ycib item finish(Yv row)ordinal _ _ T I Classified Run)as[Bad|(key & v & Match & Fit & Words)];[discriminate Bad|].
injection Match as A V;subst key;rewrite Width in Fit,Words;exact(conj Fit Words).
Qed.
Lemma YjnC {F}(s:state 64 F)hp bs pl rows n bo arr tx log builder old fresh row key:
List.Forall2(YaP s bs)(block_rows++[YaC])old ->
List.Forall2(YaP s tx)tx_rows fresh ->
YdC s hp(Yda(Ybp bs pl rows n log bo arr builder tx)tx)(old++fresh) ->
List.In row fresh ->
(forall a,Yct key 20 a ->exists b len,YV row b len /\YA b len a) ->
YvI s bs pl rows n bo arr tx log builder key 20.
Proof.
intros B T G Member Cover h xs ys X Y All a Q.
destruct(Ypk s hp h bs tx _ _ old fresh xs ys _ _ B T G X Y All)as(<- & <-).
destruct(Cover a Q)as(b & len & Seg & Cell);exists row,b,len;auto.
Qed.
End Qchs.

Module Qb2C.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf.

Import Qax.
Section Gate.
Context(gate mark:prog 64->bool) (allowed:funname->bool).

Fixpoint excludes_before_gate p:=
if gate p then true else
negb(mark p) &&
match p with
| Seq x y | If _ x y => excludes_before_gate x && excludes_before_gate y
| While _ x | Dec _ _ _ x => excludes_before_gate x
| DecCall _ _ f _ x => allowed f && excludes_before_gate x
| Call(Some(_,Some(_,(_,x))))f _ => allowed f && excludes_before_gate x
| Call _ f _ => allowed f
| _ => true
end.

Lemma YfEK p:
excludes_site mark allowed p=true ->excludes_before_gate p=true.
Proof.
revert p;fix IH 1;intro p;destruct p;
cbn[excludes_site excludes_before_gate];destruct(gate _)eqn:G;try reflexivity;
intros Check;try exact Check;
repeat match goal with
| H:(_ && _)%bool=true |- _=>apply andb_true_iff in H as[? ?]
end;
repeat(apply andb_true_iff;split);try assumption;try(now apply IH).
match goal with k:option _ |- _=>destruct k as[[dst[[tag[key body]]|]]|]end;
try assumption;repeat match goal with
| H:(_ && _)%bool=true |- _=>apply andb_true_iff in H as[? ?]
end;
repeat(apply andb_true_iff;split);try assumption;apply IH;assumption.
Qed.

Hypothesis closed:forallb(YaE mark allowed)(functions guestAst)=true.
Lemma YiFc {F} p(s:state 64 F)q u:
code s=Yi ->child_run p s q u ->gate p=false ->excludes_before_gate p=true ->
excludes_before_gate q=true.
Proof.
intros C Step;destruct Step;cbn[excludes_before_gate];intros Before;rewrite Before;intros Q;
try exact Q;apply andb_true_iff in Q as[_ Q];try exact Q.
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;destruct(negb _);tauto.
- apply YfEK;eapply Yeh;[exact closed|exact C|eassumption|].
destruct kind as[[dst[[tag[k h]]|]]|];try exact Q;apply andb_true_iff in Q;tauto.
- apply YfEK;eapply Yeh;[exact closed|exact C|eassumption|];apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;tauto.
Qed.

Theorem YeWo {F} root(start:state 64 F)q u:
code start=Yi ->excludes_before_gate root=true ->
reached root start q u ->mark q=true ->
exists p s,gate p=true /\reached root start p s /\reached p s q u.
Proof.
intros C Root Run M;assert(Path:excludes_before_gate q=true \/exists p s,gate p=true /\reached root start p s /\reached p s q u).
{ clear M;induction Run as[|p s x y Visit IH Edge];[left;exact Root|].
destruct IH as[Old|(pc & st & G & A & B)].
- destruct(gate p)eqn:G.
+ right;exists p,s;repeat split;try assumption;exact(reached_child _ _ _ _ _ _(reached_root _ _)Edge).
+ left;exact(YiFc p s x y(YN _ _ C _ _ Visit)Edge G Old).
- right;exists pc,st;exact(conj G(conj A(reached_child _ _ _ _ _ _ B Edge))). }
destruct Path as[Check|Path];[|exact Path].
destruct(gate q)eqn:G.
- exists q,u;exact(conj G(conj Run(reached_root _ _))).
- destruct q;cbn[excludes_before_gate]in Check;rewrite G,M in Check;discriminate Check.
Qed.
End Gate.
End Qb2C.

Module QdoE.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qac QfI Qag Qcv QJ QT QN.
Open Scope N_scope.
Import Qaf.
Import Qfo.
Import Ast.
Import Qei Qax.
Import string.
Import QagD Qls QdF.
Import Qh3 Qao Qch QDf QU.
Import QLZ QaZ QbB QG.
Local Abbreviation item_body := (Yh guestFn_htab_item).
Import Qag8 QhO Qcg Qaad.
Import extra.
Import list.
Import asm.
Import QaKd QbW5 Qazi QbD Qaa.
Import Qb2C QDf QTc QaU Qdc Qdy QaLJ.
Definition Yba4(p:prog 64):=
match p with
| panLang.Call _ f(Var Local k::_)=>bool_decide(k=strlit "addr") &&
existsb(fun g=>bool_decide(f=g))(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"])
| _=>false
end.
Definition Yjjo:=Eval vm_compute in call_closure 5000[] [strlit "htab_item"].
Definition YeCc f:=existsb(fun k=>bool_decide(k=f))Yjjo.
Example account_scan_vector_gate:
forallb(YaE Yba4 YeCc)(functions guestAst)=true /\
excludes_before_gate Yb01 Yba4 YeCc Ydw=true.
Proof. vm_compute;split;reflexivity. Qed.

Definition Yk2P:=Eval vm_compute in call_closure 5000[]
(map strlit["idx_start_account";"u256_eq";"memeq";"get_code";"add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]).
Definition Ye47 f:=existsb(fun k=>bool_decide(k=f))Yk2P.
Example account_scan_vector_addr:
forallb(YaE Yba4 Ye47)(functions guestAst)=true /\
local_path_check(strlit "addr")Ye47 Ybkz=true.
Proof. vm_compute;split;reflexivity. Qed.

Lemma Yhvl {F}(initial x st:state 64 F)p:
code initial=Yi ->reached QG.entry_call initial Ydw x ->
reached Ydw x p st ->Yb01 p=true ->p=Ybkz.
Proof.
intros C Start Visit Mark;assert(A:invokes_name(strlit "idx_start_account")p=true).
{ destruct p;cbn[Yb01]in Mark;try discriminate Mark.
apply bool_decide_spec in Mark;subst;reflexivity. }
assert(In:List.In p(YWL(strlit "idx_start_account"))).
{ unfold YWL.
exact(Yc9(invokes_name(strlit "idx_start_account"))QG.entry_call initial st p C
(Yn _ _ _ _ _ _ Start Visit)A). }
destruct account_index_caller_checked as(_ & Only & _).
rewrite Only in In;destruct In as[<-|[]];reflexivity.
Qed.
Theorem Yhvm {F}(initial x st:state 64 F)p addr:
code initial=Yi ->reached QG.entry_call initial Ydw x ->
reached Ydw x p st ->Yba4 p=true ->Ya st(strlit "addr")addr ->
exists en finish aw i value,
Ya x(strlit "aw")aw /\Ya en(strlit "t")aw /\Ya en(strlit "ordinal")i /\
evaluate(item_body,en)=(Some(panSem.Return(panSem.RStruct[ValWord(n2w 1);ValWord addr;value])),finish) /\
Yl en=Yl x.
Proof.
intros C Start Visit Mark Key;pose proof(YN _ _ C _ _ Start)as Cx.
destruct(YeWo Yb01 Yba4 YeCc(proj1 account_scan_vector_gate)Ydw x p st
Cx(proj2 account_scan_vector_gate)Visit Mark)as(pc & ix & G & A & B).
pose proof(Yhvl initial x ix pc C Start A G)as ->.
assert(K:Ya ix(strlit "addr")addr).
{ unfold Ya in *.
rewrite(YaAe Yba4 Ye47(strlit "addr")Ybkz ix
(proj1 account_scan_vector_addr)(YN _ _ Cx _ _ A)(proj2 account_scan_vector_addr)p st B Mark)in Key;exact Key. }
destruct(YdVx Ydw initial x ix addr iteration_index_scope C Start A K)
as(x' & en & finish & aw & i & value & Back & Aw & T & I & Item & Origin & _).
pose proof(YdBF x x' Cx Back)as ->;exists en,finish,aw,i,value;auto.
Qed.
End QdoE.

Module QNs.
Import Base.
Import words.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qac QfI Qag Qcv QJ QT QN.
Open Scope N_scope.
Import Qaf.
Import Qfo.
Import Ast.
Import Qei Qax.
Import string.
Import QagD Qls QdF.
Import Qh3 Qao Qch QDf QU.
Import QLZ QaZ QbB QG.
Local Abbreviation item_body := (Yh guestFn_htab_item).
Import Qag8 QhO Qcg Qaad.
Import extra.
Import list.
Import asm.
Import QaKd QbW5 Qazi QbD Qaa.
Import Qb2C QDf QTc QaU Qdc Qdy QaLJ.
Import QdoE QcXa Qaqp.
Definition Ysj: list(funname*prog 64):=
[(strlit "add_balance_change",Yh guestFn_add_balance_change);
(strlit "add_nonce_change",Yh guestFn_add_nonce_change);
(strlit "add_code_change",Yh guestFn_add_code_change);
(strlit "bal_remove_change",Yh guestFn_bal_remove_change)].

Definition Yg2i f body:=
YbSg f body &&
excludes_site(YhI(Ybrc body)(fun _=>false))(fun _=>true)Ydw &&
negb(Ybrc body Ydw) &&
forallb Yba4(YWL f).
Example scan_vector_origins:
forallb(fun item=>Yg2i(fst item)(snd item))Ysj=true.
Proof. vm_compute;reflexivity. Qed.

Lemma YhvF f(vs:list(panSem.v 64))body ls rt arg:
List.In(f,body)Ysj ->
lookup_code Yi f(arg::vs)=Some(body,(ls,rt)) ->
FLOOKUP ls(strlit "addr")=Some arg.
Proof.
intros Choices Look.
unfold Ysj in Choices;cbn[List.In]in Choices.
destruct Choices as[E|[E|[E|[E|[]]]]];inversion E;subst f body;clear E;
unfold lookup_code in Look.
all:match goal with H:context[FLOOKUP Yi ?f] |- _=>
let value:=eval vm_compute in(FLOOKUP Yi f)in
let Decl:=fresh in assert(Decl:FLOOKUP Yi f=value)by(vm_compute;reflexivity);
rewrite Decl in Look end.
all:unfold lookup_code in Look;
try(destruct(_ && _)%bool in Look;[|discriminate Look]);inversion Look;subst ls.
all:rewrite FLOOKUP_FUPDATE_LIST;destruct vs as[|a[|b[|c[|d rest]]]];reflexivity.
Qed.

Local Opaque guestAst Yi Ydw QG.entry_call.
Lemma YhvE {F}(caller:state 64 F)site f args body ls rt(vals:list(panSem.v 64))addr:
Yba4 site=true ->YJ site f args ->List.In(f,body)Ysj ->
extra.OPT_MMAP(eval caller)args=Some vals ->lookup_code Yi f vals=Some(body,(ls,rt)) ->
FLOOKUP ls(strlit "addr")=Some(ValWord addr) ->Ya caller(strlit "addr")addr.
Proof.
intros Sites Here Target A Look Key.
destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[<- <-];cbn[Yba4]in Sites;try discriminate Sites.
lazymatch type of A with
| extra.OPT_MMAP _ ?es=_=>destruct es as[|first rest];[discriminate Sites|]
end.
destruct first;cbn[Yba4]in Sites;try discriminate Sites.
match goal with kind:varkind|-_=>destruct kind;cbn in Sites;try discriminate Sites end.
apply andb_true_iff in Sites as[VarName _];apply bool_decide_spec in VarName;subst.
cbn[extra.OPT_MMAP eval]in A.
destruct(FLOOKUP(locals caller)(strlit "addr"))as[v|]eqn:Binding in A;[|discriminate A].
destruct(extra.OPT_MMAP(eval caller)rest)as[tail|]in A;[|discriminate A];injection A as <-.
rewrite(YhvF _ _ _ _ _ _ Target Look)in Key;injection Key as ->;exact Binding.
Qed.
Theorem Yfmq {F}(initial x u:state 64 F)f body addr:
code initial=Yi ->reached QG.entry_call initial Ydw x ->
List.In(f,body)Ysj ->reached Ydw x body u ->Ya u(strlit "addr")addr ->
exists en finish aw i value,
Ya x(strlit "aw")aw /\Ya en(strlit "t")aw /\Ya en(strlit "ordinal")i /\
evaluate(item_body,en)=(Some(panSem.Return(panSem.RStruct[ValWord(n2w 1);ValWord addr;value])),finish) /\
Yl en=Yl x.
Proof.
intros C Start Target At Key.
pose proof scan_vector_origins as Checked;rewrite forallb_forall in Checked;specialize(Checked(f,body)Target).
cbn[fst snd]in Checked;unfold Yg2i,YbSg in Checked;repeat rewrite Bool.andb_true_iff in Checked.
destruct Checked as(((Origin & Scope) & Off) & Sites).
destruct Origin as((((D & Parents) & _) & _) & Head).
apply negb_true_iff in Off.
pose proof(YN _ _ C _ _ Start)as Cx.
destruct(Ygb(Ybrc body)(fun _=>false)(fun g=>bool_decide(g=f))D Parents Ydw x u body Cx Scope Off At Head)
as(site & caller & Visit & _ & [Bad|(fn & args & ls & rt & Name & Here & (vals & A & Look & Tick) & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
rewrite(YN _ _ Cx _ _ Visit)in Look.
assert(Mark:invokes_name f site=true).
{ destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];cbn[invokes_name];apply bool_decide_spec;reflexivity. }
assert(In:List.In site(YWL f)).
{ unfold YWL;exact(Yc9(invokes_name f)QG.entry_call initial caller site C
(Yn _ _ _ _ _ _ Start Visit)Mark). }
rewrite forallb_forall in Sites;specialize(Sites site In).
assert(W:Ya caller(strlit "addr")addr)
by(exact(YhvE caller site f args body ls rt vals addr Sites Here Target A Look Key)).
exact(Yhvm initial x caller site addr C Start Visit Sites W).
Qed.

Import QYi QbX QIu QY.
End QNs.

Module Q0B.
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
Import QRt.
Open Scope N_scope.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Import QbT QfS Qii QdV QCp.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QaD7 QIu Qlw Qdp Qazi.
Local Abbreviation item_body:=(Yh guestFn_htab_item).
Import Q3o QRt.
Import Qac Qcb.
Import Qchs QNs QhO.
Theorem YaSW {F}(initial x u:state 64 F)f body addr bs pl rows n bo arr tx log builder:
code initial=Yi ->reached QG.entry_call initial Ydw x ->
List.In(f,body)Ysj ->reached Ydw x body u ->Ya u(strlit "addr")addr ->
(forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->
YaV x bs pl rows n bo arr tx log builder ->
(forall h before after r,
List.Forall2(YaP x bs)(block_rows++[YaC])before ->
List.Forall2(YaP x tx)tx_rows after ->
YdC x h(Yda(Ybp bs pl rows n log bo arr builder tx)tx)(before++after) ->
List.In r after ->Yj x tx 16=Word(Yv r) ->Yas r=20 ->
exists hp old fresh,List.Forall2(YaP u bs)(block_rows++[YaC])old /\
List.Forall2(YaP u tx)tx_rows fresh /\
YdC u hp(Yda(Ybp bs pl rows n log bo arr builder tx)tx)(old++fresh) /\List.In r fresh) ->
w2n addr+20<=dimword 64 /\YvI u bs pl rows n bo arr tx log builder addr 20.
Proof.
intros C Start Target At Key Captured Group Retained.
destruct(Yfmq initial x u f body addr C Start Target At Key)
as(en & finish & aw & i & value & Aw & Table & Ordinal & Item & Origin).
destruct Group as(hp & old & fresh & Ptr & Align & High & BlockFit & TxFit & Bs & Ts & Bl & Tx & Unique & Groups & Bounds).
set(spec:=Build_record_table 16 20 24 32).
assert(Spec:List.In spec tx_rows)by(right;left;reflexivity).
destruct(Ybg x tx tx_rows fresh spec Tx Spec)as(pre & r & post & Cut & ((_ & Slot) & Size & _)).
change(Yj x tx 16=Word(Yv r))in Slot;change(Yas r=20)in Size.
assert(Name:aw=Yv r)by(pose proof(Captured aw Aw)as Eq;rewrite Slot in Eq;congruence).
assert(InFresh:List.In r fresh)by(rewrite Cut;apply in_or_app;right;left;reflexivity).
assert(In:List.In r(old++fresh))by(apply in_or_app;right;exact InFresh).
destruct(YjjR x en finish hp r i addr value(proj1(proj1 Groups r In))Size Origin
ltac:(now rewrite <-Name)Ordinal Item)as(Fit & Words).
destruct(Retained hp old fresh r Bl Tx Groups InFresh Slot Size)as(top & os & fs & B & Y & All & Member).
split;[exact Fit|exact(YjnC u top bs pl rows n bo arr tx log builder os fs r addr B Y All Member Words)].
Qed.
End Q0B.

Module Qem.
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
Import QRt.
Open Scope N_scope.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Import QbT QfS Qii QdV QCp.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QIu Qrx QlY QLU.
Import SourceSemantics.
Import QYa Qnn QUa QYh Qip Qcp QfN QfW Qai Qan Qcs Qaj QaW.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Import Qau QYF QYi Qvd QKs Qcp.
Import QXm QTb QWb QV9 QWJ QiO QhV Qew QdF QbJ Qcg QiW QCp Qai Qah Qth Qag Qba.
Import QTc QC4 QhO.
Import QJS Q0z QF3 Qas QT3 Qei Q0p QAO QzP QZ2 QKU Q0q.
Import alignment.

Import Qtn QZA Q0A QSj Q0B QNs QbW Qcb QWZ Qaz QjG Qc4 QeU QgC Qd2 QdU QhA Qac.

Definition YPY segments records zones bs tx buf cell:=
Ycr segments records zones bs 80 /\
Ycr segments records zones tx 72 /\
Ycr segments records zones cell 8 /\
Ycr segments records zones buf 64 /\
Ycr segments records zones(YE bs)52.

Lemma Ya1o hp segments records zones more rs zs bs tx buf cell:
YoA hp segments records zones more rs zs ->
w2n bs+80<=w2n hp ->w2n tx+72<=w2n hp ->w2n cell+8<=w2n hp ->
w2n buf+64<=w2n hp ->w2n(YE bs)+52<=w2n hp ->
YPY segments records zones bs tx buf cell ->
YPY more rs zs bs tx buf cell.
Proof.
intros Grow Bs Tx Cell Buf Code(B & T & C & S & K).
unfold YPY in *;repeat first[solve[eapply YVE;eassumption]|apply conj].
Qed.

Definition withdrawal_scan_catalog {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:=
let builder:=BuilderKeyBuffer buf in
exists hp segments records zones,
YcF s hp directory segments records zones /\
Yla s hp bs pl rows n bo arr tx log builder segments records zones /\
Yp3 s bs pl rows n bo arr tx log builder buf segments records zones /\
Yvr directory records zones floor /\floor<=w2n hp /\
YPY segments records zones bs tx buf cell.

Lemma withdrawal_scan_catalog_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:
Yl t=Yl s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros Frame(hp & segments & records & zones & Dir & Snap & Ix & Floor & Bound & Regions).
exists hp,segments,records,zones;split.
- exact(Yty s t hp directory segments records zones Frame Dir).
- split.
+ change(Yla(Yl t)hp bs pl rows n bo arr tx log(BuilderKeyBuffer buf)segments records zones).
rewrite Frame;exact Snap.
+ split;[|exact(conj Floor(conj Bound Regions))].
exact(Yalj s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)buf segments records zones Frame Ix).
Qed.
End Qem.

Module Qjj.
Import Base Classical.
Import words.
Import lemmas.
Import panSem.
Import Quo QdJ Qc4 Qx1 Qco QfL Qc9 QfJ Qds Qh6 QaI Qad Qaq QrJ QZ QY QU Qe2 Qxe.

Open Scope N_scope.

Lemma Ydsg {F}(s:state 64 F)hp tab segments records:
Ym3 s hp tab 20 24 segments(fun _ p=>records p) ->
exists keys nodes order pos cap,
YdP s tab keys nodes order pos 20 24 cap /\
w2n order+(cap+1)*8<=w2n hp /\2<=cap /\
Yj s tab 80=Word(n2w cap) /\Yvl segments tab 24 keys nodes order cap.
Proof.
intros[Empty|(Full & Rows)].
- destruct Empty as(ks & ns & ord & half & Layout & Head & _ & Min & _ & _ & _ & End & Sep).
exists ks,ns,ord,(n2w 0),(2*half).
split;[exact Layout|split;[exact End|split;[lia|split;[|exact Sep]]]].
exact(proj2(Head 80 _ ltac:(auto))).
- destruct Full as(ks & ns & ord & half & pos & next & Sep & ((Layout & Head) & _) & _ & _ & Min & _ & _ & _ & End).
exists ks,ns,ord,pos,(2*half).
split;[exact Layout|split;[exact End|split;[lia|split;[|exact Sep]]]].
exact(proj2(Head 80 _ ltac:(auto))).
Qed.

Theorem YvN {F}(s t:state 64 F)hp top tab segments more records zones:
YcF s hp tab segments records zones ->
(forall b len,Yea s hp tab segments records zones b len ->
forall a,YA b len a ->memory t a=memory s a) ->
forall b len,Yea t top tab more records zones b len ->
Yea s hp tab segments records zones b len.
Proof.
intros Dir Keep b len[Table|[Record|(ad & kind & R & Slot & ->)]];[left|right;now left|right;right].
- pose proof Dir as(_ & _ & _ & _ & Index & _).
destruct(Ydsg s hp tab segments records Index)
as(ks & ns & ord & pos & cap & Layout & End & Min & Cap & Sep).
assert(HeadPiece:Yea s hp tab segments records zones tab 88).
{ left;exists ks,ns,ord,pos,cap;exact(conj Layout(conj End(conj Min(conj Cap(conj Sep(or_introl(conj eq_refl eq_refl))))))). }
assert(Header:forall off,off<=80 ->Yj t tab off=Yj s tab off).
{ intros off Off;unfold Yj;apply(Keep tab 88 HeadPiece);unfold YA.
pose proof(YmL s hp tab segments records zones Dir tab 88 HeadPiece)as(_ & _ & Fit).
rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct Table as(ks' & ns' & ord' & pos' & cap' & Layout' & End' & _ & Cap' & _ & Piece).
pose proof Layout as(_ & _ & _ & _ & _ & _ & _ & (_ & Keys) & (_ & Nodes) & _ & (_ & Order)).
destruct Layout' as(_ & _ & _ & _ & _ & _ & _ & (_ & Keys') & (_ & Nodes') & _ & (_ & Order')).
rewrite(Header 32)in Keys' by lia.
rewrite(Header 40)in Nodes' by lia.
rewrite(Header 48)in Order' by lia.
rewrite(Header 80)in Cap' by lia.
rewrite Keys in Keys';injection Keys' as <-.
rewrite Nodes in Nodes';injection Nodes' as <-.
rewrite Order in Order';injection Order' as <-.
rewrite Cap in Cap';injection Cap' as CapEq.
assert(CapFit:cap<dimword 64)by(pose proof(w2n_lt hp);lia).
assert(CapFit':cap'<dimword 64)by(pose proof(w2n_lt top);lia).
rewrite !N.mod_small in CapEq by lia;subst cap'.
exists ks,ns,ord,pos,cap;exact(conj Layout(conj End(conj Min(conj Cap(conj Sep Piece))))).
- exists ad,kind;split;[exact R|split;[|reflexivity]].
assert(Piece:Yea s hp tab segments records zones ad 40)by(right;left;auto).
unfold Yj in *;rewrite <-(Keep ad 40 Piece(ad+n2w(Yvm kind))%w).
+ exact Slot.
+ assert(Off:Yvm kind<=32)by(destruct kind;cbn;lia).
pose proof(YmL s hp tab segments records zones Dir ad 40 Piece)as(_ & _ & Fit).
unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qjj.

Module QlH.
Import Base Classical.
Import words.
Import finite_map.
Import panSem.
Import Qjj QdJ Qc4 Qar Qaq Qa4 QbM QbW Qcb.

Open Scope N_scope.

Definition Y2S {F}(s:state 64 F)hp directory segments records zones ceiling :=
(forall b len,Yea s hp directory segments records zones b len ->w2n b+len<=ceiling) /\
(forall item,FLOOKUP(globals s)(Yae false)=Some(ValWord(Yv item)) ->
Yay s hp item ->forall b len,YV item b len ->w2n b+len<=ceiling).

Lemma Yafo {F}(s:state 64 F)hp directory segments records zones ceiling:
YcF s hp directory segments records zones ->w2n hp<=ceiling ->
Y2S s hp directory segments records zones ceiling.
Proof.
intros Dir Bound;split.
- intros b len Piece;pose proof(YmL s hp directory segments records zones Dir b len Piece)as(_ & _ & End);lia.
- intros item _(Floor & Width & Stride & Contents)b len Piece.
pose proof(YgU _ _ _ _ _ _ Contents Floor Stride b len Piece)as(_ & _ & End);lia.
Qed.

Lemma Yacm {F}(s t:state 64 F)hp top directory segments more records zones ceiling index:
YcF s hp directory segments records zones ->
Y2S s hp directory segments records zones ceiling ->
(forall b len,Yea s hp directory segments records zones b len ->
forall a,YA b len a ->memory t a=memory s a) ->
FLOOKUP(globals s)(Yae false)=Some(ValWord(Yv index)) ->
FLOOKUP(globals t)(Yae false)=FLOOKUP(globals s)(Yae false) ->
Yay s hp index ->Yay t top index ->
Y2S t top directory more records zones ceiling.
Proof.
intros Dir(Directory & Index)Keep Global Same Old New;split.
- intros b len Piece;apply Directory.
exact(YvN s t hp top directory segments more records zones Dir Keep b len Piece).
- intros item Name Ready b len Piece.
assert(At:Yv item=Yv index).
{ rewrite Same,Global in Name;now injection Name. }
pose proof(Ya6 t top top item index
(YaO t top item Ready)(YaO t top index New)At)as ->.
exact(Index index Global Old b len Piece).
Qed.
End QlH.

Module Qsw.
Import Base Classical.
Import words.
Import panSem.
Import QlH Qem QeU QdU Qc4 QhA Qas Qad Qac QjG QWZ.

Open Scope N_scope.

Definition YfN {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor ceiling:=
let builder:=BuilderKeyBuffer buf in
exists hp segments records zones,
YcF s hp directory segments records zones /\
Yla s hp bs pl rows n bo arr tx log builder segments records zones /\
Yp3 s bs pl rows n bo arr tx log builder buf segments records zones /\
Yvr directory records zones floor /\floor<=w2n hp /\
YPY segments records zones bs tx buf cell /\
Y2S s hp directory segments records zones ceiling.

Lemma YPX {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor ceiling:
YfN s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros(hp & segments & records & zones & Dir & Snap & Ix & Floor & Bound & Regions & _).
exists hp,segments,records,zones;exact(conj Dir(conj Snap(conj Ix(conj Floor(conj Bound Regions))))).
Qed.

Lemma YcdQ {F}(s:state 64 F)hp bs pl rows n bo arr tx log buf cell directory floor ceiling:
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
Yo s hp ->w2n hp<=ceiling ->
YfN s bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros(h & segments & records & zones & Dir & Snap & Ix & Floor & Bound & Regions)Hp End.
pose proof(proj1 Dir)as H;unfold Yo in H,Hp;rewrite Hp in H;injection H as <-.
exists hp,segments,records,zones.
exact(conj Dir(conj Snap(conj Ix(conj Floor(conj Bound(conj Regions
(Yafo s hp directory segments records zones ceiling Dir End))))))).
Qed.

Lemma Yzl {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor ceiling:
Yl t=Yl s ->
YfN s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
YfN t bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros Same(hp & segments & records & zones & Dir & Snap & Ix & Floor & Bound & Regions & Reads).
exists hp,segments,records,zones;split.
- exact(Yty s t hp directory segments records zones Same Dir).
- split.
+ change(Yla(Yl t)hp bs pl rows n bo arr tx log(BuilderKeyBuffer buf)segments records zones).
now rewrite Same.
+ split.
* exact(Yalj s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)buf segments records zones Same Ix).
* split;[exact Floor|split;[exact Bound|split;[exact Regions|]]].
change(Y2S(Yl t)hp directory segments records zones ceiling).
now rewrite Same.
Qed.
End Qsw.

Module Qv9.
Import Base Classical.
Import words.
Import panSem.
Import QlH Qem QeU QdU Qc4 QhA Qas Qad Qac QjG QWZ.

Open Scope N_scope.

Import finite_map.
Import QbM QjS QjO.
Import Qsw QhA QeU QaG QaR QcP QaT Qa9 QaO Qar Qbx Qad Qae Qb5 Qbn Qaq Qage Qbb QY.
Definition YEc {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor ceiling:Prop:=
let builder:=BuilderKeyBuffer buf in
let regular:=Yda(Ybp bs pl rows n log bo arr builder tx)tx in
exists hp segments records zones old fresh index,
Yo s hp /\YcF s hp directory segments records zones /\
List.Forall2(YaP s bs)(block_rows++[YaC])old /\
List.Forall2(YaP s tx)tx_rows fresh /\
YcS s hp regular(old++fresh) /\
(forall r,List.In r(old++fresh) ->
(List.In r old \/exists i,List.In i[8;24;40;56] /\Yj s tx i=Word(Yv r)) ->Yay s hp r) /\
(forall r,List.In r(old++fresh) ->Ytz segments records zones r) /\
FLOOKUP(globals s)(Yae false)=Some(ValWord(Yv index)) /\
Yas index=28 /\w2n arr+128<=w2n(Yv index) /\Yay s hp index /\
Yat(YLc bs tx(old++fresh))index /\Yat(fun b len=>b=buf /\len=64)index /\
Ytz segments records zones index /\Yvr directory records zones floor /\floor<=w2n hp /\
YPY segments records zones bs tx buf cell /\Y2S s hp directory segments records zones ceiling.
Theorem Ye5D {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor ceiling:
YfN s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
YEc s bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros(hp & segments & records & zones & Dir & (old & fresh & B & T & Group & Sep) & Ix & Floor & Bound & Regions & Reads).
pose proof Dir as(Ptr & _).
destruct(Ix hp old fresh Ptr B T Group)as(index & Name & Width & Order & Ready & Apart & Scratch & SepIndex).
exists hp,segments,records,zones,old,fresh,index.
split;[exact Ptr|split;[exact Dir|split;[exact B|split;[exact T|split;[exact(Y2c s hp _ _ Group)|]]]]].
split;[intros r In _;exact(proj1(proj1 Group r In))|].
exact(conj Sep(conj Name(conj Width(conj Order(conj Ready(conj Apart(conj Scratch(conj SepIndex(conj Floor(conj Bound(conj Regions Reads))))))))))).
Qed.
End Qv9.

Module QmF.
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
Import QbW QaO Qe0.
Lemma Yg8 {F}(s:state 64 F)hp top base specs xs ys:
List.Forall2(YaP s base)specs xs ->List.Forall2(YaP s base)specs ys ->
(forall r,List.In r xs ->Ybb s hp r) ->(forall r,List.In r ys ->Ybb s top r) ->xs=ys.
Proof.
intros X;revert ys;induction X as[|spec r rest xs Bound X IH];intros ys Y Rx Ry;inversion Y;subst;[reflexivity|].
match goal with Other:YaP s base spec ?peer|-_=>
assert(E:r=peer)by(apply(Ya6 s hp top r peer
(Rx r(or_introl eq_refl))
(Ry peer(or_introl eq_refl)));
destruct Bound as((_ & A) & _);destruct Other as((_ & B) & _);congruence);subst peer end.
f_equal;apply IH;[assumption|intros q I;apply Rx;now right|intros q I;apply Ry;now right].
Qed.
Theorem YbxO {F}(s t:state 64 F)bs tx msg fence first hp stop owns packet bytes:
YZ s bs tx msg fence first owns ->Yo s hp ->Yo t stop ->
aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->w2n msg+176<=w2n packet ->
owns packet bytes ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+bytes<=w2n a) ->memory t a=memory s a) ->YZ t bs tx msg fence first owns.
Proof.
intros(h & old & fresh & warm & H & Ah & Hi & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds)Ptr Stop Al Span After Own BG TG Dom Byte Write.
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as <-.
assert(Keep:forall a,YhQ bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).
{ intros a[B|[T|[Msg| (r & b & n & I & Seg & Cell)]]];apply Write;unfold YA in *;try lia;try(left;lia).
- destruct(proj1(proj1 Gr r I))as(Base & Width & Wide & Live).
destruct(Ycu s hp _ _ _ _ Live Base Wide b n Seg)as(_ & _ & End);lia.
- pose proof(proj2(proj1 Gr r I)packet bytes b n Own Seg)as Ext;unfold YS in Ext;destruct Ext;[right|left];lia. }
exists stop,old,fresh,warm.
split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;left;exact V]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yif _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;left;exact V]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;right;left;exact V]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
* split;[|split;[exact Unique|intros b len O;specialize(Bounds b len O);lia]].
apply(Yki s t hp stop _ _ Gr(proj1 Span)Dom Byte);intros r b len a I Seg Word.
apply Keep;right;right;right;exists r,b,len;auto.
Qed.
End QmF.

Module QAh.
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
Definition YxM {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor packet bytes:Prop:=
let builder:=BuilderKeyBuffer buf in
let regular:=Yda(Ybp bs pl rows n log bo arr builder tx)tx in
exists hp segments records zones old fresh index,
Yo s hp /\YcF s hp directory segments records zones /\
List.Forall2(YaP s bs)(block_rows++[YaC])old /\
List.Forall2(YaP s tx)tx_rows fresh /\
YcS s hp regular(old++fresh) /\
(forall r,List.In r(old++fresh) ->
(List.In r old \/exists i,List.In i[8;24;40;56] /\Yj s tx i=Word(Yv r)) ->Yay s hp r) /\
(forall r,List.In r(old++fresh) ->Ytz segments records zones r) /\
FLOOKUP(globals s)(Yae false)=Some(ValWord(Yv index)) /\
Yas index=28 /\w2n arr+128<=w2n(Yv index) /\Yay s hp index /\
Yat(YLc bs tx(old++fresh))index /\Yat(fun b len=>b=buf /\len=64)index /\
Ytz segments records zones index /\Yvr directory records zones floor /\floor<=w2n hp /\
YPY segments records zones bs tx buf cell /\(forall b len,Yea s hp directory segments records zones b len ->YS b len packet bytes) /\
(forall b len,YV index b len ->YS b len packet bytes).
Theorem Yg4A {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor hp top msg fence first owns packet bytes:
mapped s ->YxM s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->
Yo s hp ->Yo t top ->w2n hp<=w2n top ->YZ s bs tx msg fence first owns ->
owns packet bytes ->w2n msg+176<=w2n packet ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(Yae false)=FLOOKUP(globals s)(Yae false) ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+bytes<=w2n a) ->memory t a=memory s a) ->
YxM t bs pl rows n bo arr tx log buf cell dir floor packet bytes.
Proof.
intros M(h & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & DirAway & IndexAway)
Ptr Stop Grow Tables Own Packet Accounts K Dom Byte Write.
unfold Yo in H,Ptr;rewrite Ptr in H;injection H as <-.
set(reg:=Yda(Ybp bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx)in *.
destruct Tables as(hh & os & fs & ws & Hh & Al & Max & Before & TxEnd & Fence & Msg & FF & _ & _ & Bo & Tx & Warm & Gr & ND & Bounds).
change(Yo s hh)in Hh;unfold Yo in Hh;rewrite Ptr in Hh;injection Hh as <-.
assert(Full:forall r,List.In r(os++fs) ->Ybb s hp r /\Yat owns r).
{ intros r I;apply(proj1 Gr);apply in_or_app;now left. }
assert(BoEq:old=os).
{ apply(Yg8 s hp hp bs _ _ _ B Bo);intros r I;[apply(proj1(proj1 Group r(in_or_app _ _ _(or_introl I))))|apply(proj1(Full r(in_or_app _ _ _(or_introl I))))]. }
assert(TxEq:fresh=fs).
{ apply(Yg8 s hp hp tx _ _ _ T Tx);intros r I;[apply(proj1(proj1 Group r(in_or_app _ _ _(or_intror I))))|apply(proj1(Full r(in_or_app _ _ _(or_intror I))))]. }
subst os fs.
assert(RowWords:forall r,List.In r(old++fresh) ->forall b len a,YV r b len ->YA b len a ->memory t a=memory s a).
{ intros r I b len a Seg[L U];destruct(proj1 Group r I)as((Base & W & Wide & Live) & Far).
destruct(Ycu s hp _ _ _ _ Live Base Wide b len Seg)as(_ & _ & End).
pose proof(proj2(Full r I)packet bytes b len Own Seg)as Away;apply Write;[lia|destruct Away;[right|left];lia]. }
assert(Parts:forall b len,Yea s hp dir parts records zones b len ->forall a,YA b len a ->memory t a=memory s a).
{ intros b len Piece a[L U];pose proof Dir as(_ & _ & _ & _ & _ & Cat).
pose proof(Yun s hp dir parts records zones floor Cat Floor b len Piece).
destruct(YmL s hp dir parts records zones Dir b len Piece)as(_ & _ & End);pose proof(DirAway b len Piece)as Far;apply Write;[lia|destruct Far;[left|right];lia]. }
assert(Ix:Yay t top index).
{ destruct Ready as(Base & W & Wide & Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(Yfr s t hp top _ _ _(table_lanes index)_ Live Grow W eq_refl Dom Byte).
intros b len a Seg[L U];pose proof(IndexAway b len Seg)as Far;destruct(Yc1 s hp index b len(conj Base(conj W(conj Wide Live)))Seg);apply Write;[lia|destruct Far;[left|right];lia]. }
pose proof(YoN s t hp top dir parts parts records zones Dir M Dom Byte Stop Grow(or_introl eq_refl)Accounts Parts)as Dt.
exists top,parts,records,zones,old,fresh,index;split;[exact Stop|split;[exact Dt|]].
split.
+ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a[L U];apply Write;[lia|left;lia]]|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(Yif _ _ block_rows_checked _ I)|reflexivity].
+ split.
* apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a[L U];apply Write;[lia|left;lia]]|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
* split;[exact(Yki s t hp top reg _ Group Grow Dom Byte(fun r b len a I=>RowWords r I b len a))|split].
-- intros r I Case;assert(Pre:List.In r old \/exists i,List.In i[8;24;40;56] /\Yj s tx i=Word(Yv r)).
{ destruct Case as[Old|(i & Off & Slot)];[now left|right;exists i;split;[exact Off|]].
unfold Yj in *;rewrite <-Slot;symmetry;apply Write;[idtac|left];destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite w2n_add,w2n_n2w;change(dimword 64)with 18446744073709551616 in *;pose proof(w2n_lt hp);change(dimword 64)with 18446744073709551616 in *;repeat rewrite N.mod_small by lia;lia. }
destruct(Strong r I Pre)as(Base & W & Wide & Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(Yfr s t hp top _ _ _(table_lanes r)_ Live Grow W eq_refl Dom Byte);exact(RowWords r I).
-- split;[exact Sep|split;[now rewrite K|split;[exact Width|split;[exact Start|split;[exact Ix|split;[exact Apart|split;[exact Scratch|split;[exact Safe|split;[exact Floor|split;[lia|split;[exact Regions|]]]]]]]]]]].
split;[intros b len Q;apply DirAway;exact(YvN s t hp top dir parts parts records zones Dir Parts b len Q)|exact IndexAway].
Qed.



Theorem Yk7B {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor hp top msg fence first owns packet bytes:
mapped s ->YxM s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->
Yo s hp ->Yo t top ->w2n hp<=w2n top ->YZ s bs tx msg fence first owns ->
owns packet bytes ->w2n msg+176<=w2n packet ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(Yae false)=FLOOKUP(globals s)(Yae false) ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+bytes<=w2n a) ->memory t a=memory s a) ->
YEc t bs pl rows n bo arr tx log buf cell dir floor(w2n top).
Proof.
intros M C H T Grow Tables Owned After Names Index Dom Byte Write.
destruct(Yg4A s t bs pl rows n bo arr tx log buf cell dir floor hp top msg fence first owns packet bytes
M C H T Grow Tables Owned After Names Index Dom Byte Write)
as(h & parts & records & zones & old & fresh & index & Ptr & Dir & B & Tr & G & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & Gap).
unfold Yo in Ptr,T;rewrite T in Ptr;injection Ptr as <-.
exists top,parts,records,zones,old,fresh,index;do 17(split;[assumption|]).
exact(Yafo t top dir parts records zones(w2n top)Dir(N.le_refl _)).
Qed.

Lemma YhOm {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor ceiling packet bytes:
YEc s bs pl rows n bo arr tx log buf cell dir floor ceiling ->ceiling<=w2n packet ->
YxM s bs pl rows n bo arr tx log buf cell dir floor packet bytes.
Proof.
intros(h & parts & records & zones & old & fresh & index & H & D & B & T & G & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & Reads)L.
exists h,parts,records,zones,old,fresh,index.
do 17(split;[assumption|]).
split;intros b len Piece;left;[pose proof(proj1 Reads b len Piece)|pose proof(proj2 Reads index Name Ready b len Piece)];lia.
Qed.
End QAh.
