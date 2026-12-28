From Candidate Require Import ProofBatch0079 ProofBatch0035 ProofBatch0054 ProofBatch0057 ProofBatch0067 ProofBatch0000 ProofBatch0009 ProofBatch0041 ProofBatch0013 ProofBatch0004 ProofBatch0047 ProofBatch0043 ProofBatch0070 ProofBatch0074 ProofBatch0063 ProofBatch0051 ProofBatch0044 ProofBatch0076 ProofBatch0078 ProofBatch0069 ProofBatch0018 ProofBatch0062 ProofBatch0073 ProofBatch0036 ProofBatch0014 ProofBatch0005 ProofBatch0055 ProofBatch0012 ProofBatch0020 ProofBatch0072 ProofBatch0023 ProofBatch0056 ProofBatch0058 ProofBatch0071 ProofBatch0077 ProofBatch0053 ProofBatch0068 ProofBatch0015 ProofBatch0030 ProofBatch0046 ProofBatch0006 ProofBatch0042 ProofBatch0022 ProofBatch0038 ProofBatch0049 ProofBatch0026 ProofBatch0024 ProofBatch0034 ProofBatch0001 ProofBatch0037 ProofBatch0003 ProofBatch0007 ProofBatch0011 ProofBatch0016 ProofBatch0045 ProofBatch0025 ProofBatch0028 ProofBatch0027 ProofBatch0039 ProofBatch0029 ProofBatch0050 ProofBatch0040 ProofBatch0052 ProofBatch0066 ProofBatch0061 ProofBatch0059 ProofBatch0019 ProofBatch0010 ProofBatch0033 ProofBatch0031 ProofBatch0008 ProofBatch0017 ProofBatch0032 ProofBatch0065 ProofBatch0060 ProofBatch0064 ProofBatch0075.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src Require combin.
From Galette.cakeml.semantics.ffi Require ffi.
From Stdlib Require Lia ZArith.
From Galette.HOL.src.coretypes Require option.
From Stdlib.Sorting Require Permutation.

Module QcFu.
Import Qbb7 QaMV Qa5r Qan.
Import QcK Qcj.
Import Qcb.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qap.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QY.
Import asm.
Import QQ.
Import QbA.
Import Qad.
Import QZ.
Import QaG Qa4 Qar Qaq QY.
Import alignment.
Import QcFt QME Qbm Qcq QmD QdL QaR Qar Qaq Qa9 QaA Qas Qb5 Qbn Qbb QaT QbA QZ Qa4 QY QaO Qap.
Import Parameters.
Import Qcj QcK.
 

Import QaJM QwS Qayq QF9 QlT QiI QlH QdJ QbM QbW Qa2.
 
Theorem YftA {F}(s t:state 64 F)child ret bs pl rows n bo arr tx log buf cell dir msg fence first floor owns:
mapped s ->Ya s(strlit "child")child ->
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
YB7 bs pl rows n bo arr tx log buf cell dir msg fence first floor owns s ->
Ybx s msg ->Yjr s msg 152 ->Yjr s msg 160 ->
Ybf s child msg ->
YG child ->
evaluate(Yh guestFn_rollback_child_access,s)=(Some(panSem.Return ret),t) ->
YB7 bs pl rows n bo arr tx log buf cell dir msg fence first floor owns t /\
Ybx t msg /\Yjr t msg 152 /\Yjr t msg 160 /\
(forall a,w2n a+8<=w2n msg+176 ->memory t a=memory s a) /\
forall b len a,owns b len ->YA b len a ->memory t a=memory s a.
Proof.
intros M Ch Cover(RT & WC & Prot & h & st & H & Nx & Rst & Upper)HO L152 L160(A168 & A176)Fr Run.
assert(C168:Yj s child 168=Yj s msg 152)by(rewrite !Ybo,A168;reflexivity).
assert(C176:Yj s child 176=Yj s msg 160)by(rewrite !Ybo,A176;reflexivity).
pose proof RT as(hp & old & fresh & warm & Hp & Al & Lim & BsTx & TxF & FM & MF & FH & Bs & Ts & Bo & Bf & Bw & G & U & OB).
unfold message_access_rows in Bw.
inversion Bw as[|xA wA lA wl RepA Bw2];subst.
inversion Bw2 as[|xK wK lK wl2 RepK Bw3];subst.
inversion Bw3;subst.
set(members:=(old++fresh)++[wA;wK])in *.
assert(Layout:Yf5 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh[wA;wK]).
{ refine(conj Hp(conj Al(conj Lim(conj BsTx(conj TxF(conj FM(conj MF(conj FH(conj Bs(conj Ts(conj Bo(conj Bf(conj Bw(conj(YaBp s hp _ _ _ Cover G)(conj U(fun b len X=>OB b len(Cover b len X))))))))))))))))). }
assert(IA:List.In wA members)by(apply in_or_app;right;left;reflexivity).
assert(IK:List.In wK members)by(apply in_or_app;right;right;left;reflexivity).
assert(Ne:Yv wA<>Yv wK)by exact(Ygr3 _ _ _ U).
pose proof RepA as((_ & SA0) & _ & _);pose proof RepK as((_ & SK0) & _ & _);cbn[record_offset]in SA0,SK0.

destruct(L152 hp Hp)as(r1 & S1 & T1).
assert(E1:r1=wA).
{ apply(Yctl members);[exact U| |exact IA|].
- exact(YdD4 s bs pl rows n bo arr tx log _ msg fence first hp old fresh[wA;wK]msg 152 176 r1 Layout ltac:(cbn;tauto)S1(proj1 T1)).
- rewrite S1 in SA0;injection SA0 as E;exact E. }
subst r1.
destruct(L160 hp Hp)as(r2 & S2 & T2).
assert(E2:r2=wK).
{ apply(Yctl members);[exact U| |exact IK|].
- exact(YdD4 s bs pl rows n bo arr tx log _ msg fence first hp old fresh[wA;wK]msg 160 176 r2 Layout ltac:(cbn;tauto)S2(proj1 T2)).
- rewrite S2 in SK0;injection SK0 as E;exact E. }
subst r2.
assert(SA:Yj s child 168=Word(Yv wA))by(rewrite C168;exact S1).
assert(SK:Yj s child 176=Word(Yv wK))by(rewrite C176;exact S2).
pose proof(Yf0w s hp wA child Fr(proj1 T1)Lim)as K176.
destruct(YgXS s t child ret hp owns members wA wK M Ch G U IA IK Ne T1 T2 SA SK K176 Run)as(Gt & TAt & TKt & Dt & Bt & Keep & Keys).
pose proof(YgXT s t child ret hp owns members wA wK M Ch G IA IK Ne T1 T2 SA SK K176 Run)as W.
assert(Hpt:Yo t hp)by(unfold Yo in *;rewrite Keys by(cbn;tauto);exact Hp).
assert(Bst:FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs))by(rewrite Keys by(cbn;tauto);exact Bs).
assert(Tst:FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx))by(rewrite Keys by(cbn;tauto);exact Ts).
assert(Ht0:forall hp0,Yo t hp0 ->hp0=hp)by(intros hp0 H0;unfold Yo in *;rewrite Hpt in H0;inversion H0;reflexivity).
assert(Fit80:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Fit72:w2n tx+72<=dimword 64)by(pose proof(w2n_lt fence);lia).
assert(Fit176:w2n msg+176<=dimword 64)by(pose proof(w2n_lt first);lia).
assert(OwnBs:owns bs 80)by(apply Cover;left;left;left;auto).
assert(OwnTx:owns tx 72)by(apply Cover;left;right;auto).
assert(OwnMsg:owns fence(w2n first-w2n fence))by(apply Cover;right;split;reflexivity).
assert(MsgMem:forall off,off+8<=176 ->memory t(msg+n2w off)%w=memory s(msg+n2w off)%w).
{ intros off Le;apply(Keep fence(w2n first-w2n fence));[exact OwnMsg|unfold YA;rewrite Yq by lia;lia]. }
assert(Slot:forall base off len v,owns base len ->w2n base+len<=dimword 64 ->off+8<=len ->Yj s base off=v ->Yj t base off=v).
{ intros base off len v O Fit Le S;unfold Yj in *;rewrite(Keep base len _ O);[exact S|unfold YA;rewrite Yq by lia;lia]. }
assert(Fbs:Yne s t bs 80)by(split;[exact Dt|intros a C;exact(Keep bs 80 a OwnBs C)]).
assert(Ftx:Yne s t tx 72)by(split;[exact Dt|intros a C;exact(Keep tx 72 a OwnTx C)]).
assert(Fmsg:Yne s t msg 176).
{ split;[exact Dt|intros a C;apply(Keep fence(w2n first-w2n fence)a OwnMsg);unfold YA in *;lia]. }
assert(Bot:List.Forall2(YaP t bs)(block_rows++[YaC])old).
{ apply(transfer_table_bindings s t bs _ _ 80 Fit80);[|exact Fbs|exact Bo].
intros row Irow;apply in_app_or in Irow as[Old|[<-|[]]];[exact(Yif _ _ block_rows_checked _ Old)|reflexivity]. }
assert(Bft:List.Forall2(YaP t tx)tx_rows fresh).
{ apply(transfer_table_bindings s t tx _ _ 72 Fit72);[|exact Ftx|exact Bf].
intros row Irow;unfold tx_rows in Irow;cbn[List.In]in Irow;repeat destruct Irow as[<-|Irow];try contradiction;reflexivity || (vm_compute;discriminate). }
assert(Bwt:List.Forall2(YaP t msg)message_access_rows[wA;wK]).
{ apply(transfer_table_bindings s t msg _ _ 176 Fit176);[|exact Fmsg|exact Bw].
intros row Irow;cbn[message_access_rows List.In]in Irow;destruct Irow as[<-|[<-|[]]];cbn;lia. }
assert(RTt:YZ t bs tx msg fence first owns).
{ exists hp,old,fresh,[wA;wK].
exact(conj Hpt(conj Al(conj Lim(conj BsTx(conj TxF(conj FM(conj MF(conj FH(conj Bst(conj Tst(conj Bot(conj Bft(conj Bwt(conj Gt(conj U OB))))))))))))))). }
assert(Other:forall q,List.In q members ->Yv q<>Yv wA ->Yv q<>Yv wK ->
forall b len cell,YV q b len ->YA b len cell ->memory t cell=memory s cell).
{ intros q I NA NK;exact(Yhss _ _ wA wK q W(proj2 G q wA I IA NA)(proj2 G q wK I IK NK)). }
assert(Early:forall a,w2n a+8<=w2n msg+176 ->memory t a=memory s a).
{ pose proof HO as(A & K);unfold Y8 in A,K;unfold Yj in S1,S2;rewrite S1 in A,K;rewrite S2 in K.
change(w2n msg+176<=w2n(Yv wA))in A.
change(w2n(Yv wA)+88<=w2n(Yv wK))in K.
intros a End;apply W;intros[(b & len & Seg & C)|(b & len & Seg & C)];unfold YA in C.
- pose proof(YqX s hp wA b len(proj1 T1)Seg);lia.
- pose proof(YqX s hp wK b len(proj1 T2)Seg);lia. }
assert(Names:forall k,List.In k[strlit "bal_accounts";Yae false;Yae true] ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;exact(YbD k _(Ybw k 10)(Yh guestFn_rollback_child_access)
ltac:(destruct I as[<-|[<-|[<-|[]]]];vm_compute;reflexivity)s t _(proj1 M)Run). }
assert(Preserve:forall ix,Yay s hp ix ->
(forall b len,YV ix b len ->w2n b+len<=w2n fence) ->Yay t hp ix).
{ intros ix(Base & Wd & Wide & Live)Ceiling.
split;[exact Base|split;[exact Wd|split;[exact Wide|]]].
apply(Yfr s t hp hp _ _ _(table_lanes ix)_ Live(N.le_refl _)Wd eq_refl Dt Bt).
intros b len a Seg C;specialize(Ceiling b len Seg);unfold YA in C;apply Early;lia. }
assert(h=hp)by(unfold Yo in H,Hp;rewrite Hp in H;now injection H);subst h.
pose proof(Preserve st Rst Upper)as RstV.
assert(Nt:FLOOKUP(globals t)(Yae true)=Some(ValWord(Yv st)))by(rewrite Names by(cbn;tauto);exact Nx).
assert(Storage:YjJ t bs tx buf arr).
{ intros hp' old' fresh' ix H' B' T' R' G' I'.
assert(ix=st)by(apply(Ya6 t hp' hp ix st(YaO t hp' ix I')(YaO t hp st RstV));rewrite Nt in G';now injection G').
subst ix.
assert(Rv:forall r,List.In r(old++fresh) ->Ybb t hp r)by(intros r I;exact(proj1(proj1 Gt r(in_or_app _ _ _(or_introl I))))).

assert(Eo:old'=old).
{ refine(eq_sym(Yr0 t hp hp' bs _ old old' Bot B' _ _));[intros r I;apply Rv;apply in_or_app;now left|intros r I;apply R';apply in_or_app;now left]. }
assert(Ef:fresh'=fresh).
{ refine(eq_sym(Yr0 t hp hp' tx _ fresh fresh' Bft T' _ _));[intros r I;apply Rv;apply in_or_app;now right|intros r I;apply R';apply in_or_app;now right]. }
subst old' fresh'.
exact(Prot hp old fresh st Hp Bo Bf(fun r I=>proj1(proj1 G r(in_or_app _ _ _(or_introl I))))Nx Rst). }
assert(MsgW:forall off v,off+8<=176 ->Yj s msg off=v ->Yj t msg off=v).
{ intros off v Le S;unfold Yj in *;rewrite(MsgMem off Le);exact S. }
split.
2:{ split;[unfold Ybx,Y8 in *;rewrite(MsgMem 152 ltac:(lia)),(MsgMem 160 ltac:(lia));exact HO|].
split;[intros hp0 H0;rewrite(Ht0 hp0 H0);exists wA;split;[exact(MsgW 152 _ ltac:(lia)S1)|exact TAt]|].
split;[intros hp0 H0;rewrite(Ht0 hp0 H0);exists wK;split;[exact(MsgW 160 _ ltac:(lia)S2)|exact TKt]|exact(conj Early Keep)]. }
split;[exact RTt|split;[|split;[exact Storage|exists hp,st;exact(conj Hpt(conj Nt(conj RstV Upper)))]]].
destruct WC as(hc & segments & records & zones & oldc & freshc & index & Hc & Dir & Boc & Bfc & Grc & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & Reads).
assert(Eh:hc=hp)by(unfold Yo in *;rewrite Hp in Hc;inversion Hc;reflexivity).
subst hc.
assert(Eo:oldc=old).
{ apply(YuV s hp hp bs _ oldc old Boc Bo);intros q I.
- exact(proj1(proj1 Grc q(in_or_app _ _ _(or_introl I)))).
- exact(proj1(proj1 G q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))). }
assert(Ef:freshc=fresh).
{ apply(YuV s hp hp tx _ freshc fresh Bfc Bf);intros q I.
- exact(proj1(proj1 Grc q(in_or_app _ _ _(or_intror I)))).
- exact(proj1(proj1 G q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I)))))). }
subst oldc freshc.
assert(Parts:forall b len,Yea s hp dir segments records zones b len ->forall a,YA b len a ->memory t a=memory s a).
{ intros b len Piece a[L High];pose proof(proj1 Reads b len Piece);apply Early;lia. }
pose proof(YoN s t hp hp dir segments segments records zones Dir M Dt Bt Hpt
(N.le_refl _)(or_introl eq_refl)(Names _(or_introl eq_refl))Parts)as Dirt.
pose proof(Preserve index Ready(proj2 Reads index Name Ready))as Readyt.
pose proof(Names _(or_intror(or_introl eq_refl)))as Idx.
pose proof(eq_trans Idx Name)as Namet.
pose proof(Yacm s t hp hp dir segments segments records zones(w2n fence)index Dir Reads Parts Name Idx Ready Readyt)as Readst.
assert(Grt:YcS t hp(Yda(Ybp bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx)(old++fresh)).
{ split;[|exact(proj2 Grc)].
intros r I;split;[exact(proj1(proj1 Gt r(in_or_app _ _ _(or_introl I))))|exact(proj2(proj1 Grc r I))]. }
assert(Strongt:forall r,List.In r(old++fresh) ->
(List.In r old \/exists i,List.In i[8;24;40;56] /\Yj t tx i=Word(Yv r)) ->Yay t hp r).
{ intros r I C.
assert(Cs:List.In r old \/exists i,List.In i[8;24;40;56] /\Yj s tx i=Word(Yv r)).
{ destruct C as[O|(i & Ii & Gi)];[left;exact O|right;exists i;split;[exact Ii|]].
assert(Li:i+8<=72)by(cbn in Ii;repeat destruct Ii as[<-|Ii];try contradiction;lia).
unfold Yj in *;rewrite<-(Keep tx 72(tx+n2w i)%w OwnTx);[exact Gi|unfold YA;rewrite Yq by lia;lia]. }
pose proof(Strong r I Cs)as(Base & Width0 & Wide & Contents).
assert(Ir:List.In r members)by(apply in_or_app;left;exact I).
assert(NA:Yv r<>Yv wA)by exact(YadE _ _ r wA U I(or_introl eq_refl)).
assert(NK:Yv r<>Yv wK)by exact(YadE _ _ r wK U I(or_intror(or_introl eq_refl))).
split;[exact Base|split;[exact Width0|split;[exact Wide|]]].
refine(Yfr s t hp hp _ _ _(table_lanes r)_ Contents(N.le_refl _)Width0 eq_refl Dt Bt _).
exact(Other r Ir NA NK). }
exists hp,segments,records,zones,old,fresh,index.
exact(conj Hpt(conj Dirt(conj Bot(conj Bft(conj Grt(conj Strongt(conj Sep(conj Namet(conj Width(conj Start(conj Readyt(conj Apart(conj Scratch(conj Safe(conj Floor(conj Bound(conj Regions Readst))))))))))))))))).
Qed.

Import Q9R Qeu QtA QfG.
Corollary YhIp {F}(head s t:state 64 F)child ret bs pl rows n bo arr tx log buf cell dir msg fence first floor owns:
mapped s ->Ya s(strlit "child")child ->
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
YB7 bs pl rows n bo arr tx log buf cell dir msg fence first floor owns s ->
driver_orders bs pl bo msg tx head s ->Yjr s msg 152 ->Yjr s msg 160 ->
Ybf s child msg ->YG child ->
evaluate(Yh guestFn_rollback_child_access,s)=(Some(panSem.Return ret),t) ->
YB7 bs pl rows n bo arr tx log buf cell dir msg fence first floor owns t /\
driver_orders bs pl bo msg tx head t /\Yjr t msg 152 /\Yjr t msg 160.
Proof.
intros M Ch Cover Inv((Warm & Fields) & Old)AA AK Links Fr Run.
destruct(YftA s t child ret bs pl rows n bo arr tx log buf cell dir msg fence first floor owns
M Ch Cover Inv Warm AA AK Links Fr Run)as(Post & WarmT & At & Kt & Early & Keep).
split;[exact Post|split;[|exact(conj At Kt)]].
pose proof(proj1 Inv)as(h & _ & _ & _ & _ & _ & _ & _ & Tx & FM & _ & _ & _ & _ & _ & _ & _ & _ & _ & Limit).
pose proof(w2n_lt h);pose proof(w2n_lt fence).
split.
- split;[exact WarmT|apply(Yhg s t tx Fields)].
intros spec I;pose proof(YBv spec I);unfold Yj;apply Early;rewrite Yq by lia;lia.
- intros a E.
assert(C:forall b len,Ybp bs pl rows n log bo arr(BuilderKeyBuffer buf)tx b len ->owns b len)
by(intros b len Reg;apply Cover;left;left;exact Reg).
pose proof(Limit pl 64(C pl 64 ltac:(right;left;auto)))as P.
pose proof(Limit bo 72(C bo 72 ltac:(right;right;right;left;left;right;left;auto)))as B.
destruct(Ybeb head bs pl rows n log bo arr(BuilderKeyBuffer buf)tx a ltac:(lia)ltac:(lia)E)as(b & len & R & Within).
exact(eq_trans(Keep b len a(C b len R)Within)(Old a E)).
Qed.
End QcFu.

Module Qb2V.
Import Qbb7 QaMV Qa5r Qan.
Import QcK Qcj.
Import Qcb.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qap.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import QaJM QcFu Q9R QauF Qap QgW Qcj QA6 QcK QFK Qqk QQ QmD QaA Qas QaR Qaf Qad QY Qac QbA.

Import Qcd.
Lemma YbnR {F}(s t:state 64 F)msg off:
Yl t=Yl s ->Yjr s msg off ->Yjr t msg off.
Proof.
intros E Link hp H;change(Yo(Yl t)hp)in H;rewrite E in H.
destruct(Link hp H)as(r & Slot & Row);exists r;split;[|exact(YhL s t hp r E Row)].
unfold Yj;rewrite(f_equal(@memory 64 F)E:memory t=memory s);exact Slot.
Qed.

Theorem Yfue {F}(head s t:state 64 F)child bs pl rows n bo arr tx log buf cell dir msg fence first floor owns bound account storage:
mapped s ->Ya s(strlit "child")child ->
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
YB7 bs pl rows n bo arr tx log buf cell dir msg fence first floor owns s ->
driver_orders bs pl bo msg tx head s ->YeH s bound child account storage ->
Ybf s child msg ->YG child ->
evaluate(Yht,s)=(None,t) ->
YB7 bs pl rows n bo arr tx log buf cell dir msg fence first floor owns t /\
driver_orders bs pl bo msg tx head t /\Yjr t msg 152 /\Yjr t msg 160.
Proof.
intros M Ch Cover Inv Orders Access Links Fr Call.
pose proof(proj1 Inv)as(hp & old & fresh & warm & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & W & Gr & _).
destruct(YSu s hp bound child msg old fresh warm account storage owns W Gr Access Links)as(_ & A & K).
pose proof Access as(AT & KT & _);pose proof Links as(LA & LK).
assert(Fn:FLOOKUP(code s)(strlit "rollback_child_access")=Some([(strlit "child",One)],(Yh guestFn_rollback_child_access,One)))
by(rewrite(proj1 M);vm_compute;reflexivity).
assert(Arg:eval s(Var Local(strlit "child"))=Some(ValWord child))by exact Ch.
destruct(YT2 s t _ _ _ child _ Fn Arg Call)as(ret & last & Body & ->).
set(en:=unary_entry s(strlit "child")child)in Body.
assert(Name:Ya en(strlit "child")child)by(unfold Ya,en,unary_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(AA:Yjr s msg 152).
{ intros h P;unfold Yo in H,P;rewrite H in P;injection P as <-.
exists account;split;[rewrite AT,LA;apply Ybo|exact A]. }
assert(AK:Yjr s msg 160).
{ intros h P;unfold Yo in H,P;rewrite H in P;injection P as <-.
exists storage;split;[rewrite KT,LK;apply Ybo|exact K]. }
destruct(YhIp head en last child ret bs pl rows n bo arr tx log buf cell dir msg fence first floor owns M Name Cover
(YaFA s en bs pl rows n bo arr tx log buf cell dir msg fence first floor owns eq_refl Inv)
(YclB bs pl bo msg tx head s en eq_refl Orders)
(YbnR s en msg 152 eq_refl AA)(YbnR s en msg 160 eq_refl AK)Links Fr Body)as(Post & Q & AA' & AK').
set(u:=set_locals(locals s)last).
split;[exact(YaFA last u bs pl rows n bo arr tx log buf cell dir msg fence first floor owns eq_refl Post)|].
split;[exact(YclB bs pl bo msg tx head last u eq_refl Q)|exact(conj(YbnR last u msg 152 eq_refl AA')(YbnR last u msg 160 eq_refl AK'))].
Qed.
End Qb2V.

Module Qtj.
Import Qbb7 QaMV Qa5r Qan.
Import Qyl Qa2.
Import QcK Qcj.
Import Qcb.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qap.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import QaJM QcFu Q9R QauF Qap QgW Qcj QA6 QcK QFK Qqk QQ QmD QaA Qas QaR Qaf Qad QY Qac QbA.


Import Qb2V QcFq Qni QbM Qae QZ QBk QaE QbC.
Import Parameters.
Open Scope N_scope.
Section Accounting.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop:word 64).
Let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Definition Ybq(s:state 64 F):=
YB7 bs pl rows n bo arr tx log buf cell dir msg fence first floor owns s /\
driver_orders bs pl bo msg tx head s.

Lemma YuC(s t:state 64 F):
mapped s ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k Yie ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
FLOOKUP(globals t)(Yae true)=FLOOKUP(globals s)(Yae true) ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->
Ybq s ->Ybq t.
Proof.
intros M D B Keys St Words((Tables & Catalog & Storage) & Orders).
pose proof Tables as(hp & os & fs & ws & H & A & Max & _).
change(w2n hp<=scratchStart)in Max.
assert(Low:forall a,w2n a+8<=w2n hp ->memory t a=memory s a)by(intros;apply Words;lia).
destruct(Yegx s t hp bs pl rows n bo arr tx log buf cell dir floor(w2n fence)msg fence first owns
M D B Keys H Low(fun _ _ W=>or_introl W)Tables Catalog)as(T' & C').
split;[|exact(YbX8 head s t bs pl rows n bo arr tx log buf msg fence first packet stop hp H Low Tables Orders)].
split;[exact T'|split;[exact C'|]].
apply(Ycgi s t bs tx buf arr msg fence first owns Tables Storage D B).
- intros h P;unfold Yo;rewrite Keys by(cbn;tauto);exact P.
- exact St.
- intros h P a L _;pose proof(eq_trans(eq_sym H)P)as E;injection E as <-;exact(Low a L).
Qed.

Lemma YftL(s t:state 64 F)parent r:
mapped s ->YD s parent ->YG parent ->
evaluate(Ynh,s)=(r,t) ->Ybq s ->Ybq t.
Proof.
intros M Act(Low & High & _)Run Inv.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
apply(YuC s t M D B(fun k _=>Y5v s t r k(proj1 M)Run)
(Y5v s t r _(proj1 M)Run));[|exact Inv].
intros a Bound;apply(YKC s t parent r(proj1 M)Act Run a).
intros i I E;subst a;unfold accounting_slots in I;cbn in I.
change(w2n parent+280<=2965299200)in High;change(dimword 64)with 18446744073709551616 in *.
rewrite Yq in Bound by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.







End Accounting.
End Qtj.

Module QaNl.
Import Qbb7 QaMV Qa5r Qan.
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
Import asm.
Import QZ QN QT QU QQ Qad Qbb QaO QY Qa9 Qar QaT Qa4 Qaq Qb5 Qbn Qbm QaA QbC QmM Qk2 QzM Qjo QaG Qe0 Qgr Qas QME Qbls QcFr QcFs QnD QbM Qcb QwS QlT QbW Qa2 Qcd Qtj Qeu QfG.
Open Scope N_scope.
Local Opaque Yi evaluate.
Theorem Yecr {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first spec tab ret:
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->G s ->
List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->Yj s tx(record_offset spec)=Word tab ->
(exists h row,Yo s h /\Yv row=tab /\YaM s h row) ->
Ya s(strlit "t")tab ->evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros G M((Tables & Cat & Prot & hs & st & Hs & Nx & Rst & Upper) & (Warm0 & Fields) & Old)Spec Mut Slot(hq & row & Hq & Erow & Trunc)Arg Run.
set(owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in *.
set(reg:=Yda(Ybp bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx).
assert(Cover:forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros;now left).
assert(Links:ret=ValWord(n2w 1) ->forall hp r,Yo s hp ->YaP s tx spec r ->Ybb s hp r ->YCd s r).
{ intros _ hp r _((_ & At) & _)Ready;rewrite Slot in At.
assert(r=row)by(apply(Ya6 s hp hq r row Ready(proj1 Trunc));congruence).
subst r;exact(proj2 Trunc). }
destruct(YbxN s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first transaction_fields spec tab ret owns Cover Tables Spec Slot M Arg Run Links)as(After & Words & _).

destruct Tables as(hp & os & fs & ws & Hp & Align & Lim & BsEnd & TxEnd & Fence & Msg & Top & Bs & Ts & Bl & Tr & Warm & Gr & Unique & Bounds).
destruct Cat as(h & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & Reads).
unfold Yo in H,Hp;rewrite Hp in H;injection H as <-.
assert(OS:os=old).
{ apply(YuV s hp hp bs _ os old Bl B);intros q I.
- exact(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))).
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_introl I)))). }
assert(FS:fs=fresh).
{ apply(YuV s hp hp tx _ fs fresh Tr T);intros q I.
- exact(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I)))))).
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_intror I)))). }
subst os fs;rewrite map_app in Unique;apply NoDup_app_remove_r in Unique.
destruct(Ybg s tx _ _ spec T Spec)as(pre & r & post & Eq & Bind).
assert(R:List.In r fresh)by(rewrite Eq;apply in_or_app;right;now left).
pose proof(in_or_app old fresh r(or_intror R))as I.
pose proof(proj1(proj1 Group r I))as Live.
pose proof Bind as((_ & At) & _);rewrite Slot in At;injection At as Addr.
assert(ArgR:Ya s(strlit "t")(Yv r))by(congruence).
destruct(Yens s t hp dir parts records zones r index bs tx(old++fresh)(w2n fence)ret M Dir Reads(Sep r I)I Name Ready Apart Live ArgR Run)
as(DirT & IxT & NameT & ReadsT).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Fit:w2n tx+72<=dimword 64)by(pose proof(w2n_lt hp);lia).
assert(New:YWK t hp(Yv r)(Yas r)(table_stride r)(table_arrays_at r)).
{ destruct(classical_dec(ret=ValWord(n2w 1)))as[Ok|Miss].
- exact(proj1(Yadt s t hp r ret Live(Links Ok hp r Hp Bind Live)(proj1 M)ArgR Run)).
- pose proof(Ya07 s t ret(proj1 M)Run Miss)as E.
destruct Live as(L & W & Wide & Content);apply(Ylh s t hp hp _ _ _(table_lanes r)_ Content(N.le_refl _)W eq_refl Dom Byte).
intros;now rewrite(f_equal(@memory 64 F)E:memory t=memory s). }
assert(GroupT:YcS t hp reg(old++fresh)).
{ assert(E:old++fresh=(old++pre)++r::post)by(rewrite Eq,<-app_assoc;reflexivity).
rewrite E in Unique,Group|-*.
exact(proj1(Yb9T s t hp reg(old++pre)r post Group Unique Dom Byte(Yu7 s t r hp ret Live(proj1 M)ArgR Run)New)). }

pose proof(w2n_lt hp)as Hdim.
assert(Bot:List.Forall2(YaP t bs)(block_rows++[YaC])old).
{ apply(Y1W s t bs _ old 80 Dom ltac:(lia)YcgC);[intros;apply(Words bs 80);[apply Cover;left;left;left;auto|assumption]|exact B]. }
assert(Bft:List.Forall2(YaP t tx)tx_rows fresh).
{ apply(Y1W s t tx _ fresh 72 Dom ltac:(lia)Yazd);[intros;apply(Words tx 72);[apply Cover;left;right;auto|assumption]|exact T]. }
assert(hs=hp)by(unfold Yo in Hs;rewrite Hp in Hs;now injection Hs);subst hs.
pose proof(Prot hp old fresh st Hp B T(fun q J=>proj1(proj1 Group q J))Nx Rst)as(_ & Protect & _).
assert(RstV:Yay t hp st).
{ destruct Rst as(L & W & Wide & Content).
split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(Yfr s t hp hp _ _ _(table_lanes st)_ Content(N.le_refl _)W eq_refl Dom Byte).
intros b len x Seg Within;apply(Yu7 s t r hp ret Live(proj1 M)ArgR Run).
intros(c & k & Hit & Cont).
pose proof(Protect c k b len(or_intror(or_intror(ex_intro _ r(conj I Hit))))Seg).
unfold YS,YA in *;lia. }
assert(Nt:FLOOKUP(globals t)(Yae true)=Some(ValWord(Yv st))).
{ rewrite(YbD(Yae true)_(Ybw _ 10)(Yh guestFn_htab_del)
ltac:(vm_compute;reflexivity)s t _(proj1 M)Run);exact Nx. }
assert(Storage:YjJ t bs tx buf arr).
{ intros hp' old' fresh' ix H' B' T' R' G' I'.
assert(ix=st)by(apply(Ya6 t hp' hp ix st(YaO t hp' ix I')(YaO t hp st RstV));rewrite Nt in G';now injection G').
subst ix.
assert(Rv:forall r,List.In r(old++fresh) ->Ybb t hp r)by(intros qq II;exact(proj1(proj1 GroupT qq II))).

assert(Eo:old'=old).
{ refine(eq_sym(Yr0 t hp hp' bs _ old old' Bot B' _ _));[intros qq II;apply Rv;apply in_or_app;now left|intros qq II;apply R';apply in_or_app;now left]. }
assert(Ef:fresh'=fresh).
{ refine(eq_sym(Yr0 t hp hp' tx _ fresh fresh' Bft T' _ _));[intros qq II;apply Rv;apply in_or_app;now right|intros qq II;apply R';apply in_or_app;now right]. }
subst old' fresh'.
exact(Prot hp old fresh st Hp B T(fun r I=>proj1(proj1 Group r I))Nx Rst). }

split.
- split;[exact After|split;[|split;[exact Storage|exists hp,st;exact(conj(proj1 DirT)(conj Nt(conj RstV Upper)))]]].
exists hp,parts,records,zones,old,fresh,index.
refine(conj(proj1 DirT)(conj DirT(conj Bot(conj Bft(conj GroupT(conj _ _)))))).
+ exact(YeKB s t hp tx old fresh reg r spec ret Group Unique T R Spec Bind Mut Strong(or_intror(conj eq_refl eq_refl))Fit(proj1 M)ArgR Run).
+ exact(conj Sep(conj NameT(conj Width(conj Start(conj IxT(conj Apart(conj Scratch(conj Safe(conj Floor(conj Bound(conj Regions ReadsT))))))))))).
- split.
+ split.
* apply(YqU s t msg ltac:(lia));[|exact Warm0].
intros x A;apply(Words fence(w2n first-w2n fence));[apply Cover;right;auto|unfold YA in *;lia].
* apply(Yhg s t tx Fields).
intros q J;pose proof(Yazd q J);unfold Yj;apply(Words tx 72);[apply Cover;left;right;auto|].
unfold YA;rewrite Yq by lia;lia.
+ intros x E.
assert(C:forall b len,Ybp bs pl rows n log bo arr(BuilderKeyBuffer buf)tx b len ->owns b len)
by(intros b len Reg;apply Cover;left;left;exact Reg).
pose proof(Bounds pl 64(C pl 64 ltac:(right;left;auto)))as P.
pose proof(Bounds bo 72(C bo 72 ltac:(right;right;right;left;left;right;left;auto)))as Bo.
destruct(Ybeb head bs pl rows n log bo arr(BuilderKeyBuffer buf)tx x ltac:(lia)ltac:(lia)E)as(b & len & Rg & Within).
exact(eq_trans(Words b len x(C b len Rg)Within)(Old x E)).
Qed.

Lemma YUJ off:List.In off[16;32;48;64] ->
exists spec,List.In spec tx_rows /\~List.In(record_offset spec)[8;24;40;56] /\record_offset spec=off.
Proof.
intros[<-|[<-|[<-|[<-|[]]]]].
- exists(Build_record_table 16 20 24 32).
split;[unfold tx_rows;cbn;auto 10|split;[cbn;intuition discriminate|reflexivity]].
- exists(Build_record_table 32 20 24 8).
split;[unfold tx_rows;cbn;auto 10|split;[cbn;intuition discriminate|reflexivity]].
- exists(Build_record_table 48 32 32 8).
split;[unfold tx_rows;cbn;auto 10|split;[cbn;intuition discriminate|reflexivity]].
- exists(Build_record_table 64 52 56 8).
split;[unfold tx_rows;cbn;auto 10|split;[cbn;intuition discriminate|reflexivity]].
Qed.
End QaNl.

Module Qbwn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qar Qaq Qad QY QQ QU QT.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).

Local Abbreviation setter := (Yh guestFn_htab_set).
Import QwO Qj8 Qjo.
Import SourceSemantics.
Import QN QQ QY Qad.
Local Opaque evaluate Yi.

Import QaR QbW Qbm Qcd QaNl Qi8 Qac.
 
Lemma YlFn {F}(en fin:state 64 F)bs tx msg fence first owns b len tab key rv hp r:
YZ en bs tx msg fence first owns ->owns b len ->
mapped en ->Yo en hp ->Yv r=tab ->YaM en hp r ->
((exists off,List.In off[16;32;48;64] /\Yj en tx off=Word tab) \/
(forall c k,YV r c k ->YS b len c k)) ->
Ya en(strlit "t")tab ->Ya en(strlit "key")key ->
(evaluate(Yh guestFn_htab_del,en)=(Some(panSem.Return rv),fin) \/
(exists value,Ya en(strlit "value")value /\evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return rv),fin))) ->
forall a,YA b len a ->memory fin a=memory en a.
Proof.
intros(h & old & fresh & warm & H & _ & Lim & _ & _ & _ & _ & _ & _ & _ & _ & Tx & _ & Gr & _ & Bounds)
O M P Addr(Ready & _)Hit T K Run a A.
unfold Yo in H,P;rewrite P in H;injection H as <-.
assert(Clear:forall c k,YV r c k ->YS b len c k).
{ destruct Hit as[(off & Ioff & Slot)|Cl];[|exact Cl].
destruct(YUJ off Ioff)as(spec & Tin & Mut & Eq);subst off.
destruct(Ybg en tx _ _ spec Tx Tin)as(pre & item & post & Fresh & ((_ & Sl) & _)).
rewrite Slot in Sl;injection Sl as S.
assert(I:List.In item((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Fresh;apply in_elt).
destruct(proj1 Gr item I)as(R & Apart).
assert(item=r)by(apply(Ya6 en hp hp item r R Ready);congruence).
subst item;intros c k Seg;exact(Apart b len c k O Seg). }
rewrite <-Addr in T.
destruct Run as[Del|(v & V & SetRun)].
- apply(Yu7 en fin r hp rv Ready(proj1 M)T Del).
intros(c & k & HitSeg & W);pose proof(Clear c k HitSeg);unfold YA,YS in *;lia.
- apply(YF4 en fin hp r key v rv a Ready P Lim M T K V SetRun).
destruct(Bounds b len O)as(L & N & E).
exists b,len;split;[exact L|split;[exact N|split;[exact E|split;[|exact A]]]].
apply(proj1(YeZ(fun b' len'=>b'=b /\len'=len)r));[|auto].
intros b' len' c k[-> ->];exact(Clear c k).
Qed.

Import QrK QaWO.
Definition YddK {F}(x:state 64 F)tx log b len:=
forall e w en snap count hp r v,
Yl e=Yl x ->Ya e(strlit "snap")snap ->
eval(set_locals(locals e)x)YaRc=Some(ValWord snap) ->
witer Qj8.journal_guard journal_body e w ->eval w Qj8.journal_guard=Some(ValWord v) ->v<>n2w 0 ->
FLOOKUP(globals w)journal_key=Some(ValWord count) ->
Yl en=Yl(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w)) ->
Yj w(YgA log(count-n2w 1)%w)0=Word(Yv r) ->
Yo en hp ->YaM en hp r ->Yas r=32 ->
~(exists off,List.In off[16;32;48;64] /\Yj en tx off=Word(Yv r)) ->
forall c k,YV r c k ->YS b len c k.

Definition YbxP {F}(x y:state 64 F)bs tx msg fence first log:=
forall owns,YZ x bs tx msg fence first owns ->
forall b len,owns b len ->YddK x tx log b len ->
forall a,YA b len a ->memory y a=memory x a.

Lemma YbAz {F}(x y z:state 64 F)bs tx msg fence first log:
Yl z=Yl y ->YbxP x y bs tx msg fence first log ->
YbxP x z bs tx msg fence first log.
Proof.
intros Same Keep owns Rx b len O Clear a A.
rewrite(f_equal(@memory 64 F)Same:memory z=memory y);exact(Keep owns Rx b len O Clear a A).
Qed.

Lemma Yhlx {F}(x y:state 64 F)bs tx msg fence first log:
Yl y=Yl x ->YbxP x y bs tx msg fence first log.
Proof. intros Same owns Rx b len O Clear a A;exact(f_equal(fun z:state 64 F=>memory z a)Same). Qed.
End Qbwn.

Module QTL.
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

Import Qbf Qa9 Qbb Qbm Qcq QcV QaT Qa4.
Import QbW QaO Qe0.

Import QOr QaR QaG Qar Qad.

 
Theorem Ya82 {F}(s:state 64 F)bs tx msg fence first(owns X:word 64->N->Prop):
YZ s bs tx msg fence first owns ->
(forall hp old fresh warm,Yo s hp ->List.Forall2(YaP s bs)(block_rows++[YaC])old ->
List.Forall2(YaP s tx)tx_rows fresh ->List.Forall2(YaP s msg)message_access_rows warm ->
YcS s hp owns((old++fresh)++warm) ->forall r,List.In r((old++fresh)++warm) ->Yat X r) ->
(forall b len,X b len ->88<=w2n b /\24<=len /\forall hp,Yo s hp ->w2n b+len<=w2n hp) ->
YZ s bs tx msg fence first(fun b n=>owns b n \/X b n).
Proof.
intros(h & os & fs & ws & H & Al & Max & BsTx & TxF & FM & MF & FH & Bs & Ts & Bl & Tr & Wa & G & ND & Bounds)Apart Inside.
exists h,os,fs,ws;do 13(split;[assumption|]).
split;[split;[|exact(proj2 G)]|split;[exact ND|]].
- intros r I;destruct(proj1 G r I)as(R & A);split;[exact R|].
intros b n c k[O|Xx]Seg;[exact(A b n c k O Seg)|exact(Apart h os fs ws H Bl Tr Wa G r I b n c k Xx Seg)].
- intros b n[O|Xx];[exact(Bounds b n O)|destruct(Inside b n Xx)as(L & S & E);exact(conj L(conj S(E h H)))].
Qed.
End QTL.

Module Qb9.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QdL Qac Qad Qae.
Open Scope N_scope.


Import QaR Qad.
Import QTL QmF QmP.
Definition Yb1 {F}(x y:state 64 F)bs tx msg fence first:=
forall owns,YZ x bs tx msg fence first owns ->YZ y bs tx msg fence first owns.

Lemma Ya1 {F}(x y:state 64 F)bs tx msg fence first:
Yl y=Yl x ->Yb1 x y bs tx msg fence first.
Proof.
intros Same owns R.
refine(Yiz x y bs tx msg fence first owns R(f_equal(@memaddrs 64 F)Same)(f_equal(@be 64 F)Same)_ _).
- intros k _;now rewrite(f_equal(@globals 64 F)Same:globals y=globals x).
- intros a _;now rewrite(f_equal(@memory 64 F)Same:memory y=memory x).
Qed.

Lemma YhY {F}(s:state 64 F)bs tx msg fence first(owns X:word 64->N->Prop):
YZ s bs tx msg fence first owns ->YZ s bs tx msg fence first X ->
YZ s bs tx msg fence first(fun b n=>owns b n \/X b n).
Proof.
intros Rt(h & os & fs & ws & H & Al & Max & BsTx & TxF & FM & MF & FH & Bs & Ts & Bl & Tr & Wa & G & ND & Bounds).
apply(Ya82 s bs tx msg fence first owns X Rt).
- intros hp old fresh warm P L1 L2 L3 Gr r I.
assert(E1:old=os).
{ apply(Yg8 s hp h bs _ _ _ L1 Bl);intros q J;
[refine(proj1(proj1 Gr q _))|refine(proj1(proj1 G q _))];apply in_or_app;left;apply in_or_app;left;exact J. }
assert(E2:fresh=fs).
{ apply(Yg8 s hp h tx _ _ _ L2 Tr);intros q J;
[refine(proj1(proj1 Gr q _))|refine(proj1(proj1 G q _))];apply in_or_app;left;apply in_or_app;right;exact J. }
assert(E3:warm=ws).
{ apply(Yg8 s hp h msg _ _ _ L3 Wa);intros q J;
[refine(proj1(proj1 Gr q _))|refine(proj1(proj1 G q _))];apply in_or_app;right;exact J. }
subst old fresh warm;exact(proj2(proj1 G r I)).
- intros b len O;destruct(Bounds b len O)as(L & K & E);split;[exact L|split;[exact K|]].
intros hp P;unfold Yo in H,P;rewrite H in P;injection P as <-;exact E.
Qed.

Import QSr Qj8.
Lemma YeA {F}(x y z:state 64 F)bs tx msg fence first:
Yb1 x y bs tx msg fence first ->Yb1 y z bs tx msg fence first ->
Yb1 x z bs tx msg fence first.
Proof. intros A B owns R;exact(B owns(A owns R)). Qed.

Lemma YdNe {F}(x y:state 64 F)bs tx msg fence first(count:word 64):
Yl y=Yl(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock x)) ->
Yb1 x y bs tx msg fence first.
Proof.
intros Same owns R.
refine(Yiz x y bs tx msg fence first owns R(f_equal(@memaddrs 64 F)Same)(f_equal(@be 64 F)Same)_ _).
- assert(Gl:globals y=globals x |+(journal_key,ValWord(count-n2w 1)%w))by exact(f_equal(@globals 64 F)Same).
intros k I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- intros a _;exact(f_equal(fun m=>m a)(f_equal(@memory 64 F)Same)).
Qed.

Lemma YXT {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first h stop os fs ws:
Yf5 s bs pl rows n bo arr tx log builder msg fence first h os fs ws ->Yo t stop ->
aligned 3 stop ->w2n h<=w2n stop<=w2n Yy ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,YhQ bs tx msg((os++fs)++ws)a ->memory t a=memory s a) ->
Yb1 s t bs tx msg fence first.
Proof.
intros(H & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bl & Tr & Wa & G & _)P Al Span BG TG D B LK owns R.
refine(YaDG s t bs tx msg fence first h stop owns R H P Al Span BG TG D B _).
intros old fresh warm L1 L2 L3 Gr.
assert(E1:old=os).
{ apply(Yg8 s h h bs _ _ _ L1 Bl);intros q J;
[refine(proj1(proj1 Gr q _))|refine(proj1(proj1 G q _))];apply in_or_app;left;apply in_or_app;left;exact J. }
assert(E2:fresh=fs).
{ apply(Yg8 s h h tx _ _ _ L2 Tr);intros q J;
[refine(proj1(proj1 Gr q _))|refine(proj1(proj1 G q _))];apply in_or_app;left;apply in_or_app;right;exact J. }
assert(E3:warm=ws).
{ apply(Yg8 s h h msg _ _ _ L3 Wa);intros q J;
[refine(proj1(proj1 Gr q _))|refine(proj1(proj1 G q _))];apply in_or_app;right;exact J. }
subst old fresh warm;exact LK.
Qed.
End Qb9.

Module QS6.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QaA QbT Qjc QaqM Qoi QaI Qag Qar4 QrC Qapo QarG Qli QaG Qau8 Qaq Qar Ql2 Qad Qcd.

Import QY QT QU QQ Qgr QaO Qae.

Open Scope N_scope.

Import Qfp QDl Qa4 Qli QbT QbhG Ql2.
Definition YHW(hp:word 64)r key:=let a:=table_arrays_at r in
Yoi(Yv r)hp(array_keys a)(array_nodes a)(array_order a)(YcT a)(table_stride r)key(Yas r).
Lemma YbmD hp stop r key:
YHW hp r key ->w2n hp<=w2n stop ->YHW stop r key.
Proof.
intros(Foot & End & Apart)Grow;split;[|split;[lia|exact Apart]].
intros addr Word;destruct(Foot addr Word);split;[lia|assumption].
Qed.
Lemma YkGe {F}(t:state 64 F)stop r keys nodes order key:
let a:=table_arrays_at r in let q:=relocated_row r keys nodes order in
Yoi(Yv r)keys(array_keys a)(array_nodes a)(array_order a)(YcT a)(table_stride r)key(Yas r) ->
w2n keys<=w2n stop ->YaM t stop q ->YHW stop q key.
Proof.
intros a q(Foot & End & _)Grow((Base & Width & Str & Min & Ak & An & Ao & Roof & pos & next & live & slots & Lay & Rest) & Shape).
split.
- intros addr Word;destruct(Foot addr Word)as(B & H);split;[lia|exact H].
- split;[change(w2n key+Yas r<=w2n stop);lia|].
exact(YbMS t(Yv q)keys nodes order pos(Yas q)(table_stride q)(YcT(table_arrays_at q))key Lay Foot End).
Qed.
Theorem Yc7E {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first o row r hp key value ret:
let owns:=YR bs pl rows n bo arr tx log builder fence first in
Yak s bs pl rows n bo arr tx log builder msg fence first ->
List.In row(owner_rows o) ->
Yj s(owner_record o bs tx msg)(record_offset row)=Word(Yv r) ->
YaM s hp r ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->
YHW hp r key ->mapped s ->Ya s(strlit "t")(Yv r) ->
Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop target,Yo t stop /\w2n hp<=w2n stop<=w2n Yy /\
YHW stop target key /\Yv target=Yv r /\
Yas target=Yas r /\YaM t stop target /\
Yak t bs pl rows n bo arr tx log builder msg fence first /\
forall base bytes addr,owns base bytes ->YA base bytes addr ->memory t addr=memory s addr.
Proof.
intros owns Tables Member Field Ready Ptr Align Limit Q Map T K V Run.
apply(YgZ6 s t bs pl rows n bo arr tx log builder msg fence first o row r hp key value ret
(fun stop target=>YHW stop target key)Tables Member Field Ready Ptr Align Limit);try assumption.
- intros;apply(YbmD hp);assumption.
- destruct(Y8U s t hp r key value ret Ready Ptr Align Limit Q Map T K V Run)as[Same|(ns & ord & stop & Next & Al & Grown)];[now left|].
destruct(Yoy s t hp ret Map Ptr Align Limit Run)as(_ & top & H & _ & Span).
unfold Yo in H,Next;rewrite Next in H;injection H as <-.
right;exists ns,ord,stop;exact(conj Next(conj Al(conj Grown(YkGe t stop r hp ns ord key Q(proj1 Span)Grown)))).
Qed.
End QS6.

Module QTB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qfv Qar Qaq Qad QaT Qa9 Qcq Qbm QaO Qbb QY QQ QU QT.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).

Import QuG QaR QaG QaA QbW.
Local Abbreviation setter := (Yh guestFn_htab_set).
Import QON QmF.
Import Qcd.
Import QFW QalF.
Definition undo_key {F}(s:state 64 F)(dst key:word 64):=
exists hp r,Yo s hp /\Yv r=dst /\YaM s hp r /\YV5 hp r key.
Lemma Yfgq {F}(s:state 64 F)dst key hp r:
undo_key s dst key ->Yo s hp ->Yv r=dst ->Ybb s hp r ->
YaM s hp r /\YV5 hp r key.
Proof.
intros(h & q & H & A & R & K)P E I.
assert(q=r)by(apply(Ya6 s h hp q r(proj1 R)I);congruence).
unfold Yo in H,P;rewrite P in H;injection H as <-;now subst q.
Qed.
Import QS6.
Definition Yabr {F}(s:state 64 F)(dst key:word 64):=
exists hp r,Yo s hp /\Yv r=dst /\YaM s hp r /\YHW hp r key.
Lemma Yczc {F}(s:state 64 F)dst key hp r:
Yabr s dst key ->Yo s hp ->Yv r=dst ->Ybb s hp r ->
YaM s hp r /\YHW hp r key.
Proof.
intros(h & q & H & A & R & K)P E I.
assert(q=r)by(apply(Ya6 s h hp q r(proj1 R)I);congruence).
unfold Yo in H,P;rewrite P in H;injection H as <-;now subst q.
Qed.

Lemma YbxR {F}(s:state 64 F)dst key:undo_key s dst key ->Yabr s dst key.
Proof.
intros(hp & r & H & A & R & Q);exists hp,r;exact(conj H(conj A(conj R(YbIP hp r key Q)))).
Qed.
Theorem Yati {F}(s t:state 64 F)bs tx msg fence first spec dst key value ret(owns:word 64->N->Prop):
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
mapped s ->YZ s bs tx msg fence first owns ->
List.In spec tx_rows ->Yabr s dst key ->Yj s tx(record_offset spec)=Word dst ->
Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
YZ t bs tx msg fence first owns /\
(forall b len a,owns b len ->YA b len a ->memory t a=memory s a) /\
forall h ws,List.Forall2(YaP s msg)message_access_rows ws ->(forall r,List.In r ws ->Ybb s h r) ->
forall r,List.In r ws ->forall b len a,YV r b len ->YA b len a ->memory t a=memory s a.
Proof.
intros BsOwn TxOwn FenceOwn M(hp & old & fresh & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds)
Tin Supported D ArgD Key Val Run.
destruct(Ybg s tx _ _ spec Tx Tin)as(pre & target & post & Fresh & ((_ & Dptr) & Dw & _)).
rewrite D in Dptr;injection Dptr as Di.
set(front:=old++pre);set(tail:=post++warm).
assert(Eq:(old++fresh)++warm=front++target::tail)by(unfold front,tail;rewrite Fresh;repeat rewrite <-app_assoc;reflexivity).
rewrite Eq in Gr,ND.
pose proof(proj1(proj1 Gr target ltac:(apply in_elt)))as Rt.
destruct(Yczc s dst key hp target Supported Ptr ltac:(congruence)Rt)as(Rq & J).
assert(Ne:forall q,List.In q(front++tail) ->Yv target<>Yv q).
{ intros q I E;rewrite map_app in ND;cbn[map]in ND.
apply(List.NoDup_remove_2(map Yv front)(map Yv tail)(Yv target)ND);rewrite <-map_app,E;apply in_map;exact I. }
pose proof(Yz2 s hp owns _(target::front++tail)
(fun r=>proj2(middle_members front tail target r))Gr)as Group.
destruct(YdA8 s t hp owns target(front++tail)key value ret Rq Group Ne Bounds J Ptr A Max M ltac:(congruence)Key Val Run)
as(top & arrays & P & Al & Span & Origin & Ready & Members & Keep).
pose proof(Yz2 t top owns _ _(fun r=>proj1(middle_members front tail(Ydt target arrays)r))Members)as Final.
assert(W:forall b len a,owns b len ->YA b len a ->memory t a=memory s a)
by(intros b len a O Cell;exact(Keep b len a(or_introl O)Cell)).
split.
2:{ split;[exact W|intros h ws Bind Live r InR b len a Region Cell].
assert(Inside:forall q,List.In q warm ->List.In q(front++tail)).
{ intros q I;unfold tail;apply in_or_app;right;apply in_or_app;auto. }
assert(Same:ws=warm).
{ apply(Yg8 s h hp msg _ _ _ Bind Warm Live).
intros q I;exact(proj1(proj1 Gr q(proj2(middle_members front tail target q)(or_intror(Inside q I))))). }
subst ws;exact(Keep b len a(or_intror(ex_intro _ r(conj(Inside r InR)Region)))Cell). }
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(YA5 s t ret M Run)as Gl.
exists top,old,(pre++Ydt target arrays::post),warm.
split;[exact P|split;[exact Al|split;[lia|split;[exact BL|split;[exact TL|split;[exact MF|split;[exact Fst|split;[lia|]]]]]]]].
split;[rewrite Gl by(cbn;tauto);exact Bs|split;[rewrite Gl by(cbn;tauto);exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W bs 80 x);[exact BsOwn|exact C]]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yif _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(YSN t tx _ pre target post arrays);rewrite <-Fresh.
apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W tx 72 x);[exact TxOwn|exact C]]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L U];apply(W fence(w2n first-w2n fence)x);[exact FenceOwn|unfold YA;lia]]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
* assert(After:(old++(pre++Ydt target arrays::post))++warm=front++Ydt target arrays::tail)by(unfold front,tail;repeat rewrite <-app_assoc;reflexivity).
rewrite After;split;[exact Final|split;[rewrite map_app in ND|-*;exact ND|intros b len O;specialize(Bounds b len O);lia]].
Qed.

Theorem Yd3n {F}(s t:state 64 F)bs tx msg fence first spec dst key value ret(owns:word 64->N->Prop):
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
mapped s ->YZ s bs tx msg fence first owns ->
List.In spec tx_rows ->undo_key s dst key ->Yj s tx(record_offset spec)=Word dst ->
Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
YZ t bs tx msg fence first owns /\
(forall b len a,owns b len ->YA b len a ->memory t a=memory s a) /\
forall h ws,List.Forall2(YaP s msg)message_access_rows ws ->(forall r,List.In r ws ->Ybb s h r) ->
forall r,List.In r ws ->forall b len a,YV r b len ->YA b len a ->memory t a=memory s a.
Proof.
intros Bs Tx Fence M R Spec K.
exact(Yati s t bs tx msg fence first spec dst key value ret owns Bs Tx Fence M R Spec(YbxR s dst key K)).
Qed.
End QTB.

Module Qb2W.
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
Import asm.
Import QN QT QU QQ Qad QaO QY Qa9 Qar QaT QaA QaG Qgr Qbls QnD QbW Qcd.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qb9 QTB Qh5.
Lemma YcNU {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first spec tab ret:
mapped s ->Yak s bs pl rows n bo arr tx log builder msg fence first ->
List.In spec tx_rows ->Yj s tx(record_offset spec)=Word tab ->
(exists h row,Yo s h /\Yv row=tab /\YaM s h row) ->
Ya s(strlit "t")tab ->evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->Yb1 s t bs tx msg fence first.
Proof.
intros M Rt Spec Slot(hq & row & Hq & Erow & Trunc)Arg Run X Rx.
set(base:=YR bs pl rows n bo arr tx log builder fence first).
set(owns:=fun b len=>base b len \/X b len).
assert(Cover:forall b len,base b len ->owns b len)by(intros;now left).
pose proof(YhY s bs tx msg fence first base X Rt Rx)as Tables.
apply(Yd4 t bs tx msg fence first owns X(fun b len P=>or_intror P)).
assert(Links:ret=ValWord(n2w 1) ->forall hp r,Yo s hp ->YaP s tx spec r ->Ybb s hp r ->YCd s r).
{ intros _ hp r _((_ & At) & _)Ready;rewrite Slot in At.
assert(r=row)by(apply(Ya6 s hp hq r row Ready(proj1 Trunc));congruence).
subst r;exact(proj2 Trunc). }
destruct(YbxN s t bs pl rows n bo arr tx log builder msg fence first transaction_fields spec tab ret owns Cover Tables Spec Slot M Arg Run Links)as(After & Words & _).
exact After.
Qed.

Lemma Ye6D {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first spec tab key value ret:
mapped s ->Yak s bs pl rows n bo arr tx log builder msg fence first ->
List.In spec tx_rows ->Yj s tx(record_offset spec)=Word tab ->
undo_key s tab key ->
Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yb1 s t bs tx msg fence first.
Proof.
intros M Rt Spec Slot Target T K V Run X Rx.
set(base:=YR bs pl rows n bo arr tx log builder fence first).
set(owns:=fun b len=>base b len \/X b len).
assert(Cover:forall b len,base b len ->owns b len)by(intros;now left).
pose proof(YhY s bs tx msg fence first base X Rt Rx)as Tables.
apply(Yd4 t bs tx msg fence first owns X(fun b len P=>or_intror P)).
assert(BsO:owns bs 80)by(apply Cover;left;left;left;auto).
assert(TxO:owns tx 72)by(apply Cover;left;right;auto).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
exact(proj1(Yd3n s t bs tx msg fence first spec tab key value ret owns BsO TxO FenceO M Tables Spec Target Slot T K V Run)).
Qed.
End Qb2W.

Module QdpX.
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
Import QwS.
Theorem YjyH {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor ceiling hp top os fs:
mapped s ->YEc s bs pl rows n bo arr tx log buf cell dir floor ceiling ->
Yo s hp ->Yo t top ->w2n hp<=w2n top ->w2n tx+72<=w2n hp ->
w2n bs+80<=w2n tx ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(Yae false)=FLOOKUP(globals s)(Yae false) ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=ceiling ->memory t a=memory s a) ->
w2n tx+72<=ceiling ->
List.Forall2(YaP s bs)(block_rows++[YaC])os ->
List.Forall2(YaP s tx)tx_rows fs ->
(forall r,List.In r(os++fs) ->Ybb s hp r) ->
(forall r,List.In r(os++fs) ->forall b len a,YV r b len ->YA b len a ->memory t a=memory s a) ->
YEc t bs pl rows n bo arr tx log buf cell dir floor ceiling.
Proof.
intros M(h & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & Reads)
Ptr Stop Grow TxEnd Before Accounts K Dom Byte Write TxLow Bl Tr Ready0 RowWords.
unfold Yo in H,Ptr;rewrite Ptr in H;injection H as <-.
set(reg:=Yda(Ybp bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx)in *.
assert(old=os).
{ apply(Yr0 s hp hp bs _ old os B Bl);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl I))))|apply Ready0;apply in_or_app;now left]. }
assert(fresh=fs).
{ apply(Yr0 s hp hp tx _ fresh fs T Tr);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_intror I))))|apply Ready0;apply in_or_app;now right]. }
subst os fs.
assert(Parts:forall b len,Yea s hp dir parts records zones b len ->forall a,YA b len a ->memory t a=memory s a).
{ intros b len Piece a[L U];pose proof(proj1 Reads b len Piece);apply Write;lia. }
assert(Ix:Yay t top index).
{ pose proof(proj2 Reads index Name Ready)as Cap.
destruct Ready as(Base & W & Wide & Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(Yfr s t hp top _ _ _(table_lanes index)_ Live Grow W eq_refl Dom Byte).
intros b len a Seg[L U];pose proof(Cap b len Seg);apply Write;lia. }
exists top,parts,records,zones,old,fresh,index;split;[exact Stop|split].
- exact(YoN s t hp top dir parts parts records zones Dir M Dom Byte Stop Grow(or_introl eq_refl)Accounts Parts).
- split.
+ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a[L U];apply Write;lia]|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(Yif _ _ block_rows_checked _ I)|reflexivity].
+ split.
* apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a[L U];apply Write;lia]|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
* split;[exact(Yki s t hp top reg _ Group Grow Dom Byte(fun r b len a I=>RowWords r I b len a))|split].
-- intros r I Case;assert(Pre:List.In r old \/exists i,List.In i[8;24;40;56] /\Yj s tx i=Word(Yv r)).
{ destruct Case as[Old|(i & Off & Slot)];[now left|right;exists i;split;[exact Off|]].
unfold Yj in *;rewrite <-Slot;symmetry;apply Write;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite w2n_add,w2n_n2w;change(dimword 64)with 18446744073709551616 in *;pose proof(w2n_lt hp);change(dimword 64)with 18446744073709551616 in *;repeat rewrite N.mod_small by lia;lia. }
destruct(Strong r I Pre)as(Base & W & Wide & Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(Yfr s t hp top _ _ _(table_lanes r)_ Live Grow W eq_refl Dom Byte);exact(RowWords r I).
-- split;[exact Sep|split;[now rewrite K|split;[exact Width|split;[exact Start|split;[exact Ix|split;[exact Apart|split;[exact Scratch|split;[exact Safe|split;[exact Floor|split;[lia|split;[exact Regions|]]]]]]]]]]].
exact(Yacm s t hp top dir parts parts records zones ceiling index Dir Reads Parts Name K Ready Ix).
Qed.
End QdpX.

Module Qbt0.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Open Scope N_scope.
Import Qae.
Import Qcb.
Import Qi4.
Import Qaq.
Import QaO.
Import Qac.
Import QbM.
Import QaG.
Import Qad.
Import QwY QOr QTr QbW Qk2 QDZ QsV QPS Qzi Qix QhX QjS Qa9 QaT Qbb Qar QY QaI.

Import Qbf QwS QaR Qv9 Qbf8 QaCi Qava Qas QbA Qa4 QZ.

Import QaJM QdpX QSr QdL Qaa QQ.
 
Theorem YbbD {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns hp top old fresh warm:
mapped s ->YB7 bs pl rows n bo arr tx log buf cell dir msg fence first floor owns s ->
Yf5 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm ->
Yo t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
(forall flag,FLOOKUP(globals t)(Yae flag)=FLOOKUP(globals s)(Yae flag)) ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n fence ->memory t a=memory s a) ->
(forall a,YhQ bs tx msg((old++fresh)++warm)a ->memory t a=memory s a) ->
YB7 bs pl rows n bo arr tx log buf cell dir msg fence first floor owns t.
Proof.
intros M(Rt & Cat & P & h & st & H & Nx & Rst & Upper)Lay Hst Al Span BG TG Ac Names Dom Be Early LK.
pose proof Lay as(Hs & AlL & LimL & BsTx & TxEnd & FM & MF & FH & _ & _ & L1 & L2 & L3 & GrL & _).
assert(RL:forall r,List.In r((old++fresh)++warm) ->Ybb s hp r)by(intros r I;exact(proj1(proj1 GrL r I))).
split.
- apply(YaDG s t bs tx msg fence first hp top owns Rt Hs Hst Al Span BG TG Dom Be).
intros o f w O1 F1 W1 G1 a A.
assert(RC:forall r,List.In r((o++f)++w) ->Ybb s hp r)by(intros r I;exact(proj1(proj1 G1 r I))).
assert(E1:old=o)by(apply(Yr0 s hp hp bs _ old o L1 O1);intros r I;[apply RL|apply RC];apply in_or_app;left;apply in_or_app;left;exact I).
assert(E2:fresh=f)by(apply(Yr0 s hp hp tx _ fresh f L2 F1);intros r I;[apply RL|apply RC];apply in_or_app;left;apply in_or_app;right;exact I).
assert(E3:warm=w)by(apply(Yr0 s hp hp msg _ warm w L3 W1);intros r I;[apply RL|apply RC];apply in_or_app;right;exact I).
subst o f w;exact(LK a A).
- assert(Ready:forall r,List.In r(old++fresh) ->Ybb s hp r)
by(intros r I;apply RL;apply in_or_app;now left).
split.
+ apply(YjyH s t bs pl rows n bo arr tx log buf cell dir floor(w2n fence)hp top old fresh M Cat Hs Hst
(proj1 Span)ltac:(lia)BsTx Ac(Names false)Dom Be Early TxEnd L1 L2 Ready).
intros r I b len a Seg C;apply LK;right;right;right;exists r,b,len;split;[apply in_or_app;now left|exact(conj Seg C)].
+ assert(h=hp)by(unfold Yo in H,Hs;rewrite Hs in H;now injection H);subst h.
assert(RstV:Yay t top st).
{ destruct Rst as(L & W & Wide & Live).
split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(Yfr s t hp top _ _ _(table_lanes st)_ Live(proj1 Span)W eq_refl Dom Be).
intros b len a Seg C;specialize(Upper b len Seg);unfold YA in C;apply Early;lia. }
split;[|exists top,st;rewrite Names;exact(conj Hst(conj Nx(conj RstV Upper)))].
intros hp' old' fresh' ix H' B' T' R' G' I'.
assert(ix=st)by(apply(Ya6 t hp' top ix st(YaO t hp' ix I')(YaO t top st RstV));rewrite Names,Nx in G';now injection G').
subst ix.
destruct(Yqk s t bs pl rows n bo arr tx log _ msg fence first hp top old fresh warm Lay Hst Al Span BG TG Dom Be LK)
as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bv & Tv & _ & Gr & _).
assert(Rv:forall r,List.In r(old++fresh) ->Ybb t top r)
by(intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl I))))).
assert(old'=old)by(apply(Yr0 t hp' top bs _ old' old B' Bv);intros r I;[apply R'|apply Rv];apply in_or_app;now left).
assert(fresh'=fresh)by(apply(Yr0 t hp' top tx _ fresh' fresh T' Tv);intros r I;[apply R'|apply Rv];apply in_or_app;now right).
subst old' fresh';exact(P hp old fresh st Hs L1 L2 Ready Nx Rst).
Qed.
End Qbt0.

Module QcXN.
Import Qbb7 QaMV Qa5r Qan.
Import Qb9.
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
Import asm.
Import QZ QN QT QU QQ Qad QY Qar Qaq QaA QbC Qk2 Qjo QaG Qas QbM QwS QlT Qa2 Qtj Qeu QfG.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import QzN QqH Qbt0 QuV Qj8 Qr3 Qac QkQ QF9 QdL.
Theorem YftO {F}(head w s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address prior count tab ret:
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->G s ->YqY w bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior ->
Yl s=Yl(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w)) ->
YfM prior tab ->w2n msg+176<=w2n tab ->
Ya s(strlit "t")tab ->evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->G t /\Yb1 s t bs tx msg fence first.
Proof.
intros builder G M(Inv & (Warm0 & Fields) & Old)
(_ & L & _ & _ & _ & _ & (hp & old & fresh & warm & Lay) & _ & Ext & Cv)Frame Registered Above T Run.
destruct(Cv tab Registered)as(r & Ir & Addr).
destruct(YBL w bs pl rows n bo arr tx log builder msg fence first L r Ext Ir hp old fresh warm Lay)as(Ready & Apart).
pose proof Lay as(H & Al & Lim & BsTx & TxF & FM & MF & FH & _ & _ & _ & _ & _ & _ & _ & Bounds).
assert(Mem:memory s=memory w)by exact(f_equal(@memory 64 F)Frame).
assert(Dom:memaddrs s=memaddrs w)by exact(f_equal(@memaddrs 64 F)Frame).
assert(Byt:be s=be w)by exact(f_equal(@be 64 F)Frame).
assert(Gl:globals s=globals w |+(journal_key,ValWord(count-n2w 1)%w))by exact(f_equal(@globals 64 F)Frame).
assert(Hen:Yo s hp)by(unfold Yo in *;rewrite Gl,FLOOKUP_UPDATE;exact H).
assert(Layen:Yf5 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm).
{ refine(Yqk w s bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm Lay Hen Al(conj(N.le_refl _)Lim)
ltac:(rewrite Gl,FLOOKUP_UPDATE;reflexivity)ltac:(rewrite Gl,FLOOKUP_UPDATE;reflexivity)Dom Byt _).
intros a _;exact(f_equal(fun m=>m a)Mem). }
assert(Rs:Ybb s hp r).
{ destruct Ready as(Base & Width & Wide & Content);split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Ylh w s hp hp _ _ _(table_lanes r)_ Content(N.le_refl _)Width eq_refl Dom Byt).
intros;now rewrite Mem. }
rewrite <-Addr in T,Above.
pose proof(Yu7 s t r hp ret Rs(proj1 M)T Run)as Writes.
assert(Ht:Yo t hp)by(unfold Yo in *;rewrite(QkQ.delete_global_read s t(strlit "heap_ptr")ret ltac:(cbn;tauto)(proj1 M)Run);exact Hen).
assert(Early:forall a,w2n a+8<=w2n msg+176 ->memory t a=memory s a).
{ intros a A;apply Writes;intros(c & k & Seg & Cin).
pose proof(YqX s hp r c k Rs Seg);unfold YA in Cin;lia. }
assert(LK:forall a,YhQ bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).
{ intros a La;apply Writes;intros(c & k & Seg & Cin).
destruct(Yb2o s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm a Layen La)as(b & len & Reg & _ & _ & _ & Cc).
pose proof(Apart b len c k Reg Seg)as Sp;unfold YS,YA in *;lia. }
assert(Keys:forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yae true;Yae false] ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;exact(YbD k _(Ybw k 10)(Yh guestFn_htab_del)
ltac:(destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity)s t _(proj1 M)Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
split.
2:{ refine(YXT s t bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm Layen Ht Al(conj(N.le_refl _)Lim)_ _ D B LK);apply Keys;cbn;tauto. }
split.
- refine(YbbD s t bs pl rows n bo arr tx log buf cell dir msg fence first floor
(Yag(YR bs pl rows n bo arr tx log builder fence first)packet stop)hp hp old fresh warm
M Inv Layen Ht Al(conj(N.le_refl _)Lim)_ _ _ _ D B _ LK).
+ apply Keys;now left.
+ apply Keys;right;now left.
+ apply Keys;cbn;tauto.
+ intros flag;apply Keys;destruct flag;cbn;tauto.
+ intros;apply Early;lia.
- pose proof(w2n_lt hp);split.
+ split.
* apply(YqU s t msg ltac:(lia));[intros a C;apply Early;unfold YA in C;lia|exact Warm0].
* apply(Yhg s t tx Fields).
intros q J;pose proof(Yazd q J);unfold Yj;apply Early;rewrite Yq by lia;lia.
+ intros x E.
pose proof(Bounds pl 64 ltac:(left;left;right;left;auto))as P.
pose proof(Bounds bo 72 ltac:(left;left;right;right;right;left;left;right;left;auto))as Bo.
destruct(Ybeb head bs pl rows n log bo arr builder tx x ltac:(lia)ltac:(lia)E)as(b & len & Rg & Within).
rewrite <-(Old x E);apply Writes;intros(c & k & Seg & Cin).
pose proof(Apart b len c k(or_introl(or_introl(or_introl Rg)))Seg)as Sp;unfold YS,YA in *;lia.
Qed.
End QcXN.

Module QdpY.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QG QN QT QJ QQ Qab Qae Qad Qcq QbI QdR QaO QaT QafZ Qc1 QQk Qahl Qav QaI Qbs Qn4 QdV Qac QU Qat Qda Qc0 QaB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdD QfL Qdk.
Import Qaf Qaa QcD Qco QaiA Qir Qdy.
Import QahR.
Import Qui QajQ Qcp.
Import Qf0 QaZ Qx0 Qah Qtl.
Import QvR QbG Qai QaN QaCc Qd4 Qbk6 Qwx Qip QbbT QaS Qbk7 Qev QiH Qcs Qan.
Import Qrw QLH QKr Qby.
Import QakN Qaa1.
Import Qaj9.
Import QcF QGp.
Import Qaj Qau QPd QbM8 Qa76 QbWH QbWI.
Import SourceSemantics.
Local Opaque guestAst.
Import Q4H QjX.
Import Qa5g QbH QjW Q5C Qaat QPd Qao9 QLH.
Import QbR3 QaCd Qb8I QasI QYX QaaL Qp5.
Import Qco Qe2 Qaq Qc9 QfJ QBA.
Definition Yfuu(bs b:word 64)(n:N):=w2n b+n<=w2n bs.
Lemma YhIM {F}(s:state 64 F)bs tab keys nodes ord pos size stride cap:
w2n bs<=w2n tab ->YdP s tab keys nodes ord pos size stride cap ->
Yvl(Yfuu bs)tab stride keys nodes ord cap.
Proof.
intros Low((N0 & O & H) & K & N1 & Rest)b n Bound.
unfold Yfuu in Bound;unfold Ynz,YS;repeat split;left;lia.
Qed.
End QdpY.

Module Qcsu.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qc9.
Import QMs.
Import QHY QsO Qdl QcD QmM Qac.
Import QPv QOV QPI Qtc QPJ QxJ QJ0.
Import Parameters.
Import Qf4 QeQ Qr4 QNv.
Import QgP QPp Qvx.
Import Qe0 QP0 Qra QPK Qa4.
Import alignment.
Import Qar QQz QaG QkQ Qe0 QHy QQo Qgr QaA Qa9.
Import QNQ QHa QIC Qki QQW QQF QQp Qra QQb QwH QAb Qjo QFL Qja.
Import QTo QTp QAu QQ7.
Import QTG QcD QeQ.
Import QT1 QTT Qcd QnD.
Import QBo Qfu.
Import Qoi QUQ QTH QUH Qfp QbT Qli.
Import QabY QOY Qaq QfJ QVn.
Import QYV Qbf QR4.
Import Qafc.
Import Qaft QaeI.
Import Qmy QdpY.
Theorem YdTe {F}(s t:state 64 F)hp r key value ret base bytes cell:
Ybb s hp r ->Yo s hp ->w2n hp<=w2n Yy ->
mapped s ->Ya s(strlit "t")(Yv r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n(Yv r) ->YA base bytes cell ->
memory t cell=memory s cell.
Proof.
intros Ready Heap Limit M T K V Run Low Len Below Own.
pose proof Ready as(B & Width & Wide & Min & Ak & An & Ao & End & pos & next & live & slots & Lay & Rest).
pose proof Lay as((NF & NO & Bound) & KL & KN & _).
apply(YjU s t hp r key value ret Ready Heap Limit M T K V Run base bytes cell Low Len ltac:(lia));[|exact Own].
exact(YhIM s(Yv r) (Yv r)_ _ _ pos _ _ _(N.le_refl _)Lay base bytes Below).
Qed.
End Qcsu.

Module Qaoe.
Import Base Classical.
Import words alignment.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QbU Qaf QpY.
Open Scope N_scope.

Import combin.
Import Qbw Qbl.
Local Opaque evaluate Yi.
Lemma YjEm(addr:word 64)dm(Outside:~dm addr)ws:
forall dst m m',mem_stores dst ws dm m=Some m' ->m' addr=m addr.
Proof.
induction ws as[|w ws IH];intros dst m m' E;cbn[mem_stores]in E;[injection E as <-;reflexivity|].
unfold mem_store in E;destruct(classical_dec _)as[Ok|Bad]in E;[|discriminate].
rewrite(IH _ _ _ E),combin.APPLY_UPDATE_THM;destruct(decide _)as[->|];[contradiction|reflexivity].
Qed.
Lemma YlF5 {F}(s t:state 64 F)e e0 r addr:
~memaddrs s addr ->evaluate(Store e e0,s)=(r,t) ->memory t addr=memory s addr.
Proof.
intros Out E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e)as[[[dst]| |]|],(eval s e0)as[val|];try solve[injection E as <- <-;reflexivity].
destruct(mem_stores _ _ _ _)as[m|]eqn:Put in E;injection E as <- <-;[exact(YjEm _ _ Out _ _ _ _ Put)|reflexivity].
Qed.
Lemma YlF4 {F}(s t:state 64 F)e e0 r addr:
~memaddrs s addr ->evaluate(StoreByte e e0,s)=(r,t) ->memory t addr=memory s addr.
Proof.
intros Out E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e)as[[[dst]| |]|],(eval s e0)as[[[w]| |]|];try solve[injection E as <- <-;reflexivity].
unfold mem_store_byte in E;destruct(memory s(byte_align dst));destruct(classical_dec _)as[InD|]in E;injection E as <- <-;[|reflexivity].
cbn[set_memory memory];rewrite combin.APPLY_UPDATE_THM;destruct(decide _)as[Eq|];[subst addr;contradiction|reflexivity].
Qed.
Section Footprint.
Context {F:Type} (root:prog 64) (start:state 64 F) (addr:word 64).
Hypothesis Code:code start=Yi.
Hypothesis Layout:~memaddrs start addr.
Lemma YkW7(x:prog 64*state 64 F):
reached root start(fst x)(snd x) ->YoO(fst x)=true ->
forall r t,evaluate x=(r,t) ->memory t addr=memory(snd x)addr.
Proof.
induction x as[[p st]IH]using(well_founded_induction eval_lt_wf);cbn[fst snd];intros Reach Q r t E.
pose proof(YN _ _ Code _ _ Reach)as Cs.
assert(Desc:forall q u,child_run p st q u ->forall rr v,evaluate(q,u)=(rr,v) ->memory v addr=memory u addr).
{ intros q u Step;exact(IH(q,u) (YLd _ _ _ _ Step)
(reached_child _ _ _ _ _ _ Reach Step) (checked_child _ _ _ _ Step Cs Q)). }
assert(Outside:~memaddrs st addr)by(rewrite(YbN _ _ _ _ Reach);exact Layout).
clear IH.
destruct p;try solve[exact(f_equal(fun m=>m addr) (YcBk _ _ _ _ _ _ E))|
exact(f_equal(fun m=>m addr) (YcBj _ _ _ _ _ _ _ E))|
exact(YlF5 _ _ _ _ _ _ Outside E)|exact(YlF4 _ _ _ _ _ _ Outside E)|discriminate Q].
all:try lazymatch type of E with evaluate(ExtCall _ _ _ _ ?len,_)=_=>destruct len;try discriminate Q;
apply bool_decide_spec in Q;subst;exact(f_equal(fun m=>m addr) (YcGc _ _ _ _ _ _ _ E))end.
all:rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
all:try solve[repeat first[solve[injection E as <- <-;reflexivity]|match type of E with context[match ?x with _=>_ end]=>destruct x in E end];
injection E as <- <-;destruct v;reflexivity].
- destruct(eval st e)as[val|]eqn:V;[|injection E as <- <-;reflexivity];destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|injection E as <- <-;reflexivity].
destruct(evaluate(p,_))as[o u]eqn:B;injection E as <- <-;exact(Desc _ _(dec_run _ _ _ _ _ _ V S)_ _ B).
- destruct(evaluate(p1,st))as[o u]eqn:L;pose proof(Desc _ _(seq_left_run p1 p2 st)_ _ L)as D.
destruct o;[injection E as <- <-;exact D|rewrite(Desc _ _(seq_right_run _ _ _ _ L)_ _ E);exact D].
- destruct(eval st e)as[[[w]| | ]|]eqn:G;try solve[injection E as <- <-;reflexivity].
pose proof(branch_run _ p1 p2 _ _ G)as Step;destruct(negb _);exact(Desc _ _ Step _ _ E).
- destruct(eval st e)as[[[w]| | ]|]eqn:G;try solve[injection E as <- <-;reflexivity].
destruct(negb _)eqn:Z;[|injection E as <- <-;reflexivity].
apply Bool.negb_true_iff in Z;assert(Nz:w<>n2w 0)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
destruct(clock st=?0)eqn:C;[injection E as <- <-;reflexivity|apply N.eqb_neq in C].
destruct(evaluate(p,dec_clock st))as[o u]eqn:B.
pose proof(Desc _ _(while_body_run _ _ _ _ G Nz C)_ _ B)as D.
destruct o as[[]|];try solve[injection E as <- <-;exact D].
all:refine(eq_trans(Desc _ _(while_next_run _ _ _ _ _ _ G Nz C B _)_ _ E)D);auto.
- destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as <- <-;reflexivity].
destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as <- <-;reflexivity].
destruct(clock st=?0)eqn:C;[injection E as <- <-;reflexivity|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st m l b ls sh)by(exists vs;auto).
destruct(evaluate(b,_))as[o1 u]eqn:B;pose proof(Desc _ _(called_run o _ _ _ _ _ _ Entry)_ _ B)as D.
destruct o1 as[[| | | |val|tag exn|event]|];try solve[injection E as <- <-;exact D].
+ destruct(negb _)in E;[injection E as <- <-;exact D|].
destruct o as[[[[k name]|]handler]|];try solve[injection E as <- <-;exact D].
destruct(is_valid_value _ _ _ _)in E;injection E as <- <-;destruct k;exact D.
+ destruct o as[[dst[[label[key body]]|]]|];try solve[injection E as <- <-;exact D].
destruct(bool_decide(tag=label))eqn:Tag;[apply bool_decide_spec in Tag;subst label|injection E as <- <-;exact D].
destruct(FLOOKUP(eshapes st)tag)as[shape|]eqn:Sh;[|injection E as <- <-;exact D].
destruct(_ && _)%bool eqn:Ok in E;[|injection E as <- <-;exact D].
apply Bool.andb_true_iff in Ok as[T V];apply bool_decide_spec in T.
exact(eq_trans(Desc _ _(handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ Entry B Sh T V)_ _ E)D).
- destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as <- <-;reflexivity].
destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as <- <-;reflexivity].
destruct(clock st=?0)eqn:C;[injection E as <- <-;reflexivity|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st m0 l b ls sh)by(exists vs;auto).
destruct(evaluate(b,_))as[o u]eqn:B;pose proof(Desc _ _(bound_run _ _ _ _ _ _ _ _ _ Entry)_ _ B)as D.
destruct o as[[]|];try solve[injection E as <- <-;exact D].
destruct(_ && _)%bool eqn:Sh;[|injection E as <- <-;exact D];apply Bool.andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(p,_))as[o z]eqn:Tail;injection E as <- <-.
exact(eq_trans(Desc _ _(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry B S T)_ _ Tail)D).
Qed.
End Footprint.
Theorem Ydya {F}(s t:state 64 F)p r a:
code s=Yi ->~memaddrs s a ->YoO p=true ->
evaluate(p,s)=(r,t) ->memory t a=memory s a.
Proof. intros C Out Q E;exact(YkW7 p s a C Out(p,s)(reached_root _ _)Q r t E). Qed.
End Qaoe.

Module QcXO.
Import Qbb7 QaMV Qa5r Qan.
Import Qb9.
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
Import asm.
Import QZ QN QT QU QQ Qad QY Qar Qaq QaA QbC Qk2 QaG Qas QbM QwS QlT Qa2 Qtj Qeu QfG.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import QzN QqH Qbt0 QuV Qj8 Qr3 Qac QdL.
Import QwO Ql2 Qcsu Qaoe Qbw Qh3 Qiz.
Theorem YftP {F}(head w s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address prior count tab key value ret:
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->G s ->YqY w bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior ->
Yl s=Yl(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w)) ->
YfM prior tab ->w2n msg+176<=w2n tab ->
Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->G t /\Yb1 s t bs tx msg fence first.
Proof.
intros builder G M(Inv & (Warm0 & Fields) & Old)
(_ & L & _ & _ & _ & _ & (hp & old & fresh & warm & Lay) & _ & Ext & Cv)Frame Registered Above T K V Run.
destruct(Cv tab Registered)as(r & Ir & Addr).
destruct(YBL w bs pl rows n bo arr tx log builder msg fence first L r Ext Ir hp old fresh warm Lay)as(Ready & Apart).
pose proof Lay as(H & Al & Lim & BsTx & TxF & FM & MF & FH & _ & _ & _ & _ & _ & _ & _ & Bounds).
assert(Mem:memory s=memory w)by exact(f_equal(@memory 64 F)Frame).
assert(Dom:memaddrs s=memaddrs w)by exact(f_equal(@memaddrs 64 F)Frame).
assert(Byt:be s=be w)by exact(f_equal(@be 64 F)Frame).
assert(Gl:globals s=globals w |+(journal_key,ValWord(count-n2w 1)%w))by exact(f_equal(@globals 64 F)Frame).
assert(Hen:Yo s hp)by(unfold Yo in *;rewrite Gl,FLOOKUP_UPDATE;exact H).
assert(Layen:Yf5 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm).
{ refine(Yqk w s bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm Lay Hen Al(conj(N.le_refl _)Lim)
ltac:(rewrite Gl,FLOOKUP_UPDATE;reflexivity)ltac:(rewrite Gl,FLOOKUP_UPDATE;reflexivity)Dom Byt _).
intros a _;exact(f_equal(fun m=>m a)Mem). }
assert(Rs:Ybb s hp r).
{ destruct Ready as(Base & Width & Wide & Content);split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Ylh w s hp hp _ _ _(table_lanes r)_ Content(N.le_refl _)Width eq_refl Dom Byt).
intros;now rewrite Mem. }
rewrite <-Addr in T,Above.
destruct(Yoy s t hp ret M Hen Al Lim Run)as(Names & top & Ht & Alt & Span).
assert(Early:forall a,w2n a+8<=w2n msg+176 ->memory t a=memory s a).
{ intros a A;destruct(N.le_gt_cases 88(w2n a))as[L0|L0].
- apply(YdTe s t hp r key value ret(n2w 88)(w2n msg+176-88)a Rs Hen Lim M T K V Run);
unfold YA;change(w2n(n2w 88:word 64))with 88;lia.
- assert(Bad:~memaddrs s a)by(rewrite(proj2 M);intros Inside;pose proof(proj1(YBS a Inside))as FalseRange;change sourceBase with 2701131776 in FalseRange;lia).
exact(Ydya s t _ _ a(proj1 M)Bad(YbD0 _ _ _ _ setter_decl)Run). }
assert(LK:forall a,YhQ bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).
{ intros a La;apply(YF4 s t hp r key value ret a Rs Hen Lim M T K V Run).
destruct(Yb2o s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm a Layen La)as(b & len & Reg & Lb & Ln & Eb & Cc).
exists b,len;exact(conj Lb(conj Ln(conj Eb(conj(proj1(YeZ _ r)Apart b len Reg)Cc)))). }
assert(Keys:forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yae true;Yae false] ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;exact(YbD k _(Ybw k 10)(Yh guestFn_htab_set)
ltac:(destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity)s t _(proj1 M)Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
split.
2:{ refine(YXT s t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm Layen Ht Alt Span _ _ D B LK);apply Keys;cbn;tauto. }
split.
- refine(YbbD s t bs pl rows n bo arr tx log buf cell dir msg fence first floor
(Yag(YR bs pl rows n bo arr tx log builder fence first)packet stop)hp top old fresh warm
M Inv Layen Ht Alt Span _ _ _ _ D B _ LK).
+ apply Keys;now left.
+ apply Keys;right;now left.
+ apply Keys;cbn;tauto.
+ intros flag;apply Keys;destruct flag;cbn;tauto.
+ intros;apply Early;lia.
- pose proof(w2n_lt hp);split.
+ split.
* apply(YqU s t msg ltac:(lia));[intros a C;apply Early;unfold YA in C;lia|exact Warm0].
* apply(Yhg s t tx Fields).
intros q J;pose proof(Yazd q J);unfold Yj;apply Early;rewrite Yq by lia;lia.
+ intros x E.
pose proof(Bounds pl 64 ltac:(left;left;right;left;auto))as P.
pose proof(Bounds bo 72 ltac:(left;left;right;right;right;left;left;right;left;auto))as Bo.
destruct(Ybeb head bs pl rows n log bo arr builder tx x ltac:(lia)ltac:(lia)E)as(b & len & Rg & Within).
rewrite <-(Old x E);apply(YF4 s t hp r key value ret x Rs Hen Lim M T K V Run).
assert(O:YR bs pl rows n bo arr tx log builder fence first b len)by(left;left;exact Rg).
destruct(Bounds b len O)as(Lb & Ln & Eb).
exists b,len;exact(conj Lb(conj Ln(conj Eb(conj(proj1(YeZ _ r)Apart b len(or_introl O))Within)))).
Qed.
End QcXO.

Module QaCk.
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

Import QuG QaR QaG QaA QAh QYP QbW Qcb QbC.
Import QAH Q2L QbT Qdp.
Local Abbreviation setter := (Yh guestFn_htab_set).
Import QON QmF.
Import QbGj QnD Qcd.
Definition Yadu {F}(s:state 64 F)(dst:word 64):=
forall hp row,Yo s hp ->Yv row=dst ->
Ybb s hp row ->YCd s row.

Theorem Yfwy {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)spec dst key value ret(owns:word 64->N->Prop):
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
mapped s ->YZ s bs tx msg fence first owns ->
YxM s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet) ->
List.In spec tx_rows ->Yadu s dst ->
Yj s tx(record_offset spec)=Word dst ->
w2n key+record_key_size spec<=dimword 64 ->
(forall x,Yct key(record_key_size spec)x ->exists b len,owns b len /\YA b len x) ->
Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
YZ t bs tx msg fence first owns /\
(forall b len a,owns b len ->YA b len a ->memory t a=memory s a) /\
forall h ws,List.Forall2(YaP s msg)message_access_rows ws ->(forall r,List.In r ws ->Ybb s h r) ->
forall r,List.In r ws ->forall b len a,YV r b len ->YA b len a ->memory t a=memory s a.
Proof.
intros BsOwn TxOwn FenceOwn M(hp & old & fresh & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds)
(h & parts & records & zones & os & fs & index & H & _ & _ & CatalogT & _ & Strong & _)Tin Supported D Fit Query ArgD Key Val Run.
unfold Yo in H,Ptr;rewrite Ptr in H;injection H as <-.
destruct(Ybg s tx _ _ spec Tx Tin)as(pre & target & post & Fresh & ((_ & Dptr) & Dw & _)).
rewrite D in Dptr;injection Dptr as Di.
set(front:=old++pre);set(tail:=post++warm).
assert(Eq:(old++fresh)++warm=front++target::tail)by(unfold front,tail;rewrite Fresh;repeat rewrite <-app_assoc;reflexivity).
rewrite Eq in Gr,ND.
pose proof(proj1(proj1 Gr target ltac:(apply in_elt)))as Rt.
assert(Rq:YaM s hp target)by(exact(conj Rt(Supported hp target Ptr ltac:(congruence)Rt))).
assert(Q:forall x,Yct key(Yas target)x ->exists b len,Ymx owns(front++tail)b len /\YA b len x).
{ rewrite Dw;intros x W;destruct(Query x W)as(b & len & O & Cell);exists b,len;exact(conj(or_introl O)Cell). }
destruct(Yb2I s t hp owns front target tail key value ret M ltac:(congruence)Key Val ND Bounds Q ltac:(congruence)Ptr A Max Rq Gr Run)as(top & arrays & P & Al & Span & Origin & Ready & Group & Keep).
assert(W:forall b len a,owns b len ->YA b len a ->memory t a=memory s a)
by(intros b len a O Cell;exact(Keep b len a(or_introl O)Cell)).
split.
2:{ split;[exact W|intros h ws Bind Live r InR b len a Region Cell].
assert(Inside:forall q,List.In q warm ->List.In q(front++tail)).
{ intros q I;unfold tail;apply in_or_app;right;apply in_or_app;auto. }
assert(Same:ws=warm).
{ apply(Yg8 s h hp msg _ _ _ Bind Warm Live).
intros q I;exact(proj1(proj1 Gr q(proj2(middle_members front tail target q)(or_intror(Inside q I))))). }
subst ws;exact(Keep b len a(or_intror(ex_intro _ r(conj(Inside r InR)Region)))Cell). }
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(YA5 s t ret M Run)as Gl.
exists top,old,(pre++Ydt target arrays::post),warm.
split;[exact P|split;[exact Al|split;[lia|split;[exact BL|split;[exact TL|split;[exact MF|split;[exact Fst|split;[lia|]]]]]]]].
split;[rewrite Gl by(cbn;tauto);exact Bs|split;[rewrite Gl by(cbn;tauto);exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W bs 80 x);[exact BsOwn|exact C]]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yif _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(YSN t tx _ pre target post arrays);rewrite <-Fresh.
apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W tx 72 x);[exact TxOwn|exact C]]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L U];apply(W fence(w2n first-w2n fence)x);[exact FenceOwn|unfold YA;lia]]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
* assert(After:(old++(pre++Ydt target arrays::post))++warm=front++Ydt target arrays::tail)by(unfold front,tail;repeat rewrite <-app_assoc;reflexivity).
rewrite After;split;[exact Group|split;[rewrite map_app in ND|-*;exact ND|intros b len O;specialize(Bounds b len O);lia]].
Qed.
End QaCk.

Module QaLh.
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
Import QaCk Qajd Qcd Qac0.
Lemma Yb31 {F}(s:state 64 F)tx fs spec dst i:
List.Forall2(YaP s tx)tx_rows fs ->List.NoDup(map Yv fs) ->
List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->
Yj s tx(record_offset spec)=Word dst ->List.In i[8;24;40;56] ->Yj s tx i<>Word dst.
Proof.
intros Bind ND Member Mut Slot Off Same.
assert(Peer:exists peer,List.In peer tx_rows /\ record_offset peer=i).
{ destruct Off as[<-|[<-|[<-|[<-|[]]]]];
first[exists(Build_record_table 8 20 24 32);split;[cbn;tauto|reflexivity]
|exists(Build_record_table 24 52 56 32);split;[cbn;tauto|reflexivity]
|exists(Build_record_table 40 52 56 8);split;[cbn;tauto|reflexivity]
|exists(Build_record_table 56 20 24 8);split;[cbn;tauto|reflexivity]]. }
destruct Peer as(peer & InP & Eq).
destruct(List.In_nth_error _ _ Member)as(j & J);destruct(List.In_nth_error _ _ InP)as(k & K).
destruct(YCD _ _ _ j spec Bind J)as(u & U & (_ & Su) & _).
destruct(YCD _ _ _ k peer Bind K)as(v & V & (_ & Sv) & _).
rewrite Eq in Sv;rewrite Same in Sv;rewrite Slot in Su.
assert(j=k).
{ apply(proj1(List.NoDup_nth_error _)ND);[apply List.nth_error_Some;rewrite List.nth_error_map,U;discriminate|].
rewrite !List.nth_error_map,U,V;cbn;congruence. }
subst k;rewrite J in K;injection K as <-;apply Mut;now rewrite Eq.
Qed.
Theorem YeZa(track:bool) {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret(owns:word 64->N->Prop):
let regular:=Yda(Ybp bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
let base:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
(forall b len,base b len ->owns b len) ->
mapped s ->registered_by_mode track s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns ->
List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->Yadu s dst ->Yj s tx(record_offset spec)=Word dst ->
w2n key+record_key_size spec<=dimword 64 ->
(forall x,Yct key(record_key_size spec)x ->exists b len,owns b len /\YA b len x) ->
Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
(exists hp row,Yo t hp /\Yv row=dst /\YaM t hp row) /\
registered_by_mode track t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns /\
forall b len a,owns b len ->YA b len a ->memory t a=memory s a.
Proof.
intros regular base BaseCover M Init Tin Mut Supported D Fits Q Dst Key Value Run.
pose proof(proj1 Init)as Runtime.
assert(Cat:YxM s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)).
{ destruct track.
- exact(proj2(YYu s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)).
- apply Yc48;exact(proj2 Init). }
assert(Reg:forall b len,regular b len ->owns b len)by(intros;apply BaseCover;left;now left).
assert(BsO:owns bs 80)by(apply Reg;left;left;auto).
assert(TxO:owns tx 72)by(apply Reg;right;auto).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply BaseCover;left;right;auto).
destruct(Yfwy s t bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret owns BsO TxO FenceO M(proj1 Init)Cat Tin Supported D Fits Q Dst Key Value Run)as(FinalRuntime & Protected & WarmRead).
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
pose proof(proj1(proj1 Group item(in_or_app _ _ _(or_intror Item))))as RR.
assert(Rdy:YaM s hp item)by(exact(conj RR(Supported hp item H ltac:(congruence)RR))).
pose proof Unique as Unique0;rewrite map_app in Unique0;apply NoDup_app_remove_l in Unique0.
rewrite ListEq in WithIndex,Unique,SX.
assert(Ne:forall q,List.In q peers ->Yv item<>Yv q).
{ intros q I E;rewrite map_app in Unique;cbn[map]in Unique;apply(List.NoDup_remove_2(map Yv front)(map Yv post)(Yv item)Unique);rewrite <-map_app,E;apply in_map;exact I. }
pose proof(fun r=>proj2(middle_members front post item r))as Incl.
assert(Query:forall x,Yct key(Yas item)x ->exists b len,Ymx extended peers b len /\YA b len x).
{ rewrite Size;intros x W;destruct(Q x W)as(b & len & R & C);exists b,len;exact(conj(or_introl(or_introl R))C). }
assert(Fit:w2n key+Yas item<=dimword 64)by congruence.
destruct(Ygi1 s t hp extended item peers key value directory parts records zones ret M ltac:(congruence)Key Value Query Fit Ne ExtBounds Dir Al Limit Rdy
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
split.
{ exists top,new;split;[exact P|split;[change(Yv item=dst);congruence|exact New]]. }
split;[split;[exact FinalRuntime|]|exact Protected].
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
-- intros r I Which;destruct(InclNew r I)as[<-|PeerR].
{ exfalso;destruct Which as[OldR|(i & Off & Same)].
- assert(Peer:List.In new peers)by(unfold peers,front;apply in_or_app;left;apply in_or_app;left;exact OldR).
exact(Ne new Peer eq_refl).
- apply(Yb31 s tx fresh spec dst i Tx Unique0 Tin Mut D Off).
unfold Yj in Same|-*;rewrite(proj2 Tframe)in Same.
+ change(memory s(tx+n2w i)%w=Word(Yv item))in Same;congruence.
+ unfold YA;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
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
End QaLh.

Module QcXP.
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
Import Qfv Qar Qa4 Qaq Qad QZ Qb5 Qbn QaT Qa9 Qcq Qbm QaO Qbb QY QQ QU QT.
Open Scope N_scope.
Import QjO QVJ QbM Qcb.
Import alignment.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).

Import QuG QaG QaA QbW Qcb QbC QmF Qd2.
Import QON.
Local Abbreviation setter := (Yh guestFn_htab_set).
Import Qa2.
Import QTB QaLh QaJM QlH QFW QalF.
Theorem YgUb {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret(owns:word 64->N->Prop):
let regular:=Yda(Ybp bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
let base:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
(forall b len,base b len ->owns b len) ->
mapped s ->YB7 bs pl rows n bo arr tx log buf cell directory msg fence first floor owns s ->
List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->Yabr s dst key ->Yj s tx(record_offset spec)=Word dst ->
Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
YB7 bs pl rows n bo arr tx log buf cell directory msg fence first floor owns t /\
forall b len a,owns b len ->YA b len a ->memory t a=memory s a.
Proof.
intros regular base BaseCover M(Runtime & Cat & Prot & hs & st & Hs & Nx & Rst & Upper)Tin Mut Supported D Dst Key Value Run.
assert(Reg:forall b len,regular b len ->owns b len)by(intros;apply BaseCover;left;now left).
assert(BsO:owns bs 80)by(apply Reg;left;left;auto).
assert(TxO:owns tx 72)by(apply Reg;right;auto).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply BaseCover;left;right;auto).
destruct(Yati s t bs tx msg fence first spec dst key value ret owns BsO TxO FenceO M Runtime Tin Supported D Dst Key Value Run)as(FinalRuntime & Protected & WarmRead).
split;[split;[exact FinalRuntime|]|exact Protected].
destruct Runtime as(h & os & fs & warm & Ptr & Al & Limit & BsFit & TxFit & MF & Fst & Top & Bs & Ts & Bl & Tr & Warm & Gr & ND & Bounds).
destruct Cat as(hp & parts & records & zones & old & fresh & index & H & Dir & Block & Tx & Group & Strong & SX & IndexName & IndexWidth & IndexOrder & IndexReady & IndexApart & IndexBuf & IndexCatalog & Floor & Bound & Regions & Reads).
assert(hs=hp)by(unfold Yo in Hs,H;rewrite H in Hs;now injection Hs);subst hs.
destruct(Prot hp old fresh st H Block Tx(fun q J=>proj1(proj1 Group q J))Nx Rst)as(SOrder & SApart & SBuf).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
assert(OS:old=os).
{ apply(Yg8 s hp hp bs _ _ _ Block Bl);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_introl I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(FS:fresh=fs).
{ apply(Yg8 s hp hp tx _ _ _ Tx Tr);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_intror I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os fs.
rewrite map_app in ND;pose proof(NoDup_app_remove_r _ _ ND)as Unique.
set(extended:=fun b len=>owns b len \/YV index b len \/YV st b len).
assert(WithIndex:YcS s hp extended(old++fresh)).
{ split;[|exact(proj2 Group)].
intros r I;destruct(proj1 Group r I)as(Rdy & Apart);split;[exact Rdy|intros b len p bytes[O|[Ix|Ix]]Part].
- exact(proj2(proj1 Gr r(in_or_app _ _ _(or_introl I)))b len p bytes O Part).
- pose proof(IndexApart p bytes b len ltac:(right;right;exists r;exact(conj I Part))Ix);unfold YS in *;tauto.
- pose proof(SApart p bytes b len ltac:(right;right;exists r;exact(conj I Part))Ix);unfold YS in *;tauto. }
assert(ExtBounds:forall b len,extended b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ intros b len[O|[Part|Part]];[exact(Bounds b len O)| |].
- destruct IndexReady as(L & W & Wide & Live);exact(YgU _ _ _ _ _ _ Live L Wide b len Part).
- destruct Rst as(L & W & Wide & Live);exact(YgU _ _ _ _ _ _ Live L Wide b len Part). }
destruct(Ybg s tx _ _ spec Tx Tin)as(pre & item & post & FreshEq & ((_ & Slot) & Size & _)).
set(front:=old++pre);set(peers:=front++post).
assert(ListEq:old++fresh=front++item::post)by(unfold front;rewrite FreshEq,<-app_assoc;reflexivity).
assert(Item:List.In item fresh)by(rewrite FreshEq;apply in_elt).
pose proof(proj1(proj1 Group item(in_or_app _ _ _(or_intror Item))))as RR.
destruct(Yczc s dst key hp item Supported H ltac:(congruence)RR)as(Rdy & JK).
pose proof Unique as Unique0;rewrite map_app in Unique0;apply NoDup_app_remove_l in Unique0.
rewrite ListEq in WithIndex,Unique,SX.
assert(Ne:forall q,List.In q peers ->Yv item<>Yv q).
{ intros q I E;rewrite map_app in Unique;cbn[map]in Unique;apply(List.NoDup_remove_2(map Yv front)(map Yv post)(Yv item)Unique);rewrite <-map_app,E;apply in_map;exact I. }
pose proof(fun r=>proj2(middle_members front post item r))as Incl.
destruct(YeFD s t hp extended item peers key value directory parts records zones ret M ltac:(congruence)Key Value JK Ne ExtBounds Dir Al Limit Rdy
(Yz2 s hp extended _ _ Incl WithIndex)(fun r I=>SX r(Incl r I))Run)
as(top & arrays & P & Align & Span & Origin & FinalDir & Growth & New & GrNew & SepNew & ReadCells & Keep).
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
intros b len a Seg Cell;exact(Keep b len a(or_introl(or_intror(or_introl Seg)))Cell). }
assert(St:Yay t top st).
{ destruct Rst as(L & Wd & Wide & Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(Yfr s t hp top _ _ _(table_lanes st)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg Cell;exact(Keep b len a(or_introl(or_intror(or_intror Seg)))Cell). }
assert(Nt:FLOOKUP(globals t)(Yae true)=Some(ValWord(Yv st))).
{ rewrite(YbD(Yae true)_(Ybw _ 10)(Yh guestFn_htab_set)ltac:(vm_compute;reflexivity)s t _(proj1 M)Run);exact Nx. }
assert(Bot:List.Forall2(YaP t bs)(block_rows++[YaC])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r In;apply in_app_or in In as[I|[<-|[]]];[exact(Yif _ _ block_rows_checked _ I)|reflexivity]. }
assert(Bft:List.Forall2(YaP t tx)tx_rows freshNew).
{ apply(YSN t tx _ pre item post arrays);rewrite <-FreshEq.
apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate). }
split.
2:{ split;[|exists top,st;exact(conj P(conj Nt(conj St Upper)))].
intros hp' old' fresh' ix H' B' T' R' G' I'.
assert(ix=st)by(apply(Ya6 t hp' top ix st(YaO t hp' ix I')(YaO t top st St));rewrite Nt in G';now injection G').
subst ix.
assert(old'=old)by(apply(Yg8 t hp' top bs _ _ _ B' Bot);intros q I;[apply R';apply in_or_app;now left|apply(proj1(proj1 WideGroup q(in_or_app _ _ _(or_introl I))))]).
assert(fresh'=freshNew)by(apply(Yg8 t hp' top tx _ _ _ T' Bft);intros q I;[apply R';apply in_or_app;now right|apply(proj1(proj1 WideGroup q(in_or_app _ _ _(or_intror I))))]).
subst old' fresh';split;[exact SOrder|split;[|exact SBuf]].
intros b len p bytes[Prefix|[TxPart|(r & I & R)]]Part.
- exact(SApart b len p bytes(or_introl Prefix)Part).
- exact(SApart b len p bytes(or_intror(or_introl TxPart))Part).
- pose proof(proj2(proj1 WideGroup r I)p bytes b len(or_intror(or_intror Part))R);unfold YS in *;tauto. }
exists top,more,records,zones,old,freshNew,index.
split;[exact P|split;[exact FinalDir|split;[exact Bot|split;[exact Bft|]]]].
split.
* split;[|exact(proj2 WideGroup)];intros r I;destruct(proj1 WideGroup r I)as(Ready & Apart).
exact(conj Ready(fun b len p bytes O R=>Apart b len p bytes(or_introl(Reg b len O))R)).
* split.
-- intros r I Which;destruct(InclNew r I)as[<-|PeerR].
{ exfalso;destruct Which as[OldR|(i & Off & Same)].
- assert(Peer:List.In new peers)by(unfold peers,front;apply in_or_app;left;apply in_or_app;left;exact OldR).
exact(Ne new Peer eq_refl).
- apply(Yb31 s tx fresh spec dst i Tx Unique0 Tin Mut D Off).
unfold Yj in Same|-*;rewrite(proj2 Tframe)in Same.
+ change(memory s(tx+n2w i)%w=Word(Yv item))in Same;congruence.
+ unfold YA;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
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
** pose proof(proj2(proj1 WideGroup r I)p bytes b len(or_intror(or_introl Part))R);unfold YS in *;tauto.
++ split;[exact IndexBuf|split;[exact(YXd s t hp top directory parts records zones index index Dir IndexCatalog Ix eq_refl(or_introl eq_refl))|split;[exact Floor|split;[lia|split]]]].
** assert(Ext:forall b len,Ycr parts records zones b len ->Ycr more records zones b len).
{ intros b len((p & size & Cover & L & R) & Separated);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Separated]. }
destruct Regions as(B & T & C & K & S0).
exact(conj(Ext _ _ B)(conj(Ext _ _ T)(conj(Ext _ _ C)(conj(Ext _ _ K)(Ext _ _ S0))))).
** refine(Yacm s t hp top directory parts more records zones(w2n fence)index Dir Reads _ IndexName(YA5 s t ret M Run(Yae false)ltac:(cbn;tauto))IndexReady Ix).
intros b len Piece a C;exact(ReadCells b len a Piece C).
Qed.

Theorem YlFo {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret(owns:word 64->N->Prop):
let regular:=Yda(Ybp bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
let base:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
(forall b len,base b len ->owns b len) ->
mapped s ->YB7 bs pl rows n bo arr tx log buf cell directory msg fence first floor owns s ->
List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->undo_key s dst key ->Yj s tx(record_offset spec)=Word dst ->
Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
YB7 bs pl rows n bo arr tx log buf cell directory msg fence first floor owns t /\
forall b len a,owns b len ->YA b len a ->memory t a=memory s a.
Proof.
intros regular base Cover M R Spec Mut K.
exact(YgUb s t bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret owns Cover M R Spec Mut(YbxR s dst key K)).
Qed.
End QcXP.

Module Qch3.
Import Qbb7 QaMV Qa5r Qan.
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
Import asm.
Import QZ QN QT QU QQ QaO QY QaT Qaq Qb5 Qbn QaA QbC Qas QwS QlT Qtj Qeu QfG.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QTB QcXP.
Theorem Yfua {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first spec tab key value ret:
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->G s ->
List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->Yj s tx(record_offset spec)=Word tab ->
Yabr s tab key ->
Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros G M(Pair & (Warm0 & Fields) & Old)Spec Mut Slot Target T K V Run.
set(owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in *.
set(reg:=Yda(Ybp bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx).
assert(Cover:forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros;now left).
destruct(YgUb s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop spec tab key value ret owns
(fun b len O=>O)M Pair Spec Mut Target Slot T K V Run)as(After & Words).
pose proof(proj1 Pair)as(hp & os & fs & ws & Hp & Align & Lim & BsEnd & TxEnd & Fence & Msg & Top & Bs & Ts & Bl & Tr & Warm & Gr & Unique & Bounds).
pose proof(w2n_lt hp)as Hdim.
split;[exact After|].
split.
+ split.
* apply(YqU s t msg ltac:(lia));[|exact Warm0].
intros x A;apply(Words fence(w2n first-w2n fence));[apply Cover;right;auto|unfold YA in *;lia].
* apply(Yhg s t tx Fields).
intros q J;pose proof(Yazd q J);unfold Yj;apply(Words tx 72);[apply Cover;left;right;auto|].
unfold YA;rewrite Yq by lia;lia.
+ intros x E.
assert(C:forall b len,Ybp bs pl rows n log bo arr(BuilderKeyBuffer buf)tx b len ->owns b len)
by(intros b len Reg;apply Cover;left;left;exact Reg).
pose proof(Bounds pl 64(C pl 64 ltac:(right;left;auto)))as P.
pose proof(Bounds bo 72(C bo 72 ltac:(right;right;right;left;left;right;left;auto)))as Bo.
destruct(Ybeb head bs pl rows n log bo arr(BuilderKeyBuffer buf)tx x ltac:(lia)ltac:(lia)E)as(b & len & Rg & Within).
exact(eq_trans(Words b len x(C b len Rg)Within)(Old x E)).
Qed.

Theorem Yecs {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first spec tab key value ret:
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->G s ->
List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->Yj s tx(record_offset spec)=Word tab ->
undo_key s tab key ->
Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros G M R Spec Mut Slot K.
exact(Yfua head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first spec tab key value ret M R Spec Mut Slot(YbxR s tab key K)).
Qed.
End Qch3.

Module Qazm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QaO Qad QaI Qaq QZ QY.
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
Definition YI3 {F}(s:state 64 F)bs tx msg:=
YfC s tx(YE bs) /\YbS s bs tx /\Yjr s msg 152 /\Yjr s msg 160.
Definition Yhlu {F}(s:state 64 F)tx(old warm:list table_instance)r:=
List.In r old \/List.In r warm \/exists i,List.In i[8;24;40;56] /\Yj s tx i=Word(Yv r).
Definition Ya05 {F}(s:state 64 F)bs tx msg old fresh warm a:=
YA bs 80 a \/YA tx 72 a \/YA msg 176 a \/
exists r b len,List.In r((old++fresh)++warm) /\Yhlu s tx old warm r /\YV r b len /\YA b len a.

Lemma YddL {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm(blk:bool)spec item:
Yf5 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
List.In spec(if blk then block_rows++[YaC]else tx_rows) ->
(blk=false ->List.In(record_offset spec)[8;24;40;56]) ->
let base:=if blk then bs else tx in
record_offset spec+8<=(if blk then 80 else 72) ->Yaj s base(record_offset spec)(Yv item) ->
YaM s hp item ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,Ya05 s bs tx msg old fresh warm a ->memory t a=memory s a) ->
Yaj t base(record_offset spec)(Yv item) /\YaM t stop item.
Proof.
intros(H & Al & Lim & BT & Th & Fm & Msg & Top & BG & TG & Block & Tx & Warm & Group & ND & Bounds)Member Safe base Off Slot R Grow Dom Byte Keep.
pose proof Group as Gr.
assert(Rep:List.Forall2(YaP s base)(if blk then block_rows++[YaC]else tx_rows)(if blk then old else fresh))by(destruct blk;assumption).
destruct(Ybg s base _ _ spec Rep Member)as(pre & q & post & ListEq & Sq & _).
assert(Icold:List.In q(old++fresh))by(apply in_or_app;destruct blk;[left|right];rewrite ListEq;apply in_elt).
assert(I:List.In q((old++fresh)++warm))by(apply in_or_app;auto).
destruct(proj1 Gr q I)as(Ready & Apart).
assert(E:item=q)by(apply(Ya6 s hp hp item q(proj1 R)Ready);pose proof(proj2 Slot);pose proof(proj2 Sq);congruence).
subst item.
split.
- destruct Slot as(D & Cell);split;[now rewrite Dom|unfold Yj in *;rewrite Keep;[exact Cell|]].
unfold base;destruct blk;[left|right;left];unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- apply(YpT t hp stop q Grow);apply(Yed s t hp q R Dom Byte).
intros b len a Seg Word;apply Keep;right;right;right;exists q,b,len.
split;[exact I|split;[|auto]].
destruct blk.
+ left;rewrite ListEq;apply in_elt.
+ right;right;exists(record_offset spec);exact(conj(Safe eq_refl)(proj2 Slot)).
Qed.
Theorem YlFl {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm:
Yf5 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->Yo s hp ->Yo t stop ->w2n hp<=w2n stop ->
YfC s tx(YE bs) ->YbS s bs tx ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,Ya05 s bs tx msg old fresh warm a ->memory t a=memory s a) ->
YfC t tx(YE bs) /\YbS t bs tx.
Proof.
intros G H P Grow(hc & c & Hc & Sc & Rc & Wc & Floor)((ha & a & Ha & Sa & Ra & Wa) & hb & b & Hb & Sb & Rb & Wb)Dom Byte Keep.
unfold Yo in Hc,Ha,Hb;rewrite H in Hc,Ha,Hb;injection Hc as <-;injection Ha as <-;injection Hb as <-.
assert(Cin:List.In(Build_record_table 40 52 56 8)tx_rows)by(cbn[tx_rows List.In];tauto).
assert(Bin:List.In YaC(block_rows++[YaC]))by(apply in_or_app;right;left;reflexivity).
destruct(YddL s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm false _ c G Cin ltac:(intros;cbn;tauto)ltac:(change(40+8<=72);lia)Sc Rc Grow Dom Byte Keep)as(Cs & Cr).
destruct(YddL s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm false(Build_record_table 8 20 24 32)a G(or_introl eq_refl)ltac:(intros;cbn;tauto)ltac:(change(8+8<=72);lia)Sa Ra Grow Dom Byte Keep)as(As & Ar).
destruct(YddL s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm true _ b G Bin ltac:(discriminate)ltac:(change(72+8<=80);lia)Sb Rb Grow Dom Byte Keep)as(Bs & Br).
split;[exists stop,c;exact(conj P(conj Cs(conj Cr(conj Wc Floor))))|split;[exists stop,a;exact(conj P(conj As(conj Ar Wa)))|exists stop,b;exact(conj P(conj Bs(conj Br Wb)))]].
Qed.


Lemma Yhlt {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm off:
Yf5 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->Yo t stop ->w2n hp<=w2n stop ->
memaddrs t=memaddrs s ->be t=be s ->List.In off[152;160] ->Yjr s msg off ->
(forall a,Ya05 s bs tx msg old fresh warm a ->memory t a=memory s a) ->Yjr t msg off.
Proof.
intros Lay Pt Grow D B Off L Keep.
pose proof Lay as(H & _ & _ & _ & _ & _ & MF & FH & _ & _ & _ & _ & W & Gr & _).
apply(Ygja s t msg off 176 hp stop L H Pt Grow D B);[destruct Off as[<-|[<-|[]]];lia|pose proof(w2n_lt hp);lia|intros a C;apply Keep;right;right;now left|].
intros r b len a S Tr Seg C.
assert(I:List.In r warm).
{ assert(Find:exists spec,List.In spec message_access_rows /\record_offset spec=off).
{ destruct Off as[<-|[<-|[]]];[exists(List.hd YaC message_access_rows)|exists(List.hd YaC(List.tl message_access_rows))];split;[left| |right;left|];reflexivity. }
destruct Find as(spec & In & E).
destruct(Ybg s msg _ _ spec W In)as(pre & q & post & Eq & (_ & Sq) & _).
assert(Iq:List.In q warm)by(rewrite Eq;apply in_elt).
rewrite E in Sq.
assert(r=q)by(apply(Ya6 s hp hp r q(proj1 Tr)(proj1(proj1 Gr q(in_or_app _ _ _(or_intror Iq)))));congruence).
now subst r. }
apply Keep;right;right;right;exists r,b,len;split;[apply in_or_app;now right|split;[right;now left|auto]].
Qed.

Theorem YbnU {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm:
Yf5 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->Yo t stop ->w2n hp<=w2n stop ->
memaddrs t=memaddrs s ->be t=be s ->YI3 s bs tx msg ->
(forall a,Ya05 s bs tx msg old fresh warm a ->memory t a=memory s a) ->YI3 t bs tx msg.
Proof.
intros Lay P Grow D B(Cache & Idx & Aa & Ak)K.
destruct(YlFl s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm Lay(proj1 Lay)P Grow Cache Idx D B K)as(C & I).
split;[exact C|split;[exact I|split]].
- exact(Yhlt s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm 152 Lay P Grow D B(or_introl eq_refl)Aa K).
- exact(Yhlt s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm 160 Lay P Grow D B(or_intror(or_introl eq_refl))Ak K).
Qed.
End Qazm.

Module QbXy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qar Qaq Qbm QY QT.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).

Import QaG QaA.
Local Abbreviation setter := (Yh guestFn_htab_set).
Import QaLh.
Import Qazm QaNl QzN QdL Qr3 Qbf.
Import SourceSemantics.
Import QN QY.
Local Opaque evaluate Yi.
Definition YgS5 {F}(s:state 64 F)bs pl rows n bo arr tx log builder fence first old fresh warm b len:=
YR bs pl rows n bo arr tx log builder fence first b len \/
exists q,List.In q((old++fresh)++warm) /\Yhlu s tx old warm q /\YV q b len.

Lemma YbOd {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm prior inners tab:
Yf5 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
YtL s bs pl rows n bo arr tx log builder msg fence first inners ->
(forall p,YfM prior p ->exists q,List.In q inners /\Yv q=p) ->
((exists off,List.In off[16;32;48;64] /\Yj s tx off=Word tab) \/YfM prior tab) ->
exists r,Yv r=tab /\Ybb s hp r /\
Yat(YgS5 s bs pl rows n bo arr tx log builder fence first old fresh warm)r.
Proof.
intros Lay Ext Cv[(off & Ioff & Slot)|Rg].
- destruct(YUJ off Ioff)as(spec & Tin & Mut & Eq);subst off.
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Tx & _ & Gr & ND & _).
destruct(Ybg s tx _ _ spec Tx Tin)as(pre & item & post & Fresh & ((_ & Sl) & _)).
rewrite Slot in Sl;injection Sl as ->.
assert(I:List.In item((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Fresh;apply in_elt).
exists item;split;[reflexivity|split;[exact(proj1(proj1 Gr item I))|]].
intros b len c k[Own|(q & J & Peer & Seg)]Hit;[exact(proj2(proj1 Gr item I)b len c k Own Hit)|].
refine(proj2 Gr item q I J _ b len c k Seg Hit).
pose proof ND as Nd;rewrite map_app in Nd;apply NoDup_app_remove_r in Nd;rewrite map_app in Nd;apply NoDup_app_remove_l in Nd.
assert(Ne:List.In q(old++pre++post++warm) ->Yv item<>Yv q).
{ assert(L:(old++fresh)++warm=(old++pre)++item::(post++warm))by(rewrite Fresh;repeat rewrite <-app_assoc;reflexivity).
rewrite L,map_app in ND;cbn[map]in ND.
intros In E;apply(List.NoDup_remove_2(map Yv(old++pre))(map Yv(post++warm))(Yv item)ND).
rewrite <-map_app,E;apply in_map;rewrite <-app_assoc;exact In. }
destruct Peer as[O|[W|(i & Off & Same)]].
+ apply Ne;apply in_or_app;now left.
+ apply Ne;repeat(apply in_or_app;right);exact W.
+ intros SameAddr;apply(Yb31 s tx fresh spec(Yv item)i Tx Nd Tin Mut Slot Off);now rewrite SameAddr.
- destruct(Cv tab Rg)as(r & I & Addr).
destruct(YBL s bs pl rows n bo arr tx log builder msg fence first inners r Ext I hp old fresh warm Lay)as(R & A).
exists r;split;[exact Addr|split;[exact R|]].
intros b len c k[Own|(q & J & _ & Seg)]Hit;apply(A b len c k);[left;exact Own|exact Hit|right;exists q;auto|exact Hit].
Qed.

Lemma YdRG {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm a:
Yf5 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
Ya05 s bs tx msg old fresh warm a ->
exists b len,YgS5 s bs pl rows n bo arr tx log builder fence first old fresh warm b len /\
88<=w2n b /\24<=len /\w2n b+len<=w2n hp /\YA b len a.
Proof.
intros Lay D;pose proof Lay as(_ & _ & _ & _ & _ & FM & MF & _ & _ & _ & _ & _ & _ & Gr & _ & Bounds).
destruct D as[B|[T|[M|(q & b & len & J & Peer & Seg & C)]]].
- assert(O:YR bs pl rows n bo arr tx log builder fence first bs 80)by(left;left;left;auto).
exists bs,80;destruct(Bounds _ _ O)as(L & K & U);exact(conj(or_introl O)(conj L(conj K(conj U B)))).
- assert(O:YR bs pl rows n bo arr tx log builder fence first tx 72)by(left;right;auto).
exists tx,72;destruct(Bounds _ _ O)as(L & K & U);exact(conj(or_introl O)(conj L(conj K(conj U T)))).
- assert(O:YR bs pl rows n bo arr tx log builder fence first fence(w2n first-w2n fence))by(right;auto).
exists fence,(w2n first-w2n fence);destruct(Bounds _ _ O)as(L & K & U).
refine(conj(or_introl O)(conj L(conj K(conj U _))));unfold YA in *;lia.
- pose proof(proj1(proj1 Gr q J))as(L & W & Wide & Rep).
destruct(Ycu s hp _ _ _ _ Rep L Wide b len Seg)as(Lb & Ln & Eb).
exists b,len;split;[right;exists q;auto|exact(conj Lb(conj Ln(conj Eb C)))].
Qed.
End QbXy.

Module QbJC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qar Qaq Qad QZ QY QQ QU QT.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).

Import QaG.
Local Abbreviation setter := (Yh guestFn_htab_set).
Import Qazm QuV Qr3 QwO Qk2 Qj8 QkQ Qjo Ql2.
Import SourceSemantics.
Import QN QQ QY QZ Qad.
Local Opaque evaluate Yi.
Import Qac QbXy.
Import QrT QeR Qb2V.
Lemma Ydjg {F}(s t:state 64 F)bs tx msg:
Yl t=Yl s ->YI3 s bs tx msg ->YI3 t bs tx msg.
Proof.
intros Fr(C & I & A & K).
split;[exact(Yxr s t _ _ C(f_equal(@globals 64 F)Fr)(f_equal(@memaddrs 64 F)Fr)(f_equal(@be 64 F)Fr)(f_equal(@memory 64 F)Fr))|].
exact(conj(YdD s t bs tx Fr I)(conj(YbnR s t msg 152 Fr A)(YbnR s t msg 160 Fr K))).
Qed.

Theorem Yecm {F}(w en fin:state 64 F)bs pl rows n bo arr tx log address builder msg fence first prior tab count key rv:
YqY w bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior ->
Yl en=Yl(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w)) ->
mapped en ->YI3 w bs tx msg ->
((exists off,List.In off[16;32;48;64] /\Yj en tx off=Word tab) \/YfM prior tab) ->
Ya en(strlit "t")tab ->Ya en(strlit "key")key ->
(evaluate(Yh guestFn_htab_del,en)=(Some(panSem.Return rv),fin) \/
(exists value,Ya en(strlit "value")value /\evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return rv),fin))) ->
YI3 fin bs tx msg /\(forall i,i=152 \/i=160 ->Yj fin msg i=Yj w msg i).
Proof.
intros(_ & L & _ & _ & _ & _ & (hp & old & fresh & warm & Lay) & _ & Ext & Cv)Frame M Reads Tr T K Run.
pose proof Lay as(H & Al & Lim & BsTx & TxF & FM & MF & FH & _).
assert(Mem:memory en=memory w)by exact(f_equal(@memory 64 F)Frame).
assert(Dom:memaddrs en=memaddrs w)by exact(f_equal(@memaddrs 64 F)Frame).
assert(Byt:be en=be w)by exact(f_equal(@be 64 F)Frame).
assert(Gl:globals en=globals w |+(journal_key,ValWord(count-n2w 1)%w))by exact(f_equal(@globals 64 F)Frame).
assert(Hen:Yo en hp)by(unfold Yo in *;rewrite Gl,FLOOKUP_UPDATE;exact H).
unfold Yj in Tr;rewrite Mem in Tr.
destruct(YbOd w bs pl rows n bo arr tx log builder msg fence first hp old fresh warm prior L tab
Lay Ext Cv Tr)as(r & Addr & Ready & Apart).
assert(Rs:Ybb en hp r).
{ destruct Ready as(Base & Width & Wide & Content);split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Ylh w en hp hp _ _ _(table_lanes r)_ Content(N.le_refl _)Width eq_refl Dom Byt).
intros;now rewrite Mem. }
rewrite <-Addr in T.
assert(Keep:forall a,Ya05 w bs tx msg old fresh warm a ->memory fin a=memory w a).
{ intros a A;rewrite <-Mem.
destruct(YdRG w bs pl rows n bo arr tx log builder msg fence first hp old fresh warm a Lay A)
as(b & len & R & Low & Sz & End & C).
destruct Run as[Del|(value & V & SetRun)].
- apply(Yu7 en fin r hp rv Rs(proj1 M)T Del).
intros(c & k & Hit & Cont);pose proof(Apart b len c k R Hit);unfold YS,YA in *;lia.
- apply(YF4 en fin hp r key value rv a Rs Hen Lim M T K V SetRun).
exists b,len;exact(conj Low(conj Sz(conj End(conj(proj1(YeZ _ r)Apart b len R)C)))). }
split.
- destruct Run as[Del|(value & V & SetRun)].
+ destruct(evaluate_invariants _ _ _ _ Del)as(D & _ & B & _).
assert(P:Yo fin hp)by(unfold Yo;rewrite(QkQ.delete_global_read en fin(strlit "heap_ptr")rv ltac:(cbn;tauto)(proj1 M)Del);exact Hen).
exact(YbnU w fin bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm Lay P(N.le_refl _) (eq_trans D Dom)(eq_trans B Byt)Reads Keep).
+ destruct(evaluate_invariants _ _ _ _ SetRun)as(D & _ & B & _).
destruct(Yoy en fin hp rv M Hen Al Lim SetRun)as(_ & top & P & _ & Span).
exact(YbnU w fin bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm Lay P(proj1 Span) (eq_trans D Dom)(eq_trans B Byt)Reads Keep).
- intros i J;unfold Yj;apply Keep;right;right;left;unfold YA;pose proof(w2n_lt hp);destruct J as[->| ->];rewrite Yq by lia;lia.
Qed.
End QbJC.

Module Qpa.
Import Qbb7 QaMV Qa5r Qan.
Import QalQ.
Import Qbwn.
Import QaS QhU QkQ.
Import Qb9 Qb2W QaR.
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
Import QN QQ Qtj Qas QT QaJM Q9R Qni QdO.
Open Scope N_scope.
Local Opaque Yi evaluate.


Import QY QU Qac QuV QaKA QQO QrK QaD QBQ Qaoq QaA Qr2 QHP Qdf Qi8 QJ Qj8 Qep.
Import Qcd QFW QEF Qar Qad Qr3.
Import QaNl QcXN QcXO Qch3.
Import Qae QxQ Qim Qjo QkQ Qaq QaR Qa2.
Definition YjD {F}(x y:state 64 F):=
(forall a,w2n Yy<=w2n a ->memory y a=memory x a) /\
(forall k,List.In k[strlit "ev";strlit "cur_cont";strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "evm_empty"] ->
FLOOKUP(globals y)k=FLOOKUP(globals x)k) /\memaddrs y=memaddrs x /\
(forall low,YaG low(globals x) ->YaG low(globals y)).

Lemma Ymc {F}(s t:state 64 F):Yl t=Yl s ->YjD s t.
Proof.
intros Same;split.
- intros a _;exact(f_equal(fun z:state 64 F=>memory z a)Same).
- split;[intros k _;exact(f_equal(fun z:state 64 F=>FLOOKUP(globals z)k)Same)|].
split;[exact(f_equal(@memaddrs 64 F)Same)|].
now rewrite(f_equal(@globals 64 F)Same:globals t=globals s).
Qed.
Lemma Yn3 {F}(s t u:state 64 F):YjD s t ->YjD t u ->YjD s u.
Proof.
intros(A & B & Dom & Mono)(C & D & Dom2 & Mono2);split;[intros a L;rewrite(C a L);exact(A a L)|].
split;[intros k K;rewrite(D k K);exact(B k K)|].
split;[now rewrite Dom2|intros low P;exact(Mono2 low(Mono low P))].
Qed.
Import Qazm QbJC.
Definition Yqj {F}(x y:state 64 F)bs tx msg:=
YI3 x bs tx msg ->YI3 y bs tx msg /\
(forall i,i=152 \/i=160 ->Yj y msg i=Yj x msg i).
Lemma Yx8 {F}(x y:state 64 F)bs tx msg:
Yl y=Yl x ->Yqj x y bs tx msg.
Proof.
intros Same R;split;[exact(Ydjg x y bs tx msg Same R)|].
intros i _;unfold Yj;now rewrite(f_equal(@memory _ _)Same:memory y=memory x).
Qed.
Lemma YyU {F}(x y z:state 64 F)bs tx msg:
Yqj x y bs tx msg ->Yqj y z bs tx msg ->Yqj x z bs tx msg.
Proof.
intros A B R;destruct(A R)as(Ry & K);destruct(B Ry)as(Rz & L).
split;[exact Rz|intros i I;now rewrite(L i I),(K i I)].
Qed.
Section Restore.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@YgG F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Lemma Yci(s t:state 64 F):Yl t=Yl s ->G s ->G t.
Proof.
intros Same(Pair & Order);split.
- eapply YaFA;[exact Same|exact Pair].
- exact(YclB bs pl bo msg tx head s t(f_equal(@memory _ _)Same)Order).
Qed.


Definition YlFr(en:state 64 F)prior(tab key:word 64):Prop:=
exists hp r,Yo en hp /\Yv r=tab /\YaM en hp r /\YV5 hp r key /\
((exists off,List.In off[16;32;48;64] /\Yj en tx off=Word tab) \/
(YfM prior tab /\Yas r=32 /\w2n packet+96<=w2n tab)).

Lemma Yc8D(w en:state 64 F)count prior tab key:
YqY w bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior ->
YPF(w2n packet+96)prior ->FLOOKUP(globals w)journal_key=Some(ValWord count) ->
w2n(count-n2w 1)%w<w2n count ->
Yj w(YgA log(count-n2w 1)%w)0=Word tab ->
Yj w(YgA log(count-n2w 1)%w)8=Word key ->
Yvx w tx address prior tab key ->
Yl en=Yl(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w)) ->
YlFr en prior tab key.
Proof.
intros(n0 & L & N & _ & (hp & outer & members & Reg & _ & Id & Dir & _ & Keys & Inner) & _ & _ & OH & _)
Floor Count Lt Tab Key Known Frame.
rewrite Count in N;injection N as <-.
destruct Dir as(_ & Slot & _ & _ & H & _ & _ & _ & (Ro & _ & Rows & _) & _).
assert(Mem:memory en=memory w)by exact(f_equal(@memory _ _)Frame).
assert(Dom:memaddrs en=memaddrs w)by exact(f_equal(@memaddrs _ _)Frame).
assert(Be:be en=be w)by exact(f_equal(@be _ _)Frame).
assert(Hp:Yo en hp).
{ unfold Yo;rewrite(f_equal(@globals _ _)Frame:globals en=globals(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w))).
unfold set_global;cbn[set_globals globals];rewrite FLOOKUP_UPDATE;exact H. }
assert(Region:forall r,Ykv w log(w2n count)hp r ->Yv r=tab ->YV5 hp r key).
{ intros r R Eq;destruct(R _ Lt ltac:(now rewrite Eq))as(k & K & Gk);rewrite Key in K;injection K as <-;exact Gk. }
destruct Known as[(off & I & _ & Sl)|[Eq|Rg]].
- destruct(OH hp count H Count off I)as(r & Sr & Tr & _ & Hist).
assert(Er:Yv r=tab)by(rewrite Sl in Sr;now injection Sr).
exists hp,r;split;[exact Hp|split;[exact Er|split;[exact(Yhs w en hp r Mem Dom Be Tr)|split;[exact(Region r Hist Er)|]]]].
left;exists off;split;[cbn in I|-*;tauto|unfold Yj;rewrite Mem;exact Sl].
- assert(Er:Yv outer=tab)by congruence.
exists hp,outer;split;[exact Hp|split;[exact Er|split;[exact(Yhs w en hp outer Mem Dom Be Ro)|split;[exact(Region outer Keys Er)|]]]].
left;exists 32;split;[cbn;auto|unfold Yj;rewrite Mem,<-Er;exact(proj2 Slot)].
- destruct(proj2(Reg tab)Rg)as(r & Ir & Er & Width).
exists hp,r;split;[exact Hp|split;[exact Er|split;[exact(Yhs w en hp r Mem Dom Be(proj1(Rows r Ir)))|split;[exact(Region r(proj2(Inner r Ir))Er)|]]]].
right;exact(conj Rg(conj Width(Floor tab Rg))).
Qed.

 
Theorem Y7j(x ep:state 64 F):
mapped x ->G x ->Live x ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
88<=w2n log ->w2n tx+72<=w2n address ->
evaluate(Qep.epilogue_call,x)=(None,ep) ->(G ep /\Yb1 x ep bs tx msg fence first) /\YjD x ep /\Yqj x ep bs tx msg /\YbxP x ep bs tx msg fence first log /\YHF x ep log.
Proof.
intros M Gx Lx Fit Before After Low Ord Run.
destruct(Y7I x ep(proj1 M)Run)as[Fr|(e & last & sw & Fe & Snap & ArgSnap & W & Stop & Fl)].
- exact(conj(conj(Yci x ep Fr Gx)(Ya1 x ep bs tx msg fence first Fr))(conj(Ymc x ep Fr)(conj(Yx8 x ep bs tx msg Fr)(conj(Yhlx x ep bs tx msg fence first log Fr)(pass_frame x ep log Fr))))).
- enough(End:(G last /\Yb1 x last bs tx msg fence first) /\YjD x last /\Yqj x last bs tx msg /\YbxP x last bs tx msg fence first log /\YHF x last log).
{ destruct End as((Gt & Pres) & Prot & R & Words & Pass).
exact(conj(conj(Yci last ep Fl Gt)(YeA x last ep bs tx msg fence first Pres(Ya1 last ep bs tx msg fence first Fl)))(conj(Yn3 x last ep Prot(Ymc last ep Fl))
(conj(YyU x last ep bs tx msg R(Yx8 last ep bs tx msg Fl))(conj(YbAz x last ep bs tx msg fence first log Fl Words)(Yaba x last ep log Fl Pass))))). }
pose proof(Yci x e Fe Gx)as Ge.
assert(Me:mapped e)by(change(mapped(Yl e));rewrite Fe;exact M).
destruct(Yxi bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)x e Fe Lx)
as(prior & (rn & L & N & Cap & Dir & Hist & Rt & O & Ext & Cv) & Floor).
assert(Regs:YR bs pl rows n bo arr tx log builder fence first log YH).
{ left;left;right;right;right;left;right;split;reflexivity. }
enough(Post:mapped last /\(G last /\Yb1 x last bs tx msg fence first) /\YjD x last /\Yqj x last bs tx msg /\YbxP x last bs tx msg fence first log /\YHF x last log)by exact(proj2 Post).
pose proof(Ymc x e Fe)as Pe.
pose proof(Yx8 x e bs tx msg Fe)as Re.
pose proof(Ya1 x e bs tx msg fence first Fe)as PeR.
pose proof(Yhlx x e bs tx msg fence first log Fe)as BaseWords.
pose proof(pass_frame x e log Fe)as BasePass.
clear Stop Fl.
induction W as[|w wv r u Wi IH Guard Nz Tick B Rr];[auto 8|].
destruct IH as(Mw & (Gw & Pres) & Pw & Rw & KeepW & PassW).
pose proof(Yak2 e w tx first log(n2w 0)address prior rn bs pl rows n bo arr builder msg fence first L
Me ltac:(lia)Ord Low Cap N Dir Hist Regs Before After Rt O Ext Cv Wi)as LiveW.
pose proof LiveW as(count & Lw & Count & CapW & (hp & outer & members & _ & _ & _ & (_ & _ & _ & _ & _ & _ & Jl & _) & _) & Targets & _).
assert(Rn:r=None).
{ destruct Rr as[->| ->];[reflexivity|exfalso;pose proof(YfQ journal_body eq_refl _ _ _ B)as Flow;cbn in Flow;contradiction]. }
subst r.
split;[exact(YP _ _ _ _ B Mw)|].
destruct(Yaj1 w wv Guard Nz)as(snap & m & _ & Found & Pos).
rewrite Count in Found;injection Found as <-.
destruct(YbxS(dec_clock w)u log count(proj1 Mw)Jl Count ltac:(lia)B)as(en & fin & rv & T & K & FrEn & FrU & Branch).
assert(Lt:w2n(count-n2w 1)%w<w2n count)by(rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n count);lia);change(w2n count-1<w2n count);lia).
destruct(Targets _ Lt)as(tab & key & old & Tab & Key & Val0 & Known).
change(FLOOKUP(locals en)(strlit "t")=Some(Val(Yj w(YgA log(count-n2w 1)%w)0)))in T.
change(FLOOKUP(locals en)(strlit "key")=Some(Val(Yj w(YgA log(count-n2w 1)%w)8)))in K.
rewrite Tab in T;rewrite Key in K.
assert(Men:mapped en)by(change(mapped(Yl en));rewrite FrEn;exact Mw).
assert(Gen:G en).
{ eapply Yci;[exact FrEn|].
eapply YuC;[exact Mw|reflexivity|reflexivity| | |intros;reflexivity|].
- intros k InK;unfold Yie,Ylu in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;unfold set_global;cbn[set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity.
- unfold set_global;cbn[set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity.
- exact Gw. }
pose proof(Yc8D w en count prior tab key LiveW Floor Count Lt Tab Key Known FrEn)as Target.
split.
2:{ split.
2:{ split.
2:{ split.
2:{ apply(Yaba x fin u log FrU).
intros b len extra Lo Sz FitB Gr.
destruct(PassW b len extra Lo Sz FitB Gr)as(GrW & Keep).
destruct Target as(h & rr & Hh & Addr & Row & Zone & _).
pose proof(proj1(proj1 Gx))as(h0 & os & fs & ws & P0 & _ & Lim0 & _).
destruct(proj2(proj2(proj2 Pw))(w2n h0)(ex_intro _ h0(conj P0(conj(N.le_refl _)Lim0))))as(hw & Hw & Lhw & _).
assert(Hen:Yo en hw).
{ unfold Yo;rewrite(f_equal(@globals _ _)FrEn:globals en=globals(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w))).
unfold set_global;cbn[set_globals globals];rewrite FLOOKUP_UPDATE;exact Hw. }
assert(hw=h)by(unfold Yo in Hen,Hh;rewrite Hh in Hen;now injection Hen);subst hw.
pose proof(proj1(proj1 Gen))as(h1 & os1 & fs1 & ws1 & P1 & _ & _ & _ & TxEnd & FM & MF & FH & _).
assert(h1=h)by(unfold Yo in P1,Hh;rewrite Hh in P1;now injection P1);subst h1.
destruct(YeCN w en fin log b len extra tab count h rr key rv GrW Lo Sz
ltac:(pose proof(FitB h0 P0);lia)Low ltac:(lia)Count CapW Lt Tab FrEn Men Hh Addr Row Zone T K
ltac:(destruct Branch as[(At & Eval)|(At & Eval & Value)];[now left|right];
exists old;split;[unfold Ya;rewrite Value;change(Yj(dec_clock w))with(Yj w);now rewrite Val0|exact Eval]))
as(GrF & Wf).
split;[exact GrF|intros a A;rewrite(Wf a A);exact(Keep a A)]. }
apply(YbAz x fin u bs tx msg fence first log FrU).
intros owns Rx b len Ob Clear a A.
pose proof(YdNe w en bs tx msg fence first count FrEn owns(Pres owns Rx))as Ren.
rewrite <-(KeepW owns Rx b len Ob Clear a A).
rewrite <-(f_equal(@memory 64 F)FrEn:memory en=memory w).
destruct Target as(h & rr & Hh & Addr & Row & Zone & Which).
refine(YlFn en fin bs tx msg fence first owns b len tab key rv h rr Ren Ob Men Hh Addr Row _ T K _ a A).
- destruct Which as[Slot|(Registered & Width & High)];[now left|].
destruct(classic(exists off,List.In off[16;32;48;64] /\Yj en tx off=Word tab))as[Yes|No];[now left|right].
exact(Clear e w en sw count h rr wv Fe Snap ArgSnap Wi Guard Nz Count FrEn ltac:(now rewrite Addr)Hh Row Width ltac:(now rewrite Addr)).
- destruct Branch as[(At & Eval)|(At & Eval & Value)];[now left|right].
exists old;split;[unfold Ya;rewrite Value;change(Yj(dec_clock w))with(Yj w);now rewrite Val0|exact Eval]. }
refine(YyU x fin u bs tx msg _(Yx8 fin u bs tx msg FrU)).
apply(YyU x w fin bs tx msg Rw);intro R.
refine(Yecm w en fin bs pl rows n bo arr tx log address builder msg fence first prior tab count key rv
LiveW FrEn Men R _ T K _).
- destruct Target as(h & rr & Hh & Addr & Row & Zone & [Slot|(Registered & _)]).
+ now left.
+ now right.
- destruct Branch as[(At & Eval)|(At & Eval & Value)];[now left|right].
exists old;split;[unfold Ya;rewrite Value;change(Yj(dec_clock w))with(Yj w);now rewrite Val0|exact Eval]. }
refine(Yn3 x fin u _(Ymc fin u FrU)).
apply(Yn3 x en fin).
- apply(Yn3 x w en Pw).
refine(Yn3 w(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w))en _(Ymc _ _ FrEn)).
split;[intros;reflexivity|].
split.
2:{ split;[reflexivity|intros low(p & P & Bound);exists p;split;[|exact Bound]].
unfold set_global;cbn[set_globals globals];rewrite FLOOKUP_UPDATE;exact P. }
intros k I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];unfold set_global;cbn[set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity.
- destruct Target as(h & rr & Hh & Addr & Row & _).
pose proof(proj1(proj1 Gen))as(h0 & os & fs & ws & P0 & _ & Lim & _).
assert(h=h0)by(unfold Yo in Hh,P0;rewrite Hh in P0;now injection P0);subst h0.
rewrite <-Addr in T.
split;[|split].
3:{ destruct Branch as[(At & Eval)|(At & Eval & Value)];split.
- exact(proj1(evaluate_invariants _ _ _ _ Eval)).
- intros low(p & P & Bound);exists p;split;[|exact Bound].
rewrite(delete_global_read en fin(strlit "heap_ptr")rv ltac:(cbn;auto)(proj1 Men)Eval);exact P.
- exact(proj1(evaluate_invariants _ _ _ _ Eval)).
- intros low Alloc;exact(YF6 low en fin _ Men Alloc Eval Logic.I). }
all:destruct Branch as[(At & Eval)|(At & Eval & Value)].
+ intros a A;apply(Yu7 en fin rr h rv(proj1 Row)(proj1 Men)T Eval).
intros(c & len & Seg & C);pose proof(Yil en h rr c len Row Seg);unfold YA in C;lia.
+ assert(V:Ya en(strlit "value")old).
{ unfold Ya;rewrite Value;change(Yj(dec_clock w))with(Yj w);now rewrite Val0. }
exact(YJ9 en fin h rr key old rv(proj1 Row)Hh Lim Men T K V Eval).
+ intros k I;exact(YbD k _(Ybw k 10)(Yh guestFn_htab_del)
ltac:(destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity)en fin _(proj1 Men)Eval).
+ intros k I;exact(YbD k _(Ybw k 10)(Yh guestFn_htab_set)
ltac:(destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity)en fin _(proj1 Men)Eval). }
enough(End:G fin /\Yb1 en fin bs tx msg fence first).
{ split;[exact(Yci fin u FrU(proj1 End))|].
apply(YeA x w u bs tx msg fence first Pres).
apply(YeA w en u bs tx msg fence first(YdNe w en bs tx msg fence first count FrEn)).
exact(YeA en fin u bs tx msg fence first(proj2 End)(Ya1 fin u bs tx msg fence first FrU)). }
pose proof(Ypw en bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gen)))as RtEn.
destruct Branch as[(At & Eval)|(At & Eval & Value)].
+ destruct Target as(h & r0 & Hp & Addr & Row & _ & [(off & Ioff & Slot)|(Reg & Width & High)]).
* destruct(YUJ off Ioff)as(spec & Tin & Mut & Eq).
split.
exact(Yecr head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first spec tab rv
Men Gen Tin Mut ltac:(now rewrite Eq) (ex_intro _ h(ex_intro _ r0(conj Hp(conj Addr Row))))T Eval).
exact(YcNU en fin bs pl rows n bo arr tx log builder msg fence first spec tab rv
Men RtEn Tin ltac:(now rewrite Eq) (ex_intro _ h(ex_intro _ r0(conj Hp(conj Addr Row))))T Eval).
* exact(YftO head w en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first
address prior count tab rv Men Gen LiveW FrEn Reg ltac:(lia)T Eval).
+ assert(V:Ya en(strlit "value")old).
{ unfold Ya;rewrite Value;change(Yj(dec_clock w))with(Yj w);now rewrite Val0. }
pose proof Target as(h & r0 & Hp & Addr & Row & Zone & [TxSlot|(Reg & Width & High)]).
* destruct TxSlot as(off & Ioff & Slot).
destruct(YUJ off Ioff)as(spec & Tin & Mut & Eq).
split.
exact(Yecs head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first spec tab key old rv
Men Gen Tin Mut ltac:(now rewrite Eq) (ex_intro _ h(ex_intro _ r0(conj Hp(conj Addr(conj Row Zone)))))T K V Eval).
exact(Ye6D en fin bs pl rows n bo arr tx log builder msg fence first spec tab key old rv
Men RtEn Tin ltac:(now rewrite Eq) (ex_intro _ h(ex_intro _ r0(conj Hp(conj Addr(conj Row Zone)))))T K V Eval).
* exact(YftP head w en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first
address prior count tab key old rv Men Gen LiveW FrEn Reg ltac:(lia)T K V Eval).
Qed.
End Restore.
End Qpa.

Module Qb9A.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qbb QY QT QU QZ QnD QQ QbW Qjo QkQ QaG QaR QN Qaq Qar QaO Qad Qeu Qbm QaT QeE Qcd QcC.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Theorem YeRi {F}(s t:state 64 F)bs tx msg fence first(extra:word 64->N->Prop)row tab ret:
YZ s bs tx msg fence first extra ->extra bs 80 ->extra tx 72 ->Yau s ->
List.In row tx_rows ->Yj s tx(record_offset row)=Word tab ->mapped s ->
Ya s(strlit "t")tab ->evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->
Yau t.
Proof.
intros(hp & old & fresh & warm & H & Al & Limit & BsFit & TxBound & FloorM & MEnd & Top & Bs & Ts & Block & Tx & _ & All & ND & Range)
BlockOwn TxOwn Links Member Slot M T Run.
assert(TxFit:w2n tx+72<=w2n hp)by lia.
assert(Group:YcS s hp extra(old++fresh)).
{ split.
- intros r I;apply(proj1 All);apply in_or_app;now left.
- intros r q I J;apply(proj2 All);apply in_or_app;now left. }
destruct(Links bs tx Bs Ts)as(Floor & Fields & hb & br & Pb & Sb & Rb & Wb).
unfold Yo in Pb;rewrite H in Pb;injection Pb as <-.
destruct(Fields row Member)as(hr & item & Hi & Si & Live).
unfold Yo in Hi;rewrite H in Hi;injection Hi as <-.
assert(Arg:Ya s(strlit "t")(Yv item))by(congruence).
assert(InItem:List.In item(old++fresh)).
{ destruct(Ybg s tx _ _ row Tx Member)as(xs & q & ys & Eq & (Sl & _)).
assert(InQ:List.In q(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
assert(E:item=q)by(apply(Ya6 s hp hp item q(proj1 Live)
(proj1(proj1 Group q InQ)));pose proof(proj2 Sl);congruence).
now subst q. }
pose proof(Yu7 s t item hp ret(proj1 Live)(proj1 M)Arg Run)as Keep.
assert(W:forall b len x,extra b len ->YA b len x ->memory t x=memory s x).
{ intros b len x O C;apply Keep;intros(addr & size & Target & CellIn).
pose proof(proj2(proj1 Group item InItem)b len addr size O Target)as D.
unfold YS in D;unfold YA in *;lia. }
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(fun k I=>delete_global_read s t k ret I(proj1 M)Run)as Gl.
assert(P:Yo t hp)by(unfold Yo;rewrite Gl by(cbn;auto);exact H).
assert(Bt:FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs))by(rewrite Gl by(cbn;auto);exact Bs).
assert(Tt:FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx))by(rewrite Gl by(cbn;auto);exact Ts).
assert(Bframe:Yne s t bs 80).
{ split;[exact Dom|intros c C;apply(W bs 80 c);[exact BlockOwn|exact C]]. }
assert(Tframe:Yne s t tx 72).
{ split;[exact Dom|intros c C;apply(W tx 72 c);[exact TxOwn|exact C]]. }

destruct(evaluate_invariants _ _ _ _ Run)as(_ & _ & Byte & _).
assert(Next:forall r,List.In r(old++fresh) ->YaM s hp r ->
exists q,Yv q=Yv r /\Yas q=Yas r /\YaM t hp q).
{ intros r I Tr;exists r;split;[reflexivity|split;[reflexivity|]].
destruct(classic(Yv r=Yv item))as[Eq|Ne].
- assert(E:r=item)by(exact(Ya6 s hp hp r item(proj1 Tr)(proj1 Live)Eq)).
subst r;destruct(Yadt s t hp item ret(proj1 Live)(proj2 Live)(proj1 M)Arg Run)as(Deleted & New).
destruct(proj1 Live)as(Base & Width & Wide & _);exact(conj(conj Base(conj Width(conj Wide Deleted)))New).
- apply(Yed s t hp r Tr Dom Byte).
intros b len x Seg C;apply Keep;intros(addr & size & Target & CellIn).
pose proof(proj2 Group item r InItem I(not_eq_sym Ne)b len addr size Seg Target)as D.
unfold YS in D;unfold YA in *;lia. }
intros b u Bg Tg;rewrite Bt in Bg;injection Bg as <-;rewrite Tt in Tg;injection Tg as <-.
split;[|split].
- apply(Yhg s t tx Floor);intros spec I.
pose proof(transaction_field_fits spec I).
unfold Yj;apply(proj2 Tframe);unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros spec I;destruct(Fields spec I)as(hr & r & Pr & Sr & Tr).
unfold Yo in Pr;rewrite H in Pr;injection Pr as <-.
destruct(Ybg s tx _ _ spec Tx I)as(xs & q & ys & Eq & (Sl & _)).
assert(InQ:List.In q(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
assert(E:r=q)by(apply(Ya6 s hp hp r q(proj1 Tr)
(proj1(proj1 Group q InQ)));pose proof(proj2 Sl);congruence).
subst r;destruct(Next q InQ Tr)as(z & A & _ & Z).
exists hp,z;split;[exact P|split;[|exact Z]].
pose proof(transaction_field_fits spec I);rewrite A;unfold Yj in *;rewrite(proj2 Tframe);[exact Sr|].
unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- assert(Bin:List.In YaC(block_rows++[YaC]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybg s bs _ _ _ Block Bin)as(xs & q & ys & Eq & (Sl & _)).
assert(InQ:List.In q(old++fresh))by(apply in_or_app;left;rewrite Eq;apply in_elt).
assert(E:br=q)by(apply(Ya6 s hp hp br q(proj1 Rb)
(proj1(proj1 Group q InQ)));pose proof(proj2 Sb);
pose proof(proj2 Sl)as WordQ;change(Yj s bs 72=Word(Yv q))in WordQ;congruence).
subst br;destruct(Next q InQ Rb)as(z & A & Wz & Z).
exists hp,z;split;[exact P|split;[|exact(conj Z(eq_trans Wz Wb))]].
rewrite A;destruct Sb as(D & WordS);split;[now rewrite Dom|].
unfold Yj in *;rewrite(proj2 Bframe);[exact WordS|].
unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qb9A.

Module QOE.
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
Import Qs8.
Import QaP.
Import QbO.
Import asm.
Import Qoj Qdw.
Import QJM QcA.
Import QJD QG.
Import Qou QvJ QKk.
Import QlA Qao QnT.
Import QjZ QbD QKa QaC QY.
Import QdQ Qap QxT Qam.
Import QvP Qgg Qag QbK.
Import list.
Import QQ QEy QML QbF.
Import Qcz.
Import Qow QcW.
Import QCC Qky.
Import QQ2 Qjq QB2.
Import Qeh Qbi Qaa Qbj Qq1.
Import Qep.
Import Qca QM0 Qox QiT Qh8 Qag Qac QaC.

Import QaV.
Import Qce Qah Qbw QpY QbU Qkc.
Import Q7B Qok Qa1 Qbp QaK.
Import QahA QCW.

Import Qbr.
Import QCx.
Import QalZ.
Import Qal0.
Import Qamh QTS.
Import Qgx QamN.
Import Qbh QiV.
Import QgS QbV QoZ QcZ QjL Qeq Qbq Qap QaF Qak Qcc.
Import lemmas.
Import QKb Qhz.
Import Q21 QyE QuS Qm5 QB2.
Import QJ8.
Import Qqk.
Import QTm Qce Qs9.
Import Qa2 QOU ProtectedGlobal Q1C QBN QafL Q4S QBM Qag Qcc QBa.
Import Q3J QWu QbRC QFK Qayg.
Import Qwe Quv Qajm Q8c QdQ Qat QaX Qav Qoj.
Definition YCF:=match YbWS with DecCall _ _ _ _(Seq _(Seq _ q))=>q|_=>panLang.Skip end.
End QOE.

Module QalS.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import QT QN Qaa QJ QX9 Qkp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qpp.
Import QtS Qj6 Qjq QAU.
Import QOE QavI.
Theorem YbW1 {F}:@YCz F YCF.
Proof. apply(YfA3 _(@Yb9W F 24));vm_compute;reflexivity. Qed.
End QalS.

Module QOw.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import QT QN Qaa QJ QX9 Qkp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qpp.
Import QtS Qj6 Qjq QAU.
Lemma YhXm {F} f args key h:
@YCz F h ->@YCz F(panLang.Call(Some(None,Some(strlit "EvmErr",(key,h))))f args).
Proof.
intros Safe s t x C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|];[|discriminate E];destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,set_locals ls(dec_clock s)))as[[r|]z]eqn:B;[destruct r as[| | | |v|tag exn|evt]|];try discriminate E.
- destruct(negb _)in E;discriminate E.
- destruct(bool_decide(tag=strlit "EvmErr"))eqn:Tag in E.
+ destruct(FLOOKUP _ _)in E;[|discriminate E];destruct(_ && _)%bool in E;[|discriminate E].
exact(Safe(set_var key exn(set_locals(locals s)z))_ _(eq_trans(evaluate_code_invariant _ _ _ _ B)C)E).
+ injection E as Z _ _;subst tag;discriminate Tag.
Qed.
Definition Yact:=match YcjW with
|Dec _ _ _(panLang.Call(Some(_,Some(_,(_,h))))_ _)=>h|_=>panLang.Skip end.
Example create_handler_shape:YcjW=Dec(strlit "err")One(Const(n2w 0))
(panLang.Call(Some(None,Some(strlit "EvmErr",(strlit "err",Yact))))(strlit "create_finish")[Var Local(strlit "msg");Var Local(strlit "child")]).
Proof. reflexivity. Qed.
Example create_handler_safe:evm_error_free(evm_safe_callee 16)Yact=true /\
evm_error_free(evm_safe_callee 16)YXw=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Yelz {F}:@YCz F Yco.
Proof.
destruct failed_prefix_shape as(Outer & Snap & Cond);rewrite Outer;apply YcH4.
- rewrite Snap;apply YcH5;rewrite Cond;apply YcH4.
+ rewrite create_handler_shape;apply YcH5,YhXm.
exact(Yzt _(@YmM F 16)_(proj1 create_handler_safe)).
+ exact(Yzt _(@YmM F 16)_(proj2 create_handler_safe)).
- exact(Yzt _(@YmM F 16)panLang.Skip eq_refl).
Qed.
End QOw.

Module QnA.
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
Import QcP.
Import QmM Qk2 QzM Qjo QaG Qbf Qe0 QbV Qgr Qq3 ProtectedGlobal Qah.
Definition delete_family:=Ydv(List.map strlit["htab_find_leaf";"memeq"]).
Definition delete_keeps k:=forallb(Qah.entry_ok k delete_family)(functions guestAst) && keeps_key k delete_family(Yh guestFn_htab_del).
Lemma delete_globals_checked:List.forallb delete_keeps(List.map strlit["bs";"ts";"heap_ptr";"cur_cont"])=true.
Proof. vm_compute;reflexivity. Qed.
Lemma delete_global_read {F}(s t:state 64 F)k ret:List.In k(List.map strlit["bs";"ts";"heap_ptr";"cur_cont"]) ->
code s=Yi ->evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros I C E;pose proof delete_globals_checked as Check;rewrite forallb_forall in Check;specialize(Check k I).
apply Bool.andb_true_iff in Check as(Closed & Body);exact(Yao k delete_family Closed(_,s)C Body _ _ E).
Qed.
Import QR4 QBo QOY QcD QnD Qcd.
Import Qap QbW QgW QaEY QbA.
Import QaO8 QaR Qu7 QBQ Qr3 Qac0 Qx2 QaO.
Import Qld QCH QBf QFG QaAh.
Lemma Yxf {F}(s:state 64 F)bs tx hp msg fence first owns child floor a b:
YZ s bs tx msg fence first owns ->Yo s hp ->
YeH s floor child a b ->
Y8(memory s)child 168=Y8(memory s)msg 152 ->Y8(memory s)child 176=Y8(memory s)msg 160 ->
YeH s hp child a b.
Proof.
intros(h & old & fresh & warm & H & Al & Limit & Bsf & Txf & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Group & Unique & Bounds)Ptr C Ac St.
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as <-.
inversion Warm as[|? ? ? ? Ba Tail];subst;inversion Tail as[|? ? ? ? Bb End];subst;inversion End;subst.
destruct Ba as((_ & Sa) & _),Bb as((_ & Sb) & _).
cbn[record_offset]in Sa,Sb.
pose proof C as(Pa & Pb & Wa & Wb & Ra & Rb & _);rewrite Ac in Pa;rewrite St in Pb.
unfold Y8 in Pa,Pb;unfold Yj in Sa,Sb;rewrite Sa in Pa;rewrite Sb in Pb;cbn[theWord]in Pa,Pb.
lazymatch type of Pa with Yv a=Yv ?x=>set(account:=x)in * end.
lazymatch type of Pb with Yv b=Yv ?x=>set(storage:=x)in * end.
assert(Ia:List.In account((old++fresh)++[account;storage]))by(apply in_or_app;right;cbn;auto).
assert(Ib:List.In storage((old++fresh)++[account;storage]))by(apply in_or_app;right;cbn;auto).

assert(Aeq:a=account)by(exact(Ya6 s floor hp a account(proj1 Ra)(proj1(proj1 Group account Ia))Pa)).
assert(Beq:b=storage)by(exact(Ya6 s floor hp b storage(proj1 Rb)(proj1(proj1 Group storage Ib))Pb)).

destruct C as(P1 & P2 & W1 & W2 & L1 & L2 & Apart).
refine(conj P1(conj P2(conj W1(conj W2(conj _(conj _ Apart)))))).
- split;[rewrite Aeq;exact(proj1(proj1 Group account Ia))|exact(proj2 L1)].
- split;[rewrite Beq;exact(proj1(proj1 Group storage Ib))|exact(proj2 L2)].
Qed.


Import QF7 QaIJ Qj8 QaD QaF6 QaDo Qx2.
End QnA.

Module Q7W.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qap QZ QnA Qbf QsS QaR QgW Qld QbA Qad Qae.
Open Scope N_scope.
Definition YeF7 {F}(s:state 64 F)child:Prop:=exists bs tx msg fence first owns,
YZ s bs tx msg fence first owns /\Y8(memory s)child 168=Y8(memory s)msg 152 /\Y8(memory s)child 176=Y8(memory s)msg 160.
End Q7W.

Module QaoO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbF QY Qfc QdE Qre QaE Qcl QaQ QJ Qaf Qaa QiH Qbj Qa1 Qcy Qay QaH Qa5 Qb1 Qbq Qm3 QEw Qac QaB Qav Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qab Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import Parameters.
Import QGO Qoq QdN Qeg QGs Qqe Qup Qr9 Qcf QaG.
Import Qkl.
Import Qch QaU QcR QbG QbE.
Import QsD.
Import Qao Qax QaZ Qdy QOI Qcz Qeh QrO QbH.
Import Qjy QO5 QyG.
Import Qep Qdu Qca.
Import Qld Qei Qfo QdF QoX Qah Qce.
Import QOw QAU Qjq QRN Qbg Qbl.
Import QbV QOU Qbw ProtectedGlobal Qa2 Qak.
Import Qad QOE Qwe Qbs Qav QZ Qae QgW QVu QnG Qbc QC3 QaI QJ QaJ.
Import lemmas.
Import extra.
Local Definition deposit_copy_args:list(exp 64):=[Var Local(strlit "stored_code");Var Local(strlit "code");Var Local(strlit "n")].
Local Definition deposit_setcode_args:list(exp 64):=[panLang.Load One(Op asm.Add[Var Local(strlit "msg");Const(n2w 32)]);Var Local(strlit "stored_code");Var Local(strlit "n")].
Import alignment.
Import Qbo Q7W Qdl.

Import QcJ QjZ.
Definition Yck2 {F}(s en:state 64 F)(hp:word 64):=exists msg key,
Ya s(strlit "msg")msg /\Ya en(strlit "addr")key /\
(w2n(msg+n2w 32)%w+8<=w2n hp ->Yj s msg 32=Word key).

Theorem YgDk {F}(s t:state 64 F)hp n ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->
Ya s(strlit "n")n ->w2n n<=65536 ->
evaluate(YCF,s)=(Some(panSem.Return ret),t) ->
exists en fin value,reached YCF s(Yh guestFn_set_code)en /\
Ya en(strlit "code")hp /\Ya en(strlit "code_len")n /\
w2n hp+w2n n<=w2n Yy /\
table_heap_frame s en hp(Yaa hp(n+n2w 8)%w) /\
FLOOKUP(globals en)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") /\
FLOOKUP(globals en)(strlit "bal_idx_accts")=FLOOKUP(globals s)(strlit "bal_idx_accts") /\
evaluate(Yh guestFn_set_code,en)=(Some(panSem.Return value),fin) /\
Qac.Yl t=Qac.Yl fin /\Yck2 s en hp /\
(forall addr,w2n Yy<=w2n addr ->memory en addr=memory s addr).
Proof.
intros M Hp Fit Narg Small Run.
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _(reached_root _ _)Run)as(vs & body & ls & rt & val & z & last & Args & Look & AlAt & Al & At & Tail & ->).
change(extra.OPT_MMAP(eval s)[Op asm.Add[Var Local(strlit "n");Const(n2w 8)]]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Narg in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Al with evaluate(_,?st)=_=>destruct(YdK st z(n+n2w 8)%w val(proj1 M)ltac:(unfold Ya;cbn;rewrite ?(proj1 WORD_ADD_0);reflexivity)Al)as(p & Ptr & Grow & Limit & -> & Mem & G)end.
change(Yo s p)in Ptr;unfold Yo in Ptr,Hp;rewrite Hp in Ptr;injection Ptr as <-.
assert(Range:w2n hp+w2n n<=w2n Yy).
{ specialize(Grow Fit);rewrite Yq in Grow by(change(dimword 64)with 18446744073709551616;lia);lia. }
lazymatch type of Tail with evaluate(_,?st)=_=>set(c:=st)in Tail,At end.
change(evaluate(Seq(Call(Some(None,None))(strlit "memcpy")deposit_copy_args)(Seq(Call(Some(None,None))(strlit "set_code")deposit_setcode_args)(panLang.Return(Const(n2w 0)))),c)=(Some(panSem.Return ret),last))in Tail.
lazymatch type of Tail with evaluate(Seq ?q _,_)=_=>destruct(Ydl q _ _ _ _(YlT q eq_refl)Tail)as(u & Copy & Next)end.
lazymatch type of Next with evaluate(Seq ?q _,_)=_=>destruct(Ydl q _ _ _ _(YlT q eq_refl)Next)as(v & SetCall & End)end.
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Copy))as SetSeq.
pose proof(reached_child _ _ _ _ _ _ SetSeq(seq_left_run _ _ _))as CallAt.
destruct(YcW c u None _ _ Copy)as(bd & lc & sc & rv & copied & (vs & A & L & _) & Eval & Frame & Names).
assert(CodeAt:code c=Yi)by exact(YN _ _(proj1 M)_ _ At).
assert(Dst:Ya c(strlit "stored_code")hp)by(unfold c,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Nc:Ya c(strlit "n")n)by(unfold c,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Narg).
cbn[deposit_copy_args extra.OPT_MMAP eval]in A;rewrite Dst,Nc in A;destruct(FLOOKUP(locals c)(strlit "code"))as[src|]in A;[injection A as <-|discriminate A].
assert(Fc:FLOOKUP Yi(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_memcpy,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite CodeAt,Fc in L;destruct(_&&_)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Eval with evaluate(_,?st)=_=>pose proof(YVH st copied hp(w2n n)rv eq_refl ltac:(rewrite n2w_w2n;reflexivity)ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(pose proof(w2n_lt Yy);lia)Eval)as Outside end.
pose proof(evaluate_invariants _ _ _ _ Al)as(Dz & _ & Bz & _).
pose proof(evaluate_invariants _ _ _ _ Copy)as(Du & _ & Bu & _).
destruct(YcW u v None _ _ SetCall)as(bd & env & sh & value & fin & Ent & Body & Last & _).
pose proof(reached_child _ _ _ _ _ _ CallAt(called_run _ _ _ _ _ _ _ Ent))as Visit.
destruct Ent as(vs & A & L & Tick).
change(locals u=locals c)in Names;unfold deposit_setcode_args in A;cbn[extra.OPT_MMAP]in A.
destruct(eval u(panLang.Load One(Op asm.Add[Var Local(strlit "msg");Const(n2w 32)])))as[addr|]eqn:Read in A;[|discriminate A].
destruct(Yhm u _ _ Read)as(key & ->).
destruct(YJb u(strlit "msg")32 key Read)as(msg & Message & Cell).
cbn[eval]in A;rewrite Names,Dst,Nc in A;injection A as <-.
assert(Fs:FLOOKUP Yi(strlit "set_code")=Some([(strlit "addr",One);(strlit "code",One);(strlit "code_len",One)],(Yh guestFn_set_code,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(YN _ _(proj1 M)_ _ CallAt),Fs in L;destruct(_&&_)%bool in L;[injection L as <- <- <-|discriminate L].
assert(Gu:globals u=globals s |+ (strlit "heap_ptr",ValWord(Yaa hp(n+n2w 8)%w))).
{ assert(Eq:globals u=globals copied)by exact(f_equal(@globals _ _)Frame);rewrite Eq.
lazymatch type of Eval with evaluate(_,?st)=_=>rewrite(YMn st copied _ CodeAt Eval)end;exact G. }
assert(OutsideCopy:forall cell,w2n cell+8<=w2n hp \/ scratchStart<=w2n cell ->memory u cell=memory s cell).
{ intros cell Bound;assert(Eq:memory u cell=memory copied cell)by exact(f_equal(fun x:state 64 F=>memory x cell)Frame);rewrite Eq.
transitivity(memory c cell);[apply Outside;destruct Bound;[left;lia|right;change(w2n Yy)with scratchStart in Range;lia]|exact(f_equal(fun m=>m cell)Mem)]. }
assert(Heap:table_heap_frame s u hp(Yaa hp(n+n2w 8)%w)).
{ constructor.
- exact Hp.
- unfold Yo;rewrite Gu,FLOOKUP_UPDATE;reflexivity.
- unfold Yaa;apply aligned_align.
- specialize(Grow Fit);lia.
- rewrite Gu,FLOOKUP_UPDATE;reflexivity.
- rewrite Gu,FLOOKUP_UPDATE;reflexivity.
- transitivity(memaddrs c);[exact Du|exact Dz].
- transitivity(be c);[exact Bu|exact Bz].
- intros;apply OutsideCopy;auto. }
pose proof(YoG _ _ _ End)as ->.
eexists;exists fin,value;refine(conj Visit(conj eq_refl(conj eq_refl(conj Range(conj _(conj _(conj _(conj Body(conj Last(conj _ _)))))))))).
- eapply(Ya0K s u);[reflexivity|exact Heap].
- change(FLOOKUP(globals u)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts"));rewrite Gu,FLOOKUP_UPDATE;reflexivity.
- change(FLOOKUP(globals u)(strlit "bal_idx_accts")=FLOOKUP(globals s)(strlit "bal_idx_accts"));rewrite Gu,FLOOKUP_UPDATE;reflexivity.
- exists msg,key;split;[|split;[reflexivity|]].
+ unfold Ya in Message|-*;rewrite Names in Message;unfold c in Message;cbn[set_var set_locals locals]in Message;rewrite FLOOKUP_UPDATE in Message;exact Message.
+ intro Bound;unfold Yj in *;rewrite <-Cell;symmetry;apply OutsideCopy;auto.
- intros addr0 High;apply OutsideCopy;right;exact High.
Qed.

Theorem YgDj {F}(s t:state 64 F)hp n ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->
Ya s(strlit "n")n ->w2n n<=65536 ->
evaluate(YCF,s)=(Some(panSem.Return ret),t) ->
exists en fin value,reached YCF s(Yh guestFn_set_code)en /\
Ya en(strlit "code")hp /\Ya en(strlit "code_len")n /\
w2n hp+w2n n<=w2n Yy /\
table_heap_frame s en hp(Yaa hp(n+n2w 8)%w) /\
FLOOKUP(globals en)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") /\
FLOOKUP(globals en)(strlit "bal_idx_accts")=FLOOKUP(globals s)(strlit "bal_idx_accts") /\
evaluate(Yh guestFn_set_code,en)=(Some(panSem.Return value),fin) /\
Qac.Yl t=Qac.Yl fin /\Yck2 s en hp.
Proof.
intros M HP Max Narg Small Run.
destruct(YgDk s t hp n ret M HP Max Narg Small Run)
as(en & fin & v & At & Code & Len & Range & Heap & A & I & E & Last & Addr & _).
exists en,fin,v;auto 12.
Qed.
End QaoO.

Module Qub.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qbb QY Qjc QZ QbW Qbf QaR Qaq Qar QaO Qad Qeu Qbm QaT QeE Qcd QcC.
Open Scope N_scope.

Import lemmas.
Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Theorem YgCz {F}(s t:state 64 F)bs tx msg fence first hp stop owns packet bytes low:
YZ s bs tx msg fence first owns ->Yo s hp ->Yo t stop ->
w2n hp<=w2n stop ->(w2n fence<=w2n packet \/ (w2n bs+80<=w2n packet /\w2n packet+bytes<=w2n tx)) ->(owns packet bytes \/packet=hp) ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->
low<=w2n bs+72 ->(low=0 \/owns(n2w 88)(w2n bs+80-88)) ->
(forall a,low<=w2n a ->w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+bytes<=w2n a) ->memory t a=memory s a) ->
Yau s ->Yau t.
Proof.
intros(h & old & fresh & warm & H & Ah & Hi & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds)Ptr Stop Grow After Own BG TG Dom Byte Bound Prefix Write Links b u B U.
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as <-.
rewrite BG,Bs in B;injection B as <-;rewrite TG,Ts in U;injection U as <-.
destruct(Links bs tx Bs Ts)as(Order & Fields & hb & q & Pb & Sb & Rb & Wb).
assert(Row:forall base spec r,
(base=tx /\List.In spec tx_rows \/base=bs /\spec=YaC) ->
Yj s base(record_offset spec)=Word(Yv r) ->YaM s hp r ->
YaM t stop r).
{ intros base spec r Kind Slot Tr.
assert(Member:exists item,List.In item((old++fresh)++warm) /\
Yj s base(record_offset spec)=Word(Yv item)).
{ destruct Kind as[[-> I]|[-> ->]].
- destruct(Ybg s tx _ _ spec Tx I)as(pre & item & post & Eq & (_ & Sl) & _).
exists item;split;[apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt|exact Sl].
- assert(I:List.In YaC(block_rows++[YaC]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybg s bs _ _ _ Block I)as(pre & item & post & Eq & (_ & Sl) & _).
exists item;split;[apply in_or_app;left;apply in_or_app;left;rewrite Eq;apply in_elt|exact Sl]. }
destruct Member as(item & I & Cell).
destruct(proj1 Gr item I)as(Ready & Apart).
assert(Eq:item=r)by(apply(Ya6 s hp hp item r Ready(proj1 Tr));congruence).
subst item;apply(YpT t hp stop r Grow);apply(Yed s t hp r Tr Dom Byte).
intros x len a Seg[Low End];destruct Ready as(Base & Width & Wide & Live).
destruct(Ycu s hp _ _ _ _ Live Base Wide x len Seg)as(Lo & _ & Upper).
assert(Below:low<=w2n x).
{ destruct Prefix as[->|Guard];[lia|].
pose proof(Apart _ _ _ _ Guard Seg)as Away;unfold YS in Away.
change(w2n(n2w 88:word 64))with 88 in Away;lia. }
apply Write;[lia|lia|destruct Own as[O| ->];[|left;lia]].
specialize(Apart _ _ _ _ O Seg);unfold YS in Apart;lia. }
assert(Cells:forall spec,List.In spec tx_rows ->
Yj t tx(record_offset spec)=Yj s tx(record_offset spec)).
{ intros spec I;pose proof(transaction_field_fits spec I).
unfold Yj;apply Write;rewrite Yq by(pose proof(w2n_lt hp);lia);[lia|lia|destruct After as[Late|Early];[left|right];lia]. }
split;[exact(Yhg s t tx Order Cells)|split].
- intros spec I;destruct(Fields spec I)as(hr & r & Pr & Sr & Tr).
unfold Yo in Pr;rewrite Ptr in Pr;injection Pr as <-.
exists stop,r;split;[exact Stop|split;[now rewrite Cells|exact(Row tx spec r(or_introl(conj eq_refl I))Sr Tr)]].
- unfold Yo in Pb;rewrite Ptr in Pb;injection Pb as <-.
exists stop,q;split;[exact Stop|split].
+ destruct Sb as(D & Val);split;[now rewrite Dom|unfold Yj;rewrite Write;[exact Val| | |]];
rewrite Yq by(pose proof(w2n_lt hp);lia);[lia|lia|left;lia].
+ exact(conj(Row bs YaC q(or_intror(conj eq_refl eq_refl))(proj2 Sb)Rb)Wb).
Qed.

Theorem YMx {F}(s t:state 64 F)bs tx msg fence first hp stop owns packet bytes low:
YZ s bs tx msg fence first owns ->Yo s hp ->Yo t stop ->
w2n hp<=w2n stop ->(w2n fence<=w2n packet \/ (w2n bs+80<=w2n packet /\w2n packet+bytes<=w2n tx)) ->(owns packet bytes \/packet=hp) ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->
low<=w2n bs ->(low=0 \/owns(n2w 88)(w2n bs+80-88)) ->
(forall a,low<=w2n a ->w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+bytes<=w2n a) ->memory t a=memory s a) ->
Yau s ->Yau t.
Proof.
intros Group H T Grow Room Guard B G Dom Byte Low.
exact(YgCz s t bs tx msg fence first hp stop owns packet bytes low
Group H T Grow Room Guard B G Dom Byte(N.le_trans _ _ _ Low(N.le_add_r _ _))).
Qed.

Theorem YdLI {F}(s t:state 64 F)bs tx msg fence first hp stop owns packet bytes:
YZ s bs tx msg fence first owns ->Yo s hp ->Yo t stop ->
w2n hp<=w2n stop ->w2n fence<=w2n packet ->(owns packet bytes \/packet=hp) ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+bytes<=w2n a) ->memory t a=memory s a) ->
Yau s ->Yau t.
Proof.
intros Group H T Grow Room Guard B G Dom Byte Keep.
exact(YMx s t bs tx msg fence first hp stop owns packet bytes 0
Group H T Grow(or_introl Room)Guard B G Dom Byte(N.le_0_l _) (or_introl eq_refl) (fun a _=>Keep a)).
Qed.

Theorem YaJh {F}(s t:state 64 F)bs tx msg fence first hp stop owns packet bytes:
YZ s bs tx msg fence first owns ->Yo s hp ->Yo t stop ->
w2n hp<=w2n stop ->w2n msg+176<=w2n packet ->(owns packet bytes \/packet=hp) ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+bytes<=w2n a) ->memory t a=memory s a) ->
Yau s ->Yau t.
Proof.
intros Group H T Grow Room.
pose proof Group as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Low & _).
exact(YdLI s t bs tx msg fence first hp stop owns packet bytes Group H T Grow ltac:(lia)).
Qed.
End Qub.

Module QAv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QgD QT QU QalS Qbr QQ QOE QaoO QJ Qub QcU Qic QaR Qad Qbo Qmt QcC Qae.
Open Scope N_scope.

Lemma YsY {F}(s t:state 64 F)bs tx msg fence first owns h top:
YZ s bs tx msg fence first owns ->table_heap_frame s t h top ->
Yau s ->Yau t.
Proof.
intros Group[H T A S B G Dom Byte Keep].
pose proof Group as(h0 & os & fs & ws & Ptr & _ & _ & _ & _ & Fm & Ff & Fh & _).
pose proof(eq_trans(eq_sym Ptr)H)as E;injection E as ->.
exact(YaJh s t bs tx msg fence first h top owns h 0 Group H T
(proj1 S)ltac:(lia) (or_intror eq_refl)B G Dom Byte(fun a Bound _=>Keep a Bound)).
Qed.

Theorem Yj78 {F}(s t:state 64 F)bs pl rows count bo arr tx log buf ws dir floor msg fence first packet bytes owns(watch:word 64->Prop)n r:
let reg:=fun st=>Ybr st bs pl rows count bo arr tx log buf ws dir floor msg fence first owns packet bytes in
mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->
(forall a,watch a ->w2n a+8<=w2n packet) ->Ya s(strlit "n")n ->w2n n<=65536 ->
(forall en fin hp ret,reached YCF s(Yh guestFn_set_code)en ->
Ya en(strlit "code")hp ->Ya en(strlit "code_len")n ->
w2n hp+w2n n<=w2n Yy ->Yo s hp ->Yck2 s en hp ->reg en ->
evaluate(Yh guestFn_set_code,en)=(Some(panSem.Return ret),fin) ->
Yau en ->reg fin /\Yau fin /\forall a,watch a ->memory fin a=memory en a) ->
evaluate(YCF,s)=(r,t) ->YaU r ->reg s ->Yau s ->
reg t /\Yau t /\forall a,watch a ->memory t a=memory s a.
Proof.
intros reg M Owned Room Before Narg Small SetCode Run Flow Init Links.
destruct r as[[| | | |ret|tag err|event]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(YbW1 s t err(proj1 M)Run). }
2:{ exfalso;refine(YcNs _ _ _ _ _ s t _ Run);reflexivity. }
pose proof(proj1 Init)as(hp & os & fs & ws0 & Ptr & Al & Max & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
destruct(YgDj s t hp n ret M Ptr Max Narg Small Run)as(en & fin & v & At & Code & Len & Range & Heap & A & I & Exec & Last & Addr).
destruct(SetCode en fin hp v At Code Len Range Ptr Addr
(YgJ s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M Init Owned Room Heap A I)Exec(YsY s en bs tx msg fence first owns _ _(proj1 Init)Heap Links))as(Rt & L & W).
split;[exact(YfV fin t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Last Rt)|].
split;[exact(Yb8 fin t Last L)|].
intros a K;rewrite(f_equal(fun x=>memory x a)Last:memory t a=memory fin a),(W a K).
apply(table_older_words _ _ _ _ Heap);pose proof(Fits packet bytes Owned);pose proof(Before a K);lia.
Qed.
End QAv.

Module QbN6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qbb QY Qjc QZ Qa9 QbW QaG QaR QN Qaq Qar QaO Qad Qeu Qbm QaT QeE Qcd QcC.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

 
Definition YeRa {F}(s t:state 64 F)bs tx(extra:word 64->N->Prop):=
forall hp old fresh,Yo s hp ->
List.Forall2(YaP s bs)(block_rows++[YaC])old ->
List.Forall2(YaP s tx)tx_rows fresh ->
YcS s hp extra(old++fresh) ->
exists stop,Yo t stop /\w2n hp<=w2n stop /\
forall b len x,Ymx extra(old++fresh)b len ->YA b len x ->memory t x=memory s x.

Theorem YgCL {F}(s t:state 64 F)bs tx msg fence first(extra:word 64->N->Prop):
YZ s bs tx msg fence first extra ->extra bs 80 ->extra tx 72 ->Yau s ->
YZ t bs tx msg fence first extra ->
memaddrs t=memaddrs s ->be t=be s ->YeRa s t bs tx extra ->Yau t.
Proof.
intros(hp & old & fresh & warm & H & Al & Limit & BsFit & TxBound & FloorM & MEnd & Top & Bs & Ts & Block & Tx & _ & All & ND & Range)
BlockOwn TxOwn Links
(h2 & o2 & f2 & w2 & _ & _ & _ & _ & _ & _ & _ & _ & Bt & Tt & _)Dom Byte Frame.
assert(TxFit:w2n tx+72<=w2n hp)by lia.
assert(Group:YcS s hp extra(old++fresh)).
{ split.
- intros r I;apply(proj1 All);apply in_or_app;now left.
- intros r q I J;apply(proj2 All);apply in_or_app;now left. }
destruct(Links bs tx Bs Ts)as(Floor & Fields & hb & br & Pb & Sb & Rb & Wb).
unfold Yo in Pb;rewrite H in Pb;injection Pb as <-.
destruct(Frame hp old fresh H Block Tx Group)as(stop & P & Span & Keep).
assert(W:forall b len x,extra b len ->YA b len x ->memory t x=memory s x)
by(intros;apply(Keep b len x);[left;assumption|assumption]).
assert(Bframe:Yne s t bs 80).
{ split;[exact Dom|intros c C;apply(W bs 80 c);[exact BlockOwn|exact C]]. }
assert(Tframe:Yne s t tx 72).
{ split;[exact Dom|intros c C;apply(W tx 72 c);[exact TxOwn|exact C]]. }

assert(Next:forall r,List.In r(old++fresh) ->YaM s hp r ->
exists q,Yv q=Yv r /\Yas q=Yas r /\YaM t stop q).
{ intros r I Tr;exists r;split;[reflexivity|split;[reflexivity|]].
apply(YpT t hp stop r Span);apply(Yed s t hp r Tr Dom Byte).
intros b len x Seg InX;apply(Keep b len x);[right;exists r;exact(conj I Seg)|exact InX]. }
intros b u Bg Tg;rewrite Bt in Bg;injection Bg as <-;rewrite Tt in Tg;injection Tg as <-.
split;[|split].
- apply(Yhg s t tx Floor);intros spec I.
pose proof(transaction_field_fits spec I).
unfold Yj;apply(proj2 Tframe);unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros spec I;destruct(Fields spec I)as(hr & r & Pr & Sr & Tr).
unfold Yo in Pr;rewrite H in Pr;injection Pr as <-.
destruct(Ybg s tx _ _ spec Tx I)as(xs & q & ys & Eq & (Sl & _)).
assert(InQ:List.In q(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
assert(E:r=q)by(apply(Ya6 s hp hp r q(proj1 Tr)
(proj1(proj1 Group q InQ)));pose proof(proj2 Sl);congruence).
subst r;destruct(Next q InQ Tr)as(z & A & _ & Z).
exists stop,z;split;[exact P|split;[|exact Z]].
pose proof(transaction_field_fits spec I);rewrite A;unfold Yj in *;rewrite(proj2 Tframe);[exact Sr|].
unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- assert(Bin:List.In YaC(block_rows++[YaC]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybg s bs _ _ _ Block Bin)as(xs & q & ys & Eq & (Sl & _)).
assert(InQ:List.In q(old++fresh))by(apply in_or_app;left;rewrite Eq;apply in_elt).
assert(E:br=q)by(apply(Ya6 s hp hp br q(proj1 Rb)
(proj1(proj1 Group q InQ)));pose proof(proj2 Sb);
pose proof(proj2 Sl)as WordQ;change(Yj s bs 72=Word(Yv q))in WordQ;congruence).
subst br;destruct(Next q InQ Rb)as(z & A & Wz & Z).
exists stop,z;split;[exact P|split;[|exact(conj Z(eq_trans Wz Wb))]].
rewrite A;destruct Sb as(D & WordS);split;[now rewrite Dom|].
unfold Yj in *;rewrite(proj2 Bframe);[exact WordS|].
unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QbN6.

Module QbSK.
Import panLang.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QaA QT QU QzN QQ QbN6 QME Qjo Qmy Qh6 QkQ QaG QmP QaR QN Qaq Qar QhU Qad Qa4.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Abbreviation insert:=(Yh guestFn_htab_set).
Local Abbreviation del:=(Yh guestFn_htab_del).

Local Lemma YkxW {F}(s:state 64 F)hp r c k:
Ybb s hp r ->YV r c k ->88<=w2n c /\24<=k /\w2n c+k<=w2n hp.
Proof.
intros Row Seg;pose proof(YOw s hp r c k Row Seg)as B.
destruct Row as(Base & _ & Wide & (Min & _ & _ & _ & End & pos & next & live & slots & Lay & _)).
pose proof Lay as((TR & NR & OR) & KF & KN & _).
unfold YV,YJE,Ytq in Seg;unfold sourceBase in Base;
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];unfold YcT,Qar.table_stride in *;nia.
Qed.

Definition Yj77 {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first(body:prog 64):=
exists items r,YtL s bs pl rows n bo arr tx log builder msg fence first items /\
List.In r items /\Ya s(strlit "t")(Yv r) /\
(body=insert ->exists key value,Ya s(strlit "key")key /\Ya s(strlit "value")value).

Theorem YdLP {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first body ret:
let extra:=YR bs pl rows n bo arr tx log builder fence first in
YZ s bs tx msg fence first extra ->mapped s ->
(body=insert \/body=del) ->Yj77 s bs pl rows n bo arr tx log builder msg fence first body ->
evaluate(body,s)=(Some(panSem.Return ret),t) ->YeRa s t bs tx extra.
Proof.
intros extra(h & os & fs & ws & Lay)M Kind(items & r & Ext & InR & T & Args)Run hp old fresh Hp Block Tx Rows.
pose proof Lay as(H & Al & Lim & _ & _ & _ & _ & _ & _ & _ & Bo & To & _ & Group & _ & Range).
unfold Yo in H;rewrite Hp in H;injection H as <-.
assert(Ob:old=os).
{ apply(YuV s hp hp bs _ old os Block Bo);intros q Q.
- exact(proj1(proj1 Rows q ltac:(apply in_or_app;auto))).
- exact(proj1(proj1 Group q ltac:(apply in_or_app;left;apply in_or_app;auto))). }
assert(Ft:fresh=fs).
{ apply(YuV s hp hp tx _ fresh fs Tx To);intros q Q.
- exact(proj1(proj1 Rows q ltac:(apply in_or_app;auto))).
- exact(proj1(proj1 Group q ltac:(apply in_or_app;left;apply in_or_app;auto))). }
subst os fs.
destruct(YBL s bs pl rows n bo arr tx log builder msg fence first items r Ext InR hp old fresh ws Lay)as(Ready & Sep).
assert(Apart:Yat(Ymx extra(old++fresh))r).
{ intros b len c k Own Seg;apply(Sep b len c k);[|exact Seg].
destruct Own as[O|(q & Q & I)];[now left|right;exists q;split;[apply in_or_app;now left|exact I]]. }
destruct Kind as[->| ->].
- destruct(Args eq_refl)as(key & value & K & V).
destruct(YF6(w2n hp)s t _ M(ex_intro _ hp(conj Hp(conj(N.le_refl _)Lim)))Run Logic.I)
as(stop & P & Span & Max).
exists stop;split;[exact P|split;[exact Span|]].
intros b len x O C.
assert(Fit:88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ destruct O as[Own|(q & Q & Seg)];[exact(Range b len Own)|].
exact(YkxW s hp q b len(proj1(proj1 Rows q Q))Seg). }
destruct Fit as(Low & Width & Bound).
exact(YjU s t hp r key value ret Ready Hp Lim M T K V Run b len x Low Width Bound
(proj1(YeZ _ r)Apart b len O)C).
- exists hp;split.
+ unfold Yo;rewrite(delete_global_read s t(strlit "heap_ptr")ret ltac:(cbn;auto) (proj1 M)Run);exact Hp.
+ split;[lia|]. intros b len x O C;apply(Yu7 s t r hp ret Ready(proj1 M)T Run).
intros(addr & size & Target & CellIn).
pose proof(Apart b len addr size O Target)as D.
unfold YS in D;unfold YA in *;lia.
Qed.
End QbSK.

Module Qa9x.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qc4 QxM QiI QjO QgC QT Qah QU QdJ QzI QFN Qoi QQ QcgI QrC QDl QS6 Qamr Qk2 Qmy QF6 Qaf3 Qbf QaG Qaq Qar Ql2 Qad Qa4 Qcd Qae.
Open Scope N_scope.
Import finite_map.
Import panLang.


 
Definition YWv hp r key:Prop:=
(w2n Yy<=w2n key /\w2n key+Yas r<=dimword 64) \/YHW hp r key.

Lemma Ya7R {F}phase(s:state 64 F)hp r key:
YaM s hp r ->aligned 3 hp ->Ya4S phase s hp r key ->YWv hp r key.
Proof.
intros Row Al Key;right.
assert(Rel:Y5y hp r key ->YHW hp r key).
{ intro R;pose proof Row as((_ & _ & _ & _ & _ & _ & _ & End & pos & _ & _ & _ & Lay & _) & _).
exact(proj2(YaQ1 s(Yv r)hp _ _ _ pos _ key _ _ Lay End Al R)). }
destruct phase;[exact(Rel Key)|].
destruct Key as[R|(_ & Res)];[exact(Rel R)|exact Res].
Qed.

Theorem read_result {F}(s t:state 64 F)hp r key value ret:
YaM s hp r ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->
YWv hp r key ->
mapped s ->Ya s(strlit "t")(Yv r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
YaM t hp r \/exists nodes order stop,Yo t stop /\aligned 3 stop /\YaM t stop(relocated_row r hp nodes order).
Proof.
intros R H A B[(Hi & Fit)|Res]M T K V Run.
- exact(Yc2S s t hp r key(Word value)ret R H A B Hi Fit M T K V Run).
- exact(Y8U s t hp r key value ret R H A B Res M T K V Run).
Qed.

Theorem YdPk {F}(s t:state 64 F)hp owns r rows key value ret:
YaM s hp r ->YcS s hp owns(r::rows) ->(forall q,List.In q rows ->Yv r<>Yv q) ->
(forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->
YWv hp r key ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->
mapped s ->Ya s(strlit "t")(Yv r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop new,Yo t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n Yy /\
(Ydt r new=r \/w2n hp<=w2n(array_keys new)) /\YaM t stop(Ydt r new) /\YcS t stop owns(Ydt r new::rows) /\
forall b n a,Ymx owns rows b n ->YA b n a ->memory t a=memory s a.
Proof.
intros Row(Items & Pairs)Different Bounds Q H Ah Hi M T K V Run.
destruct(Items r(or_introl eq_refl))as(_ & Sep).
assert(Full:Yat(Ymx owns rows)r).
{ intros b n c k[O|(q & In & S)]C;[exact(Sep _ _ _ _ O C)|exact(Pairs r q(or_introl eq_refl)(or_intror In)(Different q In)_ _ _ _ S C)]. }
assert(Safe:forall b n,Ymx owns rows b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp).
{ intros b n[O|(q & In & Seg)];[exact(Bounds _ _ O)|].
destruct(Items q(or_intror In))as((B & W & Str & R) & _);exact(Ycu _ _ _ _ _ _ R B Str b n Seg). }
pose proof Row as((Base & Width & Wide & Rep) & Shape).
pose proof Rep as(_ & _ & _ & _ & _ & pos & nx & live & slots & Lay & _).
set(a0:=table_arrays_at r).
assert(Frame:forall b n x,Ymx owns rows b n ->YA b n x ->memory t x=memory s x).
{ intros b n x O C;destruct(Safe b n O)as(L & Sz & End).
exact(YjU s t hp r key value ret(proj1 Row)H Hi M T K V Run b n x L Sz End
(proj1(YeZ _ _)Full b n O)C). }
destruct(Yoy s t hp ret M H Ah Hi Run)as(_ & stop & P & Al & Span).
assert(Result:exists a, (Ydt r a=r \/w2n hp<=w2n(array_keys a)) /\
YaM t stop(Ydt r a) /\Yat(Ymx owns rows)(Ydt r a)).
{ destruct(read_result s t hp r key value ret Row H Ah Hi Q M T K V Run)
as[Same|(ns & ord & top & Ptr & _ & Grown)].
- exists(table_arrays_at r);destruct r;split;[left;reflexivity|split;[exact(Yqf _ _ _ _ Same(proj1 Span))|exact Full]].
- unfold Yo in Ptr,P;rewrite P in Ptr;injection Ptr as <-.
exists(table_arrays_at(relocated_row r hp ns ord));split;[right;reflexivity|split;[exact Grown|]].
exact(YaMf t _ r hp stop ns ord Full(fun b n O=>proj2(proj2(Safe b n O)))Grown). }
destruct Result as(a & Origin & Strong & Apart).
set(fresh:=Ydt r a)in *.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
exists stop,a;split;[exact P|split;[exact Al|split;[exact Span|split;[exact Origin|split;[exact Strong|split;[|exact Frame]]]]]].
split.
- intros q[<-|In].
+ split;[exact(proj1 Strong)|intros b n c k O C;exact(Apart b n c k(or_introl O)C)].
+ destruct(Items q(or_intror In))as((Bq & Wq & Sq & Rq) & Oq);split;[|exact Oq].
split;[exact Bq|split;[exact Wq|split;[exact Sq|]]].
apply(Ylh s t hp stop _ _ _(table_lanes q)_ Rq(proj1 Span)Wq eq_refl D B).
intros b n cell Seg Cell;apply(Frame b n cell);[right;exists q;auto|exact Cell].
- intros p q[<-|Ip][<-|Iq]Ne;[contradiction| | |].
+ intros b n c k Seg Cell;apply(Apart b n c k);[right;exists q;auto|exact Cell].
+ apply YCx;intros b n c k Seg Cell;apply(Apart b n c k);[right;exists p;auto|exact Cell].
+ exact(Pairs p q(or_intror Ip)(or_intror Iq)Ne).
Qed.

Local Abbreviation body:=(Yh guestFn_htab_set).
 
Theorem YeWt {F}(s t:state 64 F)hp owns dst rows key value directory segments records zones rv:
mapped s ->Ya s(strlit "t")(Yv dst) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
YWv hp dst key ->(forall q,List.In q rows ->Yv dst<>Yv q) ->
(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
YcF s hp directory segments records zones ->aligned 3 hp ->w2n hp<=w2n Yy ->
YaM s hp dst ->YcS s hp owns(dst::rows) ->
(forall r,List.In r(dst::rows) ->Ytz segments records zones r) ->
evaluate(body,s)=(Some(panSem.Return rv),t) ->
exists top arrays,
let more:=Yvu segments hp top in
Yo t top /\aligned 3 top /\w2n hp<=w2n top<=w2n Yy /\
(Ydt dst arrays=dst \/w2n hp<=w2n(array_keys arrays)) /\
YcF t top directory more records zones /\YoA hp segments records zones more records zones /\
YaM t top(Ydt dst arrays) /\YcS t top owns(Ydt dst arrays::rows) /\
(forall r,List.In r(Ydt dst arrays::rows) ->Ytz more records zones r) /\
(forall b len a,Yea s hp directory segments records zones b len ->YA b len a ->memory t a=memory s a) /\
(forall b len a,Ymx owns rows b len ->YA b len a ->memory t a=memory s a).
Proof.
intros Ms T K V Rq ND Bounds Dir Align Limit Strong G Sep Run.
set(extra:=Yea s hp directory segments records zones).
set(protected:=fun b len=>owns b len \/extra b len).
assert(WithDirectory:YcS s hp protected(dst::rows)).
{ split;[|exact(proj2 G)].
intros r In;destruct(proj1 G r In)as(Ready & Apart).
split;[exact Ready|intros b len p bytes[O|Piece]Region].
- exact(Apart b len p bytes O Region).
- destruct(Sep r In p bytes Region)as(Covered & AwayRecords & Lists).
exact(YA7 s hp directory segments records zones p bytes
(proj2(proj2(proj2(proj2(proj2 Dir)))))Covered AwayRecords Lists b len Piece). }
assert(Fit:forall b len,protected b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ intros b len[Main|Piece];[exact(Bounds b len Main)|exact(YmL s hp directory segments records zones Dir b len Piece)]. }
destruct(YdPk s t hp protected dst rows key value rv Strong WithDirectory ND Fit Rq(proj1 Dir)Align Limit Ms T K V Run)as(top & arrays & Ptr & A & Span & Origin & NewStrong & Final & Keep).
set(more:=Yvu segments hp top).
assert(Shape:more=segments \/(more=YoK segments hp top /\w2n hp+24<=w2n top)).
{ unfold more,Yvu;destruct(decide _);auto. }
exists top,arrays;fold more;split;[exact Ptr|split;[exact A|split;[exact Span|split;[exact Origin|split]]]].
- destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
apply(YoN s t hp top directory segments more records zones Dir Ms D Byte Ptr(proj1 Span)
Shape).
+ exact(Yao _ _(proj1 accounts_key_preserved)(body,s)(proj1 Ms)eq_refl _ _ Run).
+ intros b len Piece addr Word;exact(Keep b len addr(or_introl(or_intror Piece))Word).
- split;[|split;[exact NewStrong|split;[|split]]].
+ split;[|split;[auto|intros b len R;left;exact R]].
intros b len R;destruct Shape as[->|(-> & _)];[exact R|left;exact R].
+ split;[|exact(proj2 Final)].
intros r In;destruct(proj1 Final r In)as(Ready & Apart).
exact(conj Ready(fun b len p bytes O R=>Apart b len p bytes(or_introl O)R)).
+ intros r[<-|In].
* exact(Ydmc s t hp top directory segments records zones dst(Ydt dst arrays)Dir
(Sep dst(or_introl eq_refl))(proj1 NewStrong)eq_refl Origin).
* intros b len Seg;destruct(Sep r(or_intror In)b len Seg)as((p & size & Range & L & H) & Outside).
split;[exists p,size;split;[destruct Shape as[->| (-> & _)];[exact Range|left;exact Range]|auto]|exact Outside].
+ split;[intros b len a Piece Cell;exact(Keep b len a(or_introl(or_intror Piece))Cell)|].
intros b len a[O|PeerRow]Cell.
* exact(Keep b len a(or_introl(or_introl O))Cell).
* exact(Keep b len a(or_intror PeerRow)Cell).
Qed.
End Qa9x.

Module Qa9y.
Import Qbb7 QaMV Qa5r Qan.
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
Import asm.
Import QaA Qtj Qa9x QaJM Qbb QON QbM Qas QjO Qd2 QlH QVJ Qcq QY QT Qa2 QU QbC QZ Qb5 QQ QlT QuG Qa9 Qbn QbW QaLh QmF QaG QaR QN Qaq Qar Qfv QwS QaO QfG Qad Qa4 Qeu Qbm QaT Qcd Qcb.
Open Scope N_scope.
Local Abbreviation setter := (Yh guestFn_htab_set).
Local Opaque Yi evaluate.

 
Definition Y6k {F}(s:state 64 F)(dst key:word 64):=
exists hp r,Yo s hp /\Yv r=dst /\YaM s hp r /\YWv hp r key.
Lemma Yc3j {F}(s:state 64 F)dst key hp r:
Y6k s dst key ->Yo s hp ->Yv r=dst ->Ybb s hp r ->
YaM s hp r /\YWv hp r key.
Proof.
intros(h & q & H & A & R & K)P E I.
assert(q=r)by(apply(Ya6 s h hp q r(proj1 R)I);congruence).
unfold Yo in H,P;rewrite P in H;injection H as <-;now subst q.
Qed.

Theorem Yc3k {F}(s t:state 64 F)bs tx msg fence first spec dst key value ret(owns:word 64->N->Prop):
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
mapped s ->YZ s bs tx msg fence first owns ->
List.In spec tx_rows ->Y6k s dst key ->Yj s tx(record_offset spec)=Word dst ->
Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
YZ t bs tx msg fence first owns /\
(forall b len a,owns b len ->YA b len a ->memory t a=memory s a) /\
forall h ws,List.Forall2(YaP s msg)message_access_rows ws ->(forall r,List.In r ws ->Ybb s h r) ->
forall r,List.In r ws ->forall b len a,YV r b len ->YA b len a ->memory t a=memory s a.
Proof.
intros BsOwn TxOwn FenceOwn M(hp & old & fresh & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds)
Tin Supported D ArgD Key Val Run.
destruct(Ybg s tx _ _ spec Tx Tin)as(pre & target & post & Fresh & ((_ & Dptr) & Dw & _)).
rewrite D in Dptr;injection Dptr as Di.
set(front:=old++pre);set(tail:=post++warm).
assert(Eq:(old++fresh)++warm=front++target::tail)by(unfold front,tail;rewrite Fresh;repeat rewrite <-app_assoc;reflexivity).
rewrite Eq in Gr,ND.
pose proof(proj1(proj1 Gr target ltac:(apply in_elt)))as Rt.
destruct(Yc3j s dst key hp target Supported Ptr ltac:(congruence)Rt)as(Rq & J).
assert(Ne:forall q,List.In q(front++tail) ->Yv target<>Yv q).
{ intros q I E;rewrite map_app in ND;cbn[map]in ND.
apply(List.NoDup_remove_2(map Yv front)(map Yv tail)(Yv target)ND);rewrite <-map_app,E;apply in_map;exact I. }
pose proof(Yz2 s hp owns _(target::front++tail)
(fun r=>proj2(middle_members front tail target r))Gr)as Group.
destruct(YdPk s t hp owns target(front++tail)key value ret Rq Group Ne Bounds J Ptr A Max M ltac:(congruence)Key Val Run)
as(top & arrays & P & Al & Span & Origin & Ready & Members & Keep).
pose proof(Yz2 t top owns _ _(fun r=>proj1(middle_members front tail(Ydt target arrays)r))Members)as Final.
assert(W:forall b len a,owns b len ->YA b len a ->memory t a=memory s a)
by(intros b len a O Cell;exact(Keep b len a(or_introl O)Cell)).
split.
2:{ split;[exact W|intros h ws Bind Live r InR b len a Region Cell].
assert(Inside:forall q,List.In q warm ->List.In q(front++tail)).
{ intros q I;unfold tail;apply in_or_app;right;apply in_or_app;auto. }
assert(Same:ws=warm).
{ apply(Yg8 s h hp msg _ _ _ Bind Warm Live).
intros q I;exact(proj1(proj1 Gr q(proj2(middle_members front tail target q)(or_intror(Inside q I))))). }
subst ws;exact(Keep b len a(or_intror(ex_intro _ r(conj(Inside r InR)Region)))Cell). }
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(YA5 s t ret M Run)as Gl.
exists top,old,(pre++Ydt target arrays::post),warm.
split;[exact P|split;[exact Al|split;[lia|split;[exact BL|split;[exact TL|split;[exact MF|split;[exact Fst|split;[lia|]]]]]]]].
split;[rewrite Gl by(cbn;tauto);exact Bs|split;[rewrite Gl by(cbn;tauto);exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W bs 80 x);[exact BsOwn|exact C]]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yif _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(YSN t tx _ pre target post arrays);rewrite <-Fresh.
apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W tx 72 x);[exact TxOwn|exact C]]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L U];apply(W fence(w2n first-w2n fence)x);[exact FenceOwn|unfold YA;lia]]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
* assert(After:(old++(pre++Ydt target arrays::post))++warm=front++Ydt target arrays::tail)by(unfold front,tail;repeat rewrite <-app_assoc;reflexivity).
rewrite After;split;[exact Final|split;[rewrite map_app in ND|-*;exact ND|intros b len O;specialize(Bounds b len O);lia]].
Qed.

Theorem Ykmc {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret(owns:word 64->N->Prop):
let regular:=Yda(Ybp bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
let base:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
(forall b len,base b len ->owns b len) ->
mapped s ->YB7 bs pl rows n bo arr tx log buf cell directory msg fence first floor owns s ->
List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->Y6k s dst key ->Yj s tx(record_offset spec)=Word dst ->
Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
YB7 bs pl rows n bo arr tx log buf cell directory msg fence first floor owns t /\
forall b len a,owns b len ->YA b len a ->memory t a=memory s a.
Proof.
intros regular base BaseCover M(Runtime & Cat & Prot & hs & st & Hs & Nx & Rst & Upper)Tin Mut Supported D Dst Key Value Run.
assert(Reg:forall b len,regular b len ->owns b len)by(intros;apply BaseCover;left;now left).
assert(BsO:owns bs 80)by(apply Reg;left;left;auto).
assert(TxO:owns tx 72)by(apply Reg;right;auto).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply BaseCover;left;right;auto).
destruct(Yc3k s t bs tx msg fence first spec dst key value ret owns BsO TxO FenceO M Runtime Tin Supported D Dst Key Value Run)as(FinalRuntime & Protected & WarmRead).
split;[split;[exact FinalRuntime|]|exact Protected].
destruct Runtime as(h & os & fs & warm & Ptr & Al & Limit & BsFit & TxFit & MF & Fst & Top & Bs & Ts & Bl & Tr & Warm & Gr & ND & Bounds).
destruct Cat as(hp & parts & records & zones & old & fresh & index & H & Dir & Block & Tx & Group & Strong & SX & IndexName & IndexWidth & IndexOrder & IndexReady & IndexApart & IndexBuf & IndexCatalog & Floor & Bound & Regions & Reads).
assert(hs=hp)by(unfold Yo in Hs,H;rewrite H in Hs;now injection Hs);subst hs.
destruct(Prot hp old fresh st H Block Tx(fun q J=>proj1(proj1 Group q J))Nx Rst)as(SOrder & SApart & SBuf).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
assert(OS:old=os).
{ apply(Yg8 s hp hp bs _ _ _ Block Bl);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_introl I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(FS:fresh=fs).
{ apply(Yg8 s hp hp tx _ _ _ Tx Tr);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_intror I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os fs.
rewrite map_app in ND;pose proof(NoDup_app_remove_r _ _ ND)as Unique.
set(extended:=fun b len=>owns b len \/YV index b len \/YV st b len).
assert(WithIndex:YcS s hp extended(old++fresh)).
{ split;[|exact(proj2 Group)].
intros r I;destruct(proj1 Group r I)as(Rdy & Apart);split;[exact Rdy|intros b len p bytes[O|[Ix|Ix]]Part].
- exact(proj2(proj1 Gr r(in_or_app _ _ _(or_introl I)))b len p bytes O Part).
- pose proof(IndexApart p bytes b len ltac:(right;right;exists r;exact(conj I Part))Ix);unfold YS in *;tauto.
- pose proof(SApart p bytes b len ltac:(right;right;exists r;exact(conj I Part))Ix);unfold YS in *;tauto. }
assert(ExtBounds:forall b len,extended b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ intros b len[O|[Part|Part]];[exact(Bounds b len O)| |].
- destruct IndexReady as(L & W & Wide & Live);exact(YgU _ _ _ _ _ _ Live L Wide b len Part).
- destruct Rst as(L & W & Wide & Live);exact(YgU _ _ _ _ _ _ Live L Wide b len Part). }
destruct(Ybg s tx _ _ spec Tx Tin)as(pre & item & post & FreshEq & ((_ & Slot) & Size & _)).
set(front:=old++pre);set(peers:=front++post).
assert(ListEq:old++fresh=front++item::post)by(unfold front;rewrite FreshEq,<-app_assoc;reflexivity).
assert(Item:List.In item fresh)by(rewrite FreshEq;apply in_elt).
pose proof(proj1(proj1 Group item(in_or_app _ _ _(or_intror Item))))as RR.
destruct(Yc3j s dst key hp item Supported H ltac:(congruence)RR)as(Rdy & JK).
pose proof Unique as Unique0;rewrite map_app in Unique0;apply NoDup_app_remove_l in Unique0.
rewrite ListEq in WithIndex,Unique,SX.
assert(Ne:forall q,List.In q peers ->Yv item<>Yv q).
{ intros q I E;rewrite map_app in Unique;cbn[map]in Unique;apply(List.NoDup_remove_2(map Yv front)(map Yv post)(Yv item)Unique);rewrite <-map_app,E;apply in_map;exact I. }
pose proof(fun r=>proj2(middle_members front post item r))as Incl.
destruct(YeWt s t hp extended item peers key value directory parts records zones ret M ltac:(congruence)Key Value JK Ne ExtBounds Dir Al Limit Rdy
(Yz2 s hp extended _ _ Incl WithIndex)(fun r I=>SX r(Incl r I))Run)
as(top & arrays & P & Align & Span & Origin & FinalDir & Growth & New & GrNew & SepNew & ReadCells & Keep).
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
intros b len a Seg Cell;exact(Keep b len a(or_introl(or_intror(or_introl Seg)))Cell). }
assert(St:Yay t top st).
{ destruct Rst as(L & Wd & Wide & Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(Yfr s t hp top _ _ _(table_lanes st)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg Cell;exact(Keep b len a(or_introl(or_intror(or_intror Seg)))Cell). }
assert(Nt:FLOOKUP(globals t)(Yae true)=Some(ValWord(Yv st))).
{ rewrite(YbD(Yae true)_(Ybw _ 10)(Yh guestFn_htab_set)ltac:(vm_compute;reflexivity)s t _(proj1 M)Run);exact Nx. }
assert(Bot:List.Forall2(YaP t bs)(block_rows++[YaC])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r In;apply in_app_or in In as[I|[<-|[]]];[exact(Yif _ _ block_rows_checked _ I)|reflexivity]. }
assert(Bft:List.Forall2(YaP t tx)tx_rows freshNew).
{ apply(YSN t tx _ pre item post arrays);rewrite <-FreshEq.
apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate). }
split.
2:{ split;[|exists top,st;exact(conj P(conj Nt(conj St Upper)))].
intros hp' old' fresh' ix H' B' T' R' G' I'.
assert(ix=st)by(apply(Ya6 t hp' top ix st(YaO t hp' ix I')(YaO t top st St));rewrite Nt in G';now injection G').
subst ix.
assert(old'=old)by(apply(Yg8 t hp' top bs _ _ _ B' Bot);intros q I;[apply R';apply in_or_app;now left|apply(proj1(proj1 WideGroup q(in_or_app _ _ _(or_introl I))))]).
assert(fresh'=freshNew)by(apply(Yg8 t hp' top tx _ _ _ T' Bft);intros q I;[apply R';apply in_or_app;now right|apply(proj1(proj1 WideGroup q(in_or_app _ _ _(or_intror I))))]).
subst old' fresh';split;[exact SOrder|split;[|exact SBuf]].
intros b len p bytes[Prefix|[TxPart|(r & I & R)]]Part.
- exact(SApart b len p bytes(or_introl Prefix)Part).
- exact(SApart b len p bytes(or_intror(or_introl TxPart))Part).
- pose proof(proj2(proj1 WideGroup r I)p bytes b len(or_intror(or_intror Part))R);unfold YS in *;tauto. }
exists top,more,records,zones,old,freshNew,index.
split;[exact P|split;[exact FinalDir|split;[exact Bot|split;[exact Bft|]]]].
split.
* split;[|exact(proj2 WideGroup)];intros r I;destruct(proj1 WideGroup r I)as(Ready & Apart).
exact(conj Ready(fun b len p bytes O R=>Apart b len p bytes(or_introl(Reg b len O))R)).
* split.
-- intros r I Which;destruct(InclNew r I)as[<-|PeerR].
{ exfalso;destruct Which as[OldR|(i & Off & Same)].
- assert(Peer:List.In new peers)by(unfold peers,front;apply in_or_app;left;apply in_or_app;left;exact OldR).
exact(Ne new Peer eq_refl).
- apply(Yb31 s tx fresh spec dst i Tx Unique0 Tin Mut D Off).
unfold Yj in Same|-*;rewrite(proj2 Tframe)in Same.
+ change(memory s(tx+n2w i)%w=Word(Yv item))in Same;congruence.
+ unfold YA;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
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
** pose proof(proj2(proj1 WideGroup r I)p bytes b len(or_intror(or_introl Part))R);unfold YS in *;tauto.
++ split;[exact IndexBuf|split;[exact(YXd s t hp top directory parts records zones index index Dir IndexCatalog Ix eq_refl(or_introl eq_refl))|split;[exact Floor|split;[lia|split]]]].
** assert(Ext:forall b len,Ycr parts records zones b len ->Ycr more records zones b len).
{ intros b len((p & size & Cover & L & R) & Separated);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Separated]. }
destruct Regions as(B & T & C & K & S0).
exact(conj(Ext _ _ B)(conj(Ext _ _ T)(conj(Ext _ _ C)(conj(Ext _ _ K)(Ext _ _ S0))))).
** refine(Yacm s t hp top directory parts more records zones(w2n fence)index Dir Reads _ IndexName(YA5 s t ret M Run(Yae false)ltac:(cbn;tauto))IndexReady Ix).
intros b len Piece a C;exact(ReadCells b len a Piece C).
Qed.

Theorem Yft4 {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first spec tab key value ret:
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->G s ->
List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->Yj s tx(record_offset spec)=Word tab ->
Y6k s tab key ->
Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros G M(Pair & (Warm0 & Fields) & Old)Spec Mut Slot Target T K V Run.
set(owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in *.
set(reg:=Yda(Ybp bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx).
assert(Cover:forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros;now left).
destruct(Ykmc s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop spec tab key value ret owns
(fun b len O=>O)M Pair Spec Mut Target Slot T K V Run)as(After & Words).
pose proof(proj1 Pair)as(hp & os & fs & ws & Hp & Align & Lim & BsEnd & TxEnd & Fence & Msg & Top & Bs & Ts & Bl & Tr & Warm & Gr & Unique & Bounds).
pose proof(w2n_lt hp)as Hdim.
split;[exact After|].
split.
+ split.
* apply(YqU s t msg ltac:(lia));[|exact Warm0].
intros x A;apply(Words fence(w2n first-w2n fence));[apply Cover;right;auto|unfold YA in *;lia].
* apply(Yhg s t tx Fields).
intros q J;pose proof(Yazd q J);unfold Yj;apply(Words tx 72);[apply Cover;left;right;auto|].
unfold YA;rewrite Yq by lia;lia.
+ intros x E.
assert(C:forall b len,Ybp bs pl rows n log bo arr(BuilderKeyBuffer buf)tx b len ->owns b len)
by(intros b len Reg;apply Cover;left;left;exact Reg).
pose proof(Bounds pl 64(C pl 64 ltac:(right;left;auto)))as P.
pose proof(Bounds bo 72(C bo 72 ltac:(right;right;right;left;left;right;left;auto)))as Bo.
destruct(Ybeb head bs pl rows n log bo arr(BuilderKeyBuffer buf)tx x ltac:(lia)ltac:(lia)E)as(b & len & Rg & Within).
exact(eq_trans(Words b len x(C b len Rg)Within)(Old x E)).
Qed.
End Qa9y.

Module QcFv.
Import Qa9x.
Import Base.
Import words alignment.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import QbT QT QU QalF QajE QQ QuG QS6 QaG Qaq Qar Qfv Qad Qa4 Qcd Qae.
Open Scope N_scope.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Local Abbreviation setter := (Yh guestFn_htab_set).
Theorem YgCH {F}(s t:state 64 F)hp owns pre dst post key value rv:
mapped s ->Ya s(strlit "t")(Yv dst) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
List.NoDup(map Yv(pre++dst::post)) ->
(forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->
(YWv hp dst key \/((forall x,Yct key(Yas dst)x ->exists b len,Ymx owns(pre++post)b len /\YA b len x) /\
w2n key+Yas dst<=dimword 64)) ->
Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->YaM s hp dst ->
YcS s hp owns(pre++dst::post) ->evaluate(setter,s)=(Some(panSem.Return rv),t) ->
exists top arrays,Yo t top /\aligned 3 top /\w2n hp<=w2n top<=w2n Yy /\
(Ydt dst arrays=dst \/w2n hp<=w2n(array_keys arrays)) /\
YaM t top(Ydt dst arrays) /\YcS t top owns(pre++Ydt dst arrays::post) /\
forall b len x,Ymx owns(pre++post)b len ->YA b len x ->memory t x=memory s x.
Proof.
intros M T K V ND Bounds Query H Al Max Ready G Run.
assert(Ne:forall q,List.In q(pre++post) ->Yv dst<>Yv q).
{ intros q I E;rewrite map_app in ND;cbn[map]in ND.
apply(List.NoDup_remove_2(map Yv pre)(map Yv post)(Yv dst)ND);rewrite <-map_app,E;apply in_map;exact I. }
pose proof(Yz2 s hp owns _(dst::pre++post)
(fun r=>proj2(middle_members pre post dst r))G)as Group.
destruct Query as[Resident|(Query & Fit)];
[pose proof(YdPk s t hp owns dst(pre++post)key value rv Ready Group Ne Bounds Resident H Al Max M T K V Run)as Step
|pose proof(Yb1y s t hp owns dst(pre++post)key value rv Ready Group Ne Bounds Query Fit H Al Max M T K V Run)as Step];
destruct Step as(top & arrays & P & A & Span & Origin & New & Rows & Frame);
exists top,arrays;refine(conj P(conj A(conj Span(conj Origin(conj New(conj _ Frame))))));
exact(Yz2 t top owns _ _(fun r=>proj1(middle_members pre post(Ydt dst arrays)r))Rows).
Qed.
End QcFv.

Module QaNm.
Import Qa9y.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QbT Qbb QY Qjc QT QU QZ QbGj QQ Qa9 QbW QaG QaR QN Qaq Qar QaO Qad Qeu Qbm QaT QeE Qcd QcC QfS.
Import QcFv QTB.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Lemma YeRf {F}(s:state 64 F)tab key:
Yabr s tab key ->Y6k s tab key.
Proof.
intros(h & r & H & A & R & Q);exists h,r;exact(conj H(conj A(conj R(or_intror Q)))).
Qed.

Theorem YaCZ {F}(s t:state 64 F)bs tx msg fence first(extra:word 64->N->Prop) (in_block:bool)row tab key value ret:
YZ s bs tx msg fence first extra ->extra bs 80 ->extra tx 72 ->Yau s ->
(in_block=true ->row=YaC) ->List.In row(if in_block then block_rows++[YaC]else tx_rows) ->
Yj s(if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->
Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
(Y6k s tab key \/ (w2n key+record_key_size row<=dimword 64 /\
(forall a,Yct key(record_key_size row)a ->exists b len,extra b len /\YA b len a))) ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
Yau t.
Proof.
intros(hp & old & fresh & warm & H & Al & Limit & BsFit & TxBound & FloorM & MEnd & Top & Bs & Ts & Block & Tx & _ & All & ND & Range)
BlockOwn TxOwn Links BlockOnly Member Slot M T K V KeyInput Run.
assert(TxFit:w2n tx+72<=w2n hp)by lia.
assert(Unique:List.NoDup(map Yv(old++fresh))).
{ rewrite map_app in ND;now apply NoDup_app_remove_r in ND. }
assert(Group:YcS s hp extra(old++fresh)).
{ split.
- intros r I;apply(proj1 All);apply in_or_app;now left.
- intros r q I J;apply(proj2 All);apply in_or_app;now left. }
pose proof Group as Full.
set(specs:=if in_block then block_rows++[YaC]else tx_rows)in *.
set(owner:=if in_block then bs else tx)in *.
assert(Sel:exists pre item post,old++fresh=pre++item::post /\YaP s owner row item).
{ unfold specs in Member;unfold owner;destruct in_block.
- destruct(Ybg _ _ _ _ _ Block Member)as(pre & item & post & -> & Binding).
exists pre,item,(post++fresh);split;[rewrite <-app_assoc;reflexivity|exact Binding].
- destruct(Ybg _ _ _ _ _ Tx Member)as(pre & item & post & -> & Binding).
exists(old++pre),item,post;split;[rewrite app_assoc;reflexivity|exact Binding]. }
destruct Sel as(pre & item & post & ListEq & ((_ & Field) & Size & Str)).
rewrite Slot in Field;injection Field as Addr. rewrite ListEq in Unique,Full.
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
destruct(YgCH s t hp extra pre item post key value ret M Arg K V Unique Range
ltac:(destruct KeyInput as[Res|(Fit & Query)];
[left;exact(proj2(Yc3j s tab key hp item Res H ltac:(congruence) (proj1 Live)))
|right;rewrite Size;split;[|exact Fit];intros a Q;destruct(Query a Q)as(b & len & O & C);exists b,len;split;[left;exact O|exact C]])
H Al Limit Live Full Run)as(stop & a & P & Align & Span & Origin & New & Kept & Keep).
assert(W:forall b len x,extra b len ->YA b len x ->memory t x=memory s x)
by(intros;apply(Keep b len x);[left;assumption|assumption]).
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(YaKP s t ret(proj1 M)Run)as Gl.
assert(Bt:FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs))by(rewrite Gl by(unfold Yv2;cbn[List.map List.In];tauto);exact Bs).
assert(Tt:FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx))by(rewrite Gl by(unfold Yv2;cbn[List.map List.In];tauto);exact Ts).
assert(Bframe:Yne s t bs 80).
{ split;[exact Dom|intros c C;apply(W bs 80 c);[exact BlockOwn|exact C]]. }
assert(Tframe:Yne s t tx 72).
{ split;[exact Dom|intros c C;apply(W tx 72 c);[exact TxOwn|exact C]]. }

destruct(evaluate_invariants _ _ _ _ Run)as(_ & _ & Byte & _).
assert(Next:forall r,List.In r(old++fresh) ->YaM s hp r ->
exists q,Yv q=Yv r /\Yas q=Yas r /\YaM t stop q).
{ intros r I Tr;rewrite ListEq in I;apply in_app_iff in I.
assert(Peer:r=item \/List.In r(pre++post))by(destruct I as[I|[<-|I]];[right|auto|right];apply in_or_app;auto).
destruct Peer as[->|Ip];[exists(Ydt item a);exact(conj eq_refl(conj eq_refl New))|].
exists r;split;[reflexivity|split;[reflexivity|]];
apply(YpT t hp stop r ltac:(lia));apply(Yed s t hp r Tr Dom Byte);
intros b len x Seg InX;apply(Keep b len x);[right;exists r;exact(conj Ip Seg)|exact InX]. }
intros b u Bg Tg;rewrite Bt in Bg;injection Bg as <-;rewrite Tt in Tg;injection Tg as <-.
split;[|split].
- apply(Yhg s t tx Floor);intros spec I.
pose proof(transaction_field_fits spec I).
unfold Yj;apply(proj2 Tframe);unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros spec I;destruct(Fields spec I)as(hr & r & Pr & Sr & Tr).
unfold Yo in Pr;rewrite H in Pr;injection Pr as <-.
destruct(Ybg s tx _ _ spec Tx I)as(xs & q & ys & Eq & (Sl & _)).
assert(InQ:List.In q(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
assert(E:r=q)by(apply(Ya6 s hp hp r q(proj1 Tr)
(proj1(proj1 Group q InQ)));pose proof(proj2 Sl);congruence).
subst r;destruct(Next q InQ Tr)as(z & A & _ & Z).
exists stop,z;split;[exact P|split;[|exact Z]].
pose proof(transaction_field_fits spec I);rewrite A;unfold Yj in *;rewrite(proj2 Tframe);[exact Sr|].
unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- assert(Bin:List.In YaC(block_rows++[YaC]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybg s bs _ _ _ Block Bin)as(xs & q & ys & Eq & (Sl & _)).
assert(InQ:List.In q(old++fresh))by(apply in_or_app;left;rewrite Eq;apply in_elt).
assert(E:br=q)by(apply(Ya6 s hp hp br q(proj1 Rb)
(proj1(proj1 Group q InQ)));pose proof(proj2 Sb);
pose proof(proj2 Sl)as WordQ;change(Yj s bs 72=Word(Yv q))in WordQ;congruence).
subst br;destruct(Next q InQ Rb)as(z & A & Wz & Z).
exists stop,z;split;[exact P|split;[|exact(conj Z(eq_trans Wz Wb))]].
rewrite A;destruct Sb as(D & WordS);split;[now rewrite Dom|].
unfold Yj in *;rewrite(proj2 Bframe);[exact WordS|].
unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.

Theorem YbLY {F}(s t:state 64 F)bs tx msg fence first(extra:word 64->N->Prop) (in_block:bool)row tab key value ret:
YZ s bs tx msg fence first extra ->extra bs 80 ->extra tx 72 ->Yau s ->
(in_block=true ->row=YaC) ->List.In row(if in_block then block_rows++[YaC]else tx_rows) ->
Yj s(if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->
Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall a,Yct key(record_key_size row)a ->exists b len,extra b len /\YA b len a) ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
Yau t.
Proof.
intros R B T W Eq InRow Cell M Tab K V Fit Query Run.
exact(YaCZ s t bs tx msg fence first extra in_block row tab key value ret R B T W Eq InRow Cell M Tab K V(or_intror(conj Fit Query))Run).
Qed.
End QaNm.

Module QcFw.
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
Import asm.
Import Qb9 QbM QT Qa2 QU QzN QqH QdL QQ Qjo QkQ QaG QN Qaq QwO Qar Ql2 Qad.
Open Scope N_scope.
Local Opaque Yi evaluate.

 
Theorem Ykbm {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first inners r key ret:
mapped s ->Yak s bs pl rows n bo arr tx log builder msg fence first ->
YtL s bs pl rows n bo arr tx log builder msg fence first inners ->List.In r inners ->
Ya s(strlit "t")(Yv r) ->Ya s(strlit "key")key ->
(evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t) \/
exists value,Ya s(strlit "value")value /\
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t)) ->
Yb1 s t bs tx msg fence first.
Proof.
intros M(hp & old & fresh & warm & Layen)Ext Ir T K Run0.
destruct(YBL s bs pl rows n bo arr tx log builder msg fence first inners r Ext Ir hp old fresh warm Layen)
as(Rs & Apart).
pose proof Layen as(Hen & Al & Lim & _).
destruct Run0 as[Run|(value & V & Run)].
- pose proof(Yu7 s t r hp ret Rs(proj1 M)T Run)as Writes.
assert(Ht:Yo t hp)by(unfold Yo in *;rewrite(QkQ.delete_global_read s t(strlit "heap_ptr")ret ltac:(cbn;tauto)(proj1 M)Run);exact Hen).
assert(LK:forall a,YhQ bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).
{ intros a La;apply Writes;intros(c & k & Seg & Cin).
destruct(Yb2o s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm a Layen La)as(b & len & Reg & _ & _ & _ & Cc).
pose proof(Apart b len c k Reg Seg)as Sp;unfold YS,YA in *;lia. }
assert(Keys:forall k,List.In k[strlit "bs";strlit "ts"] ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;exact(YbD k _(Ybw k 10)(Yh guestFn_htab_del)
ltac:(destruct I as[<-|[<-|[]]];vm_compute;reflexivity)s t _(proj1 M)Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
refine(YXT s t bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm Layen Ht Al(conj(N.le_refl _)Lim)_ _ D B LK);apply Keys;cbn;tauto.
- destruct(Yoy s t hp ret M Hen Al Lim Run)as(Names & top & Ht & Alt & Span).
assert(LK:forall a,YhQ bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).
{ intros a La;apply(YF4 s t hp r key value ret a Rs Hen Lim M T K V Run).
destruct(Yb2o s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm a Layen La)as(b & len & Reg & Lb & Ln & Eb & Cc).
exists b,len;exact(conj Lb(conj Ln(conj Eb(conj(proj1(YeZ _ r)Apart b len Reg)Cc)))). }
assert(Keys:forall k,List.In k[strlit "bs";strlit "ts"] ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;exact(YbD k _(Ybw k 10)(Yh guestFn_htab_set)
ltac:(destruct I as[<-|[<-|[]]];vm_compute;reflexivity)s t _(proj1 M)Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
refine(YXT s t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm Layen Ht Alt Span _ _ D B LK);apply Keys;cbn;tauto.
Qed.
End QcFw.

Module QbN7.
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
Import QaA QgD QalQ Qpa QaNl QTB Qas QY QU QzN QuV QrK Qj8 QdL QQ Qaoq Qac Qb9A QAv QbN6 QbSK QaNm QHP QaR QN Qar Qad QcC.
Import QT QxQ Qim Qjo QkQ Qaq Qa2 QhU.
Import Qb9 Qb2W QcFw QaD.
Open Scope N_scope.
Local Opaque Yi evaluate.

Theorem YgCx {F}(w u:state 64 F)bs pl rows n bo arr tx log buf address msg fence first prior wv:
let builder:=BuilderKeyBuffer buf in
mapped w ->Yau w ->
YqY w bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior ->
eval w journal_guard=Some(ValWord wv) ->wv<>n2w 0 ->
evaluate(journal_body,dec_clock w)=(None,u) ->(Yau u /\YjD w u) /\
Yb1 w u bs tx msg fence first /\YHF w u log.
Proof.
intros builder Mw Links LiveW Guard Nz B.
pose proof LiveW as(count & Lw & Count & CapW & (hp & outer & members & _ & _ & _ & (_ & _ & _ & _ & _ & _ & Jl & _) & _) & Targets & (h & os & fs & ws & Lay) & _ & Ext & Cv).
destruct(Yaj1 w wv Guard Nz)as(snap & m & _ & Found & Pos).
rewrite Count in Found;injection Found as <-.
destruct(YbxS(dec_clock w)u log count(proj1 Mw)Jl Count ltac:(lia)B)as(en & fin & rv & T & K & FrEn & FrU & Branch).
assert(Lt:w2n(count-n2w 1)%w<w2n count)by(rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n count);lia);change(w2n count-1<w2n count);lia).
destruct(Targets _ Lt)as(tab & key & old & Tab & Key & Val0 & Known).
change(FLOOKUP(locals en)(strlit "t")=Some(Val(Yj w(YgA log(count-n2w 1)%w)0)))in T.
change(FLOOKUP(locals en)(strlit "key")=Some(Val(Yj w(YgA log(count-n2w 1)%w)8)))in K.
rewrite Tab in T;rewrite Key in K.
assert(Men:mapped en)by(change(mapped(Yl en));rewrite FrEn;exact Mw).
pose proof Lay as(H & Al & Lim & _).
assert(Floor:YPF(w2n(n2w 0:word 64)+96)prior).
{ intros p R;destruct(Cv p R)as(q & Iq & <-).
destruct(YBL w bs pl rows n bo arr tx log builder msg fence first Lw q Ext Iq h os fs ws Lay)as((Low & _) & _).
change(0+96<=w2n(Yv q));unfold sourceBase in Low;lia. }
pose proof(Yc8D w bs pl rows n bo arr tx log buf buf buf msg fence first 0(n2w 0) (n2w 0)address w en count prior tab key LiveW Floor Count Lt Tab Key Known FrEn)as Target.
assert(Mem:memory en=memory w)by exact(f_equal(@memory _ _)FrEn).
assert(Dom:memaddrs en=memaddrs w)by exact(f_equal(@memaddrs _ _)FrEn).
assert(Byte:be en=be w)by exact(f_equal(@be _ _)FrEn).
assert(Gl:globals en=globals w |+(journal_key,ValWord(count-n2w 1)%w))by exact(f_equal(@globals _ _)FrEn).
assert(P:Yo en h)by(unfold Yo;rewrite Gl,FLOOKUP_UPDATE;exact H).
assert(Bs:FLOOKUP(globals en)(strlit "bs")=FLOOKUP(globals w)(strlit "bs"))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(Ts:FLOOKUP(globals en)(strlit "ts")=FLOOKUP(globals w)(strlit "ts"))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
set(owns:=YR bs pl rows n bo arr tx log builder fence first).
assert(Old:YZ w bs tx msg fence first owns)by(exists h,os,fs,ws;exact Lay).
assert(R:YZ en bs tx msg fence first owns).
{ exists h,os,fs,ws;exact(Yqk w en bs pl rows n bo arr tx log builder msg fence first h h os fs ws
Lay P Al(conj(N.le_refl _)Lim)Bs Ts Dom Byte ltac:(intros;now rewrite Mem)). }
assert(ExtEn:YtL en bs pl rows n bo arr tx log builder msg fence first Lw).
{ intros top oldRows fresh warm E.
pose proof E as(Top & Alt & Max & _).
assert(Eq:top=h)by(unfold Yo in Top,P;rewrite P in Top;injection Top as ->;reflexivity).
subst top.
destruct(Ext h oldRows fresh warm(Yqk en w bs pl rows n bo arr tx log builder msg fence first h h oldRows fresh warm
E H Al(conj(N.le_refl _)Lim)(eq_sym Bs)(eq_sym Ts)(eq_sym Dom)(eq_sym Byte)ltac:(intros;now rewrite Mem)))as(G & Ne).
exact(conj(YdxG w en _ _ _ Mem Dom Byte G)Ne). }
assert(Ln:Yau en).
{ refine(YsY w en bs tx msg fence first owns h h Old _ Links).
constructor;[exact H|exact P|exact Al|exact(conj(N.le_refl _)Lim)|exact Bs|exact Ts|exact Dom|exact Byte|intros;now rewrite Mem]. }
assert(Bown:owns bs 80)by(left;left;left;auto).
assert(Town:owns tx 72)by(left;right;auto).
split.
2:{
assert(Update:evaluate(Yh guestFn_htab_del,en)=(Some(panSem.Return rv),fin) \/
(exists value,Ya en(strlit "value")value /\
evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return rv),fin))).
{ destruct Branch as[(At & Eval)|(At & Eval & Value)];[now left|right].
exists old;split;[unfold Ya;rewrite Value;change(Yj(dec_clock w))with(Yj w);now rewrite Val0|exact Eval]. }
destruct Target as(h0 & rr & Hh & Addr & Row & Zone & Which).
assert(h0=h)by(unfold Yo in Hh,P;rewrite Hh in P;now injection P);subst h0.
split.
- refine(YeA w en u _ _ _ _ _(YdNe w en _ _ _ _ _ count FrEn)
(YeA en fin u _ _ _ _ _ _(Ya1 fin u _ _ _ _ _ FrU))).
destruct Which as[(off & Ioff & Slot)|(Reg & _)].
+ destruct(YUJ off Ioff)as(spec & Tin & Mut & Eq);rewrite <-Eq in Slot.
destruct Update as[Del|(v & V & SetRun)].
* exact(YcNU en fin bs pl rows n bo arr tx log builder msg fence first spec tab rv
Men R Tin Slot(ex_intro _ h(ex_intro _ rr(conj P(conj Addr Row))))T Del).
* exact(Ye6D en fin bs pl rows n bo arr tx log builder msg fence first spec tab key v rv
Men R Tin Slot(ex_intro _ h(ex_intro _ rr(conj P(conj Addr(conj Row Zone)))))T K V SetRun).
+ destruct(Cv tab Reg)as(r0 & Ir & E).
exact(Ykbm en fin bs pl rows n bo arr tx log builder msg fence first Lw r0 key rv
Men R ExtEn Ir ltac:(now rewrite E)K Update).
- apply(Yaba w fin u log FrU).
intros b len extra Lo Size Fit Gr.
assert(Regs:owns log YH)by(left;left;right;right;right;left;right;split;reflexivity).
destruct Old as(h1 & _ & _ & _ & P1 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
unfold Yo in P1;rewrite H in P1;injection P1 as <-.
destruct(Bounds _ _ Regs)as(Lg & _ & Bound).
exact(YeCN w en fin log b len extra tab count h rr key rv Gr Lo Size(Fit h H)
Lg Bound Count CapW Lt Tab FrEn Men P Addr Row Zone T K Update). }
split.
2:{
refine(Yn3 w fin u _(Ymc fin u FrU)).
apply(Yn3 w en fin).
- refine(Yn3 w(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w))en _(Ymc _ _ FrEn)).
split;[intros;reflexivity|].
split.
2:{ split;[reflexivity|intros low(p & Ptr0 & Bound);exists p;split;[|exact Bound]].
unfold set_global;cbn[set_globals globals];rewrite FLOOKUP_UPDATE;exact Ptr0. }
intros k I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];unfold set_global;cbn[set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity.
- destruct Target as(h0 & rr & Hh & Addr & Row & _).
assert(h0=h)by(unfold Yo in Hh,P;rewrite Hh in P;now injection P);subst h0.
rewrite <-Addr in T.
split;[|split].
3:{ destruct Branch as[(At & Eval)|(At & Eval & Value)];split.
- exact(proj1(evaluate_invariants _ _ _ _ Eval)).
- intros low(p & Ptr0 & Bound);exists p;split;[|exact Bound].
rewrite(delete_global_read en fin(strlit "heap_ptr")rv ltac:(cbn;auto)(proj1 Men)Eval);exact Ptr0.
- exact(proj1(evaluate_invariants _ _ _ _ Eval)).
- intros low Alloc;exact(YF6 low en fin _ Men Alloc Eval Logic.I). }
all:destruct Branch as[(At & Eval)|(At & Eval & Value)].
+ intros a A;apply(Yu7 en fin rr h rv(proj1 Row)(proj1 Men)T Eval).
intros(c & len & Seg & C);pose proof(Yil en h rr c len Row Seg);unfold YA in C;lia.
+ assert(V:Ya en(strlit "value")old).
{ unfold Ya;rewrite Value;change(Yj(dec_clock w))with(Yj w);now rewrite Val0. }
exact(YJ9 en fin h rr key old rv(proj1 Row)Hh Lim Men T K V Eval).
+ intros k I;exact(YbD k _(Ybw k 10)(Yh guestFn_htab_del)
ltac:(destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity)en fin _(proj1 Men)Eval).
+ intros k I;exact(YbD k _(Ybw k 10)(Yh guestFn_htab_set)
ltac:(destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity)en fin _(proj1 Men)Eval). }
apply(Yb8 fin u FrU).
destruct Target as(h0 & row & Hp & Addr & Row & Zone & [(off & Ioff & Slot)|(Reg & _)]).
- destruct(YUJ off Ioff)as(spec & Tin & Mut & Eq).
rewrite <-Eq in Slot.
destruct Branch as[(_ & Ev)|(_ & Ev & Value)].
+ exact(YeRi en fin bs tx msg fence first owns spec tab rv R Bown Town Ln Tin Slot Men T Ev).
+ assert(V:Ya en(strlit "value")old)by(unfold Ya;rewrite Value;change(Yj(dec_clock w))with(Yj w);now rewrite Val0).
exact(YaCZ en fin bs tx msg fence first owns false spec tab key old rv R Bown Town Ln
ltac:(intro Bad;discriminate Bad)Tin Slot Men T K V
(or_introl(YeRf en tab key(YbxR en tab key(ex_intro _ h0(ex_intro _ row(conj Hp(conj Addr(conj Row Zone))))))))Ev).
- destruct(Cv tab Reg)as(r & Ir & E).
assert(Arg:Ya en(strlit "t")(Yv r))by(now rewrite E).
destruct Branch as[(_ & Ev)|(_ & Ev & Value)].
+ pose proof(YeA7 en fin bs pl rows n bo arr tx log builder msg fence first Lw r key rv true
ExtEn Ir R Men Arg K ltac:(intro Bad;discriminate Bad)Ev)as Post.
destruct(evaluate_invariants _ _ _ _ Ev)as(D & _ & Bf & _).
apply(YgCL en fin bs tx msg fence first owns R Bown Town Ln Post D Bf).
refine(YdLP en fin bs pl rows n bo arr tx log builder msg fence first _ rv R Men(or_intror eq_refl)_ Ev).
exists Lw,r;split;[exact ExtEn|split;[exact Ir|split;[exact Arg|intro Bad;discriminate Bad]]].
+ assert(V:Ya en(strlit "value")old)by(unfold Ya;rewrite Value;change(Yj(dec_clock w))with(Yj w);now rewrite Val0).
pose proof(YeA7 en fin bs pl rows n bo arr tx log builder msg fence first Lw r key rv false
ExtEn Ir R Men Arg K(fun _=>ex_intro _ old V)Ev)as Post.
destruct(evaluate_invariants _ _ _ _ Ev)as(D & _ & Bf & _).
apply(YgCL en fin bs tx msg fence first owns R Bown Town Ln Post D Bf).
refine(YdLP en fin bs pl rows n bo arr tx log builder msg fence first _ rv R Men(or_introl eq_refl)_ Ev).
exists Lw,r;exact(conj ExtEn(conj Ir(conj Arg(fun _=>ex_intro _ key(ex_intro _ old(conj K V)))))).
Qed.
End QbN7.

Module QasL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qar Qaq Qad QY QT.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).

Import QaG QbW.
Local Abbreviation setter := (Yh guestFn_htab_set).
Import Qj8 QaD QrK.
Import QalQ QuV QaR Qbm QaNl.
Lemma Yc8y(P:word 64->Prop)(rows:list table_instance):
exists selected,List.NoDup(map Yv selected) /\
(forall r,List.In r selected ->List.In r rows /\P(Yv r)) /\
(forall tab,P tab ->List.In tab(map Yv rows) ->List.In tab(map Yv selected)).
Proof.
induction rows as[|r rows(xs & ND & Sub & Cover)].
- exists[];split;[constructor|split;intros;contradiction].
- destruct(classic(P(Yv r) /\~List.In(Yv r)(map Yv xs)))as[(Yes & Fresh)|Skip].
+ exists(r::xs);split;[constructor;assumption|split].
* intros q[<-|I];[split;[now left|exact Yes]|destruct(Sub q I);split;auto;now right].
* intros t Pt[E|I];[now left|right;exact(Cover t Pt I)].
+ exists xs;split;[exact ND|split].
* intros q I;destruct(Sub q I);split;auto;now right.
* intros t Pt[<-|I];[apply NNPP;intro N;exact(Skip(conj Pt N))|exact(Cover t Pt I)].
Qed.

Definition YEC {F}(x:state 64 F)tx log b len:=
forall count i hp r,FLOOKUP(globals x)journal_key=Some(ValWord count) ->w2n i<w2n count ->
Yj x(YgA log i)0=Word(Yv r) ->
Yo x hp ->Ybb x hp r ->
~(exists off,List.In off[16;32;48;64] /\Yj x tx off=Word(Yv r)) ->
forall c k,YV r c k ->YS b len c k.

Import Qr3.
Theorem YaSg {F}(x:state 64 F)bs pl rows n bo arr tx log address builder msg fence first prior owns b len(extra:word 64->Prop):
YqY x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior ->
YZ x bs tx msg fence first owns ->owns b len ->
YEC x tx log b len ->
(forall t,extra t ->YfM prior t) ->
(forall hp r,Yo x hp ->Ybb x hp r ->extra(Yv r) ->
forall c k,YV r c k ->YS b len c k) ->
Ybl2 x log b len extra.
Proof.
intros(count & inners & N & _ & (_ & outer & _ & _ & _ & Id & (_ & (_ & Slot) & _) & _) & Hist &
(hp & old & fresh & warm & Lay) & _ & Ext & Cv)
(h & os & fs & ws & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Tx & _ & Gr & _)O Sep Regs Clear.
pose proof Lay as(H & Al & Lim & _ & _ & _ & _ & _ & _ & _ & _ & Bind & _).
destruct(Ext hp old fresh warm Lay)as(Group & _).
set(allrows:=inners++(old++fresh)++warm).
set(P:=fun tab=>extra tab \/ exists i,w2n i<w2n count /\Yj x(YgA log i)0=Word tab).
destruct(Yc8y P allrows)as(items & ND & Sub & Cover).
exists hp,items,count;refine(conj H(conj Al(conj Lim(conj N(conj _(conj ND _)))))).
- split.
+ intros r I;destruct(Sub r I)as(J & Q).
destruct(proj1 Group r J)as(R & Apart);split;[exact R|].
intros d l c k[[-> ->]|[-> ->]]Seg.
* destruct Q as[X|(i & Lt & T)];[exact(Clear hp r H R X c k Seg)|].
destruct(classic(exists off,List.In off[16;32;48;64] /\Yj x tx off=Word(Yv r)))as[(off & Io & S)|No].
-- destruct(YUJ off Io)as(spec & Tin & _ & Eq);subst off.
destruct(Ybg x tx _ _ spec Tx Tin)as(pre & q & post & E & ((_ & Sl) & _)).
assert(Iq:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite E;apply in_elt).
destruct(proj1 Gr q Iq)as(Rq & Aq).
assert(q=r)by(apply(Ya6 x h hp q r Rq R);congruence).
subst q;exact(Aq b len c k O Seg).
-- exact(Sep count i hp r N Lt T H R No c k Seg).
* apply(Apart log YH c k);[|exact Seg].
left;left;right;right;right;left;right;split;reflexivity.
+ intros r q Ir Iq;exact(proj2 Group r q(proj1(Sub r Ir))(proj1(Sub q Iq))).
- split.
2:{ intros t X;apply Cover;[now left|apply in_map_iff].
destruct(Cv t(Regs t X))as(q & I & E);exists q;split;[exact E|unfold allrows;apply in_or_app;now left]. }
intros i tab Lt T;apply Cover;[right;exists i;auto|].
destruct(Hist i Lt)as(t & key & val & Sl & _ & _ & Known);rewrite T in Sl;injection Sl as <-.
apply in_map_iff.
assert(SlotMember:forall off,List.In off[16;32;48;64] ->Yj x tx off=Word tab ->
exists r,Yv r=tab /\List.In r allrows).
{ intros off Io S;destruct(YUJ off Io)as(spec & Tin & _ & Eq);subst off.
destruct(Ybg x tx _ _ spec Bind Tin)as(pre & q & post & E & ((_ & Sq) & _)).
exists q;split;[congruence|unfold allrows;apply in_or_app;right;apply in_or_app;left;apply in_or_app;right;rewrite E;apply in_elt]. }
destruct Known as[(off & Io & _ & S)|[Eq|Reg]].
+ apply(SlotMember off);[cbn in Io|-*;tauto|exact S].
+ apply(SlotMember 32);[cbn;auto|congruence].
+ destruct(Cv tab Reg)as(q & I & E);exists q;split;[exact E|unfold allrows;apply in_or_app;now left].
Qed.

Theorem YbHx {F}(x:state 64 F)bs pl rows n bo arr tx log address builder msg fence first lo owns b len:
YjE x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo ->
YZ x bs tx msg fence first owns ->owns b len ->
YEC x tx log b len ->Ybtq x log b len.
Proof.
intros(prior & R & _)Rt O Sep.
exact(YaSg x bs pl rows n bo arr tx log address builder msg fence first prior owns b len
(fun _=>False)R Rt O Sep ltac:(intros;contradiction)ltac:(intros;contradiction)).
Qed.

Lemma YfeI {F}(x:state 64 F)log b len extra hp r:
Ybl2 x log b len extra ->Yo x hp ->Ybb x hp r ->
extra(Yv r) ->forall c k,YV r c k ->YS b len c k.
Proof.
intros(h & items & count & _ & _ & _ & _ & Gr & _ & _ & Cover)H R X.
apply Cover in X;apply in_map_iff in X as(q & Eq & I).
destruct(proj1 Gr q I)as(Rq & Aq).
assert(q=r)by(exact(Ya6 x h hp q r Rq R Eq));subst q.
intros c k S;exact(Aq b len c k(or_introl(conj eq_refl eq_refl))S).
Qed.
End QasL.

Module Qabi.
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
Import QaA QgD Qas QT QdI QQO Qv2 QaKA QaD Qdf Qj8 QQ QbN7 QN QaO QcC.
Import Qpa Qb9 QalQ Qac Qad Qi8.
Open Scope N_scope.
Local Opaque Yi evaluate.

Theorem YJ2 {F}(en last:state 64 F)bs pl rows n bo arr tx log buf address msg fence first floor:
let builder:=BuilderKeyBuffer buf in
mapped en ->Yau en ->YbH bs tx log bo arr floor ->
Yrm en bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first ->
witer journal_guard journal_body en last ->
mapped last /\Yau last /\YjD en last /\
Yb1 en last bs tx msg fence first /\YHF en last log.
Proof.
intros builder M Links(Before & After & Bo & Arr & _) (rn & prior & L & N & Cap & Dir & Hist & Rt & O & Ext & Cv)W.
pose proof Rt as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _ & _ & _ & _ & _ & Bounds).
assert(Regs:YR bs pl rows n bo arr tx log builder fence first log YH).
{ left;left;right;right;right;left;right;split;reflexivity. }
pose proof(Bounds _ _ Regs)as(Low & _).
assert(Ord:w2n tx+72<=w2n address).
{ pose proof Dir as(hp & outer & members & _ & _ & Id & (_ & (_ & Slot) & _) & _).
apply(proj1(Links bs tx Bs Ts)(Build_record_table 32 20 24 8)address).
- cbn;auto 8.
- rewrite <-Id;exact Slot. }
induction W as[|w wv r u Wi IH Guard Nz Tick B Rr].
- exact(conj M(conj Links(conj(Ymc _ _ eq_refl)(conj
(Ya1 en en bs tx msg fence first eq_refl)(pass_frame en en log eq_refl))))).
- destruct IH as(Mw & Lw & Pw & Pass & Group).
pose proof(Yak2 en w tx first log(n2w 0)address prior rn bs pl rows n bo arr builder msg fence first L
M ltac:(lia)Ord Low Cap N Dir Hist Regs Before ltac:(lia)Rt O Ext Cv Wi)as Live.
assert(Rn:r=None).
{ destruct Rr as[->| ->];[reflexivity|exfalso;pose proof(YfQ journal_body eq_refl _ _ _ B)as Flow;cbn in Flow;contradiction]. }
subst r;split;[exact(YP _ _ _ _ B Mw)|].
destruct(YgCx w u bs pl rows n bo arr tx log buf address msg fence first prior wv Mw Lw Live Guard Nz B)as((Lu & Pu) & Move & Step).
refine(conj Lu(conj(Yn3 en w u Pw Pu)(conj
(YeA en w u bs tx msg fence first Pass Move)_))).
intros b len extra Lo Size Fit Gr.
destruct(Group b len extra Lo Size Fit Gr)as(Gw & Keep).
assert(FitW:forall p,Yo w p ->w2n b+len<=w2n p).
{ intros p P.
destruct Rt as(h0 & _ & _ & _ & Ptr & _ & Lim & _).
destruct(proj2(proj2(proj2 Pw))(w2n h0)(ex_intro _ h0(conj Ptr(conj(N.le_refl _)Lim))))as(hw & Hw & Lhw & _).
unfold Yo in P;rewrite P in Hw;injection Hw as <-.
specialize(Fit h0 Ptr);lia. }
destruct(Step b len extra Lo Size FitW Gw)as(Gu & Keep').
split;[exact Gu|intros a A;exact(eq_trans(Keep' a A)(Keep a A))].
Qed.

Theorem Yc1y {F}(en z:state 64 F)bs pl rows n bo arr tx log buf address msg fence first floor rv:
let builder:=BuilderKeyBuffer buf in
mapped en ->Yau en ->YbH bs tx log bo arr floor ->
Yrm en bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first ->
evaluate(Yh guestFn_state_restore,en)=(Some(panSem.Return rv),z) ->Yau z /\YjD en z.
Proof.
intros builder M Links Bounds Live Run.
destruct(Y0i en z _ Run)as(last & W & _ & ->).
destruct(YJ2 en last bs pl rows n bo arr tx log buf address msg fence first floor
M Links Bounds Live W)as(_ & L & P & _).
exact(conj(Yb8 last(empty_locals last)eq_refl L)
(Yn3 en last _ P(Ymc _ _ eq_refl))).
Qed.
End Qabi.

Module Qa8l.
Import QY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Parameters SourceSemantics.
Import QaA QalQ QasL Qpa Qcj Qv2 QuV QZ Qap QbW QbA Qaq Qad Qae.
Open Scope N_scope.
Import alignment.

Lemma YeCU {F}(x:state 64 F)bs pl rows n bo arr tx log address builder msg fence first prior b len:
YqY x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior ->
YR bs pl rows n bo arr tx log builder fence first b len ->
YEC x tx log b len.
Proof.
intros(count & inners & N & _ & (_ & outer & _ & _ & _ & Id & (_ & (_ & Slot) & _) & _) & Hist &
(hp & old & fresh & warm & Lay) & _ & Ext & Cv)Ob cnt i h r E Lt T H R No c k Seg.
rewrite N in E;injection E as <-.
destruct(Hist i Lt)as(t & key & val & Sl & _ & _ & Known);rewrite T in Sl;injection Sl as <-.
destruct Known as[(off & Io & _ & S)|[Eq|Reg]].
- exfalso;apply No;exists off;split;[cbn in Io|-*;tauto|exact S].
- exfalso;apply No;exists 32;split;[cbn;auto|congruence].
- destruct(Cv _ Reg)as(q & I & A).
destruct(Ext hp old fresh warm Lay)as(Group & _).
destruct(proj1 Group q(in_or_app _ _ _(or_introl I)))as(Rq & Aq).
assert(q=r)by exact(Ya6 x hp h q r Rq R A).
subst q;exact(Aq b len c k Ob Seg).
Qed.

Lemma Ycqj {F}(x y:state 64 F)bs pl rows n bo arr tx log address builder msg fence first:
Yrm x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first ->
YHF x y log ->forall off,off+8<=176 ->Yj y msg off=Yj x msg off.
Proof.
intros Live Pass.
destruct(YdTr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Live)as(prior & L).
pose proof L as(_ & _ & _ & _ & _ & _ & Rt & _).
set(len:=w2n first-w2n fence).
assert(O:YR bs pl rows n bo arr tx log builder fence first fence len)by(right;split;reflexivity).
pose proof(YeCU _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L O)as Sep.
pose proof(YaSg x bs pl rows n bo arr tx log address builder msg fence first prior
(YR bs pl rows n bo arr tx log builder fence first)fence len
(fun _=>False)L Rt O Sep(fun _ Bad=>False_rect _ Bad) (fun _ _ _ _ Bad=>False_rect _ Bad))as G.
destruct Rt as(h & old & fresh & warm & Ptr & _ & _ & _ & _ & Lo & MsgEnd & First & _ & _ & _ & _ & _ & _ & _ & Bounds).
destruct(Bounds _ _ O)as(B & Size & Fit).
assert(U:forall hp,Yo x hp ->w2n fence+len<=w2n hp).
{ intros hp P;unfold Yo in Ptr,P;rewrite Ptr in P;injection P as <-;exact Fit. }
destruct(Pass fence len _ B Size U G)as(_ & Keep).
intros off Small;unfold Yj;apply Keep;unfold YA,len;
rewrite Yq by(pose proof(w2n_lt h);lia);lia.
Qed.

Lemma Ycqi {F}(x y:state 64 F)bs pl rows n bo arr tx log address builder msg fence first child:
Yrm x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first ->
YjD x y ->YHF x y log ->YG child ->
Ybf x child msg ->Ybf y child msg.
Proof.
intros Live(High & _)Pass(Scratch & End & _) (Ac & St).
change(w2n child+280<=2965299200)in End.
assert(C:forall off,off<=176 ->Y8(memory y)child off=Y8(memory x)child off).
{ intros off Small;unfold Y8;f_equal;apply High;change(w2n Yy)with scratchStart;
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(M:forall off,off+8<=176 ->Y8(memory y)msg off=Y8(memory x)msg off).
{ intros off Small;unfold Y8;f_equal.
exact(Ycqj x y bs pl rows n bo arr tx log address builder msg fence first Live Pass off Small). }
unfold Ybf;rewrite !C,!M by lia;auto.
Qed.
End Qa8l.

Module Qa6Q.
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
Import QaA QzN QKl QqH QJB Qqa Qbf QaG QaR QN Qaq Qar Qad.
Open Scope N_scope.
Local Opaque Yi evaluate.


 
Lemma Yasj {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first L:
Yak s bs pl rows n bo arr tx log builder msg fence first ->
YtL s bs pl rows n bo arr tx log builder msg fence first L ->
YZ s bs tx msg fence first
(YFn(YR bs pl rows n bo arr tx log builder fence first)L).
Proof.
intros(hp & old & fresh & warm & Lay)Ext.
destruct(Ext hp old fresh warm Lay)as(G & Ne).
destruct Lay as(H & A & Hi & B & T & Fm & M & End & Bs & Ts & Bl & Tl & Wl & Gr & ND & Bounds).
exists hp,old,fresh,warm.
refine(conj H(conj A(conj Hi(conj B(conj T(conj Fm(conj M(conj End(conj Bs(conj Ts(conj Bl(conj Tl(conj Wl(conj _(conj ND _))))))))))))))).
- split;[|exact(proj2 Gr)].
intros r I;split;[exact(proj1(proj1 Gr r I))|].
intros b len c k[Own|(q & Q & Seg)]Sr;[exact(proj2(proj1 Gr r I)_ _ _ _ Own Sr)|].
exact(proj2 G r q(in_or_app _ _ _(or_intror I))(in_or_app _ _ _(or_introl Q))
(fun E=>Ne q r Q I(eq_sym E))_ _ _ _ Seg Sr).
- intros b len[Own|(r & I & Seg)];[exact(Bounds b len Own)|].
destruct(proj1(proj1 G r(in_or_app _ _ _(or_introl I))))as(Base & _ & Str & Rep).
exact(Ycu s hp _ _ _ _ Rep Base Str b len Seg).
Qed.

 
Lemma YaKg {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first L hp stop:
Yak s bs pl rows n bo arr tx log builder msg fence first ->
YtL s bs pl rows n bo arr tx log builder msg fence first L ->
Yo s hp ->Yo t stop ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall r b len a,List.In r L ->YV r b len ->YA b len a ->memory t a=memory s a) ->
YZ t bs tx msg fence first
(YFn(YR bs pl rows n bo arr tx log builder fence first)L) ->
YtL t bs pl rows n bo arr tx log builder msg fence first L.
Proof.
intros(h & prev & fresh0 & warm0 & Init)Ext H Pt Grow Dom Byte Keep
(hq & o2 & f2 & w2 & Hq & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bo & To & Wo & Gr2 & _)
ht old fresh warm Lay.
pose proof(Yc7 s hp h H(proj1 Init))as Eq;subst h.
pose proof(Yc7 t stop hq Pt Hq)as Eq;subst hq.
pose proof(Yc7 t stop ht Pt(proj1 Lay))as Eq;subst ht.
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bl & Tl & Wl & Gr & _).
assert(RdL:forall x,List.In x((old++fresh)++warm) ->Ybb t stop x)by(intros x I;exact(proj1(proj1 Gr x I))).
assert(RdO:forall x,List.In x((o2++f2)++w2) ->Ybb t stop x)by(intros x I;exact(proj1(proj1 Gr2 x I))).
assert(Eo:old=o2)by(apply(Yxw t bs _ stop stop old o2 Bl Bo);intros x I;[apply RdL|apply RdO];apply in_or_app;left;apply in_or_app;left;exact I).
assert(Ef:fresh=f2)by(apply(Yxw t tx _ stop stop fresh f2 Tl To);intros x I;[apply RdL|apply RdO];apply in_or_app;left;apply in_or_app;right;exact I).
assert(Ew:warm=w2)by(apply(Yxw t msg _ stop stop warm w2 Wl Wo);intros x I;[apply RdL|apply RdO];apply in_or_app;right;exact I).
subst o2 f2 w2.
pose proof(proj1(Ext hp prev fresh0 warm0 Init))as G0.
pose proof(Ywe s hp _ _ L(fun x I=>in_or_app _ _ _(or_introl I))G0)as Sub.
pose proof(Yki s t hp stop _ L Sub Grow Dom Byte Keep)as G.
assert(Cross:forall r q,List.In r L ->List.In q((old++fresh)++warm) ->Yat(YV r)q).
{ intros r q I J b len c k Sr Sq.
apply(proj2(proj1 Gr2 q J)b len c k);[right;exists r;auto|exact Sq]. }
split.
- split.
+ intros r I;apply in_app_or in I as[I|I];[exact(proj1 G r I)|exact(proj1 Gr r I)].
+ intros r q I J Ne;apply in_app_or in I as[I|I];apply in_app_or in J as[J|J].
* exact(proj2 G r q I J Ne).
* intros b len c k Sq Sr;pose proof(Cross r q I J c k b len Sr Sq);unfold YS in *;lia.
* exact(Cross q r J I).
* exact(proj2 Gr r q I J Ne).
- intros r q I J E.
pose proof(Cross r q I J(Yv r)88(Yv q)88
(or_introl(conj eq_refl eq_refl))(or_introl(conj eq_refl eq_refl)))as Dis.
unfold YS in Dis;rewrite E in Dis;lia.
Qed.
End Qa6Q.

Module Qnb.
 
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QJ Qac QU Qa5 Qbj Qa1 QaZ QgS QY Qap Qas QaE Qcz Qjq Qjy QmV Qcj Qld QcC QdI Qv2 QaQ QbE.

Open Scope N_scope.

 
Definition Y1n {F}(s:state 64 F)child:=exists bs pl rows n bo arr tx log buf address msg fence first floor,
Yau s /\YbH bs tx log bo arr floor /\
Yrm s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first /\
YG child /\Ybf s child msg.
 
Definition YgSM {F}(s:state 64 F)child:=~YWZ s \/Yj s child 160<>panSem.Word(n2w 0).

 
Definition YdpA {F}(ready mid:state 64 F)(rec child:word 64):Prop:=
YBQ mid child /\
(forall a,w2n rec<=w2n a ->(w2n a<w2n child \/w2n child+280<=w2n a) ->memory mid a=memory ready a) /\
spendable mid child<=spendable ready child.
Definition YbV3 {F}(start:state 64 F)(cut:N):Prop:=
forall fin ready mid child rec,reached QG.entry_call start Qcz.finish_body fin ->YD fin child ->
FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) ->
reached Qcz.finish_body fin Yco ready ->Yl ready=Yl fin ->
Ya ready(strlit "child")child ->Ya ready(strlit "kind")(n2w 2) ->Yj ready child 160=panSem.Word(n2w 0) ->
YBQ ready child ->evaluate(Yco,ready)=(None,mid) ->cut<=clock mid ->YdpA ready mid rec child.

 
Definition Yf1 {F}(start:state 64 F)(cut:N):Prop:=
(forall head pre child,reached QG.entry_call start driver head ->QbE.driver_prefix head pre ->Yal Yap pre=true ->
cut+1<=clock pre ->YD(dec_clock pre)child ->YBQ(dec_clock pre)child) /\
(forall head pre site fin child,reached QG.entry_call start driver head ->QbE.driver_prefix head pre ->Yal Yap pre=true ->
cut+1<=clock pre ->follows_route Yvv YU(dec_clock pre)Ylz site ->Yl fin=Yl site ->
reached QG.entry_call start Qcz.finish_body fin ->YD(dec_clock pre)child ->
YgSM(dec_clock pre)child ->Y1n(dec_clock pre)child) /\
YbV3 start cut.
End Qnb.

Module QAd.
Import Lia.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import QY Qak QU QN QT QJ QrK QyX QapY Qr3 Qar.
Import alignment.
Import QQ QaqN QXu Qcd QlE Qmx Qli QcD Qae QZ QaL QaiB Qab Qa4 Qad Qim Qac Qoi Qbx Qa9.
Import Qbf QaIl QGG Qx2 Qah Qu7 QaI Qk2 Ql2 QV0 QkQ QeH Qba QF6 QeE.
Import QaO7 QFW QEF QaD Qj8 QaLe.
Import QIc QaS3 QaAh QG5 QaY ProtectedGlobal Qik.
Import QIv Qdf Qaf QaB.
Import QHP QGZ QaDo Qaq.

Import QF7 QaZZ.
Import Qb9n.
Import QaS4 QaCg.
Import Qa0Y.
Import Qa2Y QIT.
Import QFG QBf.
Import Qaa QCH QbA Qap QBQ QgW QC3 QaR Qbl QaF6 QaO8.

Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import Parameters.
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
Import finite_map alist.
Import extra.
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
Import QCL QlZ.
Import QN QQ Qa3 QJ Qao QU QaG QrK Qge QyX QaD Qae Qat Qee Qbc Qa0 Qik Qdl QbD Qbe Qag QCQ Qie Qi8 QjK Qd9 Qro QdP Qcw QxD QZ Qkp.
Import alignment.

Import QbY QnW Qff Qee Qan.
Import Qqa QeN QhY Qmt Qla Qak QhF Qbe.
Import QCL QJL Qbb.
Import QFB QEK Qy3 Qcj QbA Qap QkV Qax Qbt QGT QN Qa6 Qby QaD.
Import QHK QA6 QD8 QIX QDy QzQ Qav QgW Qsz QrC Qbc QxD QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd Qcr QlZ Qas Qgr.
Import QLV QG5 QLn Qa3 QaC Qdf QIv QIc QIT Qim Qab QGZ Qu7.
Import QCQ Qac.
Import Qar QaA QbC Qb5 Qbn Qbf.
Import QaR QbW Qcd.
Import QKl.
Import QH4 Qbs Qgt QaG.
Import Qie QD5 QGf QCw QeH Qba Qah QzJ QLc QuG QQ QaB QBY.
Import QLk.
Import QxW QFy QwO Ql2.
Import QLJ QEF.
Import QMV.
Import Qa9 QaI QeE Qjc.
Import QEb.
Import QJB QDl QFW Qoi.


Import QLb QMO Qbm.
Import QNh.
Import QNz QJ7 QHP.
Import QGG Qx2 QF7.
Import QNU.
Import QFN QNc Qli.
Import QLt Qge QnS.
Import QNd QNV QG4 Qag.
Import QNl QkQ QnD Qjo QaL.
Import QOB QNE.
Import QdR QaO Qco QaT Qsj.
Import QOD QzN QJl QqH QdL.
Import QOZ Qi8 QxC QL3 Qj8.
Import QN2 QMm QNN QOQ Qv2 QQO Qbre QFG QCH QBQ QBf Qr3 Qaq QrK QZ Qep.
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
Import QaA QgD Qas QT QdI QQO Qv2 QaKA QaD Qdf Qj8 QQ QbN7 QN QaO QcC.
Import Qpa Qb9 QalQ Qac Qad Qi8.
Import QY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Parameters SourceSemantics.
Import QaA QalQ QasL Qpa Qcj Qv2 QuV QZ Qap QbW QbA Qaq Qad Qae.
Import alignment.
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
Import QaA QzN QKl QqH QJB Qqa Qbf QaG QaR QN Qaq Qar Qad.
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
Import Qaz Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk.
Import Qa4 Qfp Qhy QbT Qaq.
Import alignment.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import QuA.
Import QaA QbC.
Import QcP.
Import QmM Qk2 QzM Qjo QaG Qbf Qe0 QbV Qgr Qq3 ProtectedGlobal Qah.
Import QR4 QBo QOY QcD QnD Qcd.
Import Qap QbW QgW QaEY QbA.
Import QaO8 QaR Qu7 QBQ Qr3 Qac0 QaO.
Import QCH QBf QFG QaAh.
Import QF7 QaIJ Qj8 QaD QaF6 QaDo Qx2.
Import Q6D Qabi Qa8l Qa6Q QnA QdL QgD Qcj Qld.
Import Qnb.

Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem Yjvv {F}(u v:state 64 F)tx floor log buf address prior count(initial:word 64)child warm_floor a b:
mapped u ->w2n tx+72<=w2n address ->w2n initial<=YbC ->Yo u warm_floor ->YG child ->
FLOOKUP(globals u)journal_key=Some(ValWord count) ->0<w2n count<=w2n initial ->
YM3 u tx floor log buf address prior(w2n count) ->
YrX u log(w2n initial)(Yvx u tx address prior) ->YeH u warm_floor child a b ->
(forall en hp outer rows,Yl en=Yl(set_global journal_key(ValWord(count-n2w 1)%w)u) ->
Ym1 u tx hp log buf outer rows ->Yv outer=address ->
(forall ptr,YfM rows ptr <->YfM prior ptr) ->
exists bs msg fence first owns,YZ en bs tx msg fence first owns /\
(forall r,List.In r rows ->forall c n,YV r c n ->owns c n) /\
Y8(memory en)child 168=Y8(memory en)msg 152 /\Y8(memory en)child 176=Y8(memory en)msg 160) ->
evaluate(journal_body,u)=(None,v) ->YeH v warm_floor child a b /\(forall x,w2n Yy<=w2n x ->memory v x=memory u x).
Proof.
intros Mu Ord Cap Floor Fr Count Range(hp & outer & rows & Registry & Grow & Id & Dir & Ptr & Keys & Inner)Hist Warm Sites Run.
pose proof Dir as(_ & _ & _ & _ & H & Fit & J & _ & (R & L & _) & _).
assert(At0:warm_floor=hp)by(unfold Yo in Floor,H;rewrite H in Floor;injection Floor;auto).
assert(FloorLe:w2n warm_floor<=w2n hp)by(rewrite At0;lia).
pose proof(Yil u hp outer _ _ R(or_introl(conj eq_refl eq_refl)))as Header.
assert(TxEnd:w2n tx+72<=w2n hp)by(rewrite <-Id in Ord;lia).
destruct(YbxS u v log count(proj1 Mu)J Count(proj1 Range)Run)as(en & fin & out & T & K & Before & After & Branch).
pose proof(YeCX u u log(w2n count)(w2n initial)_ Hist ltac:(lia)Cap ltac:(pose proof(w2n_lt hp);lia) (fun x _=>eq_refl))as Current.
assert(Lt:w2n(count-n2w 1)%w<w2n count)by(rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n count);lia);change(w2n count-1<w2n count);lia).
destruct(Current _ Lt)as(tab & key & val & Tab0 & Key0 & Val0 & Allowed).
rewrite Tab0 in T;rewrite Key0 in K.
pose proof(Ydq5 u en tx hp log buf outer rows _ Dir TxEnd Before)as Den.
assert(Entry:Yag6 u en tx log).
{ intros x Cell;exact(f_equal(fun z:state 64 F=>memory z x)Before). }
assert(We:YeH en warm_floor child a b)by exact(Yb9E u en warm_floor child a b(f_equal(@memory _ _)Before)(f_equal(@memaddrs _ _)Before)(f_equal(@be _ _)Before)Warm).
assert(Lift:(YeH fin warm_floor child a b /\
(forall x,w2n Yy<=w2n x ->memory fin x=memory en x)) ->
YeH v warm_floor child a b /\(forall x,w2n Yy<=w2n x ->memory v x=memory u x)).
{ intros(Rows & High);split.
- exact(Yb9E fin v warm_floor child a b(f_equal(@memory _ _)After)(f_equal(@memaddrs _ _)After)(f_equal(@be _ _)After)Rows).
- intros x Above;exact(eq_trans(f_equal(fun z:state 64 F=>memory z x)After)(eq_trans(High x Above)(f_equal(fun z:state 64 F=>memory z x)Before))). }
apply Lift.
destruct Branch as[(At & Del)|(At & SetRun & V)].
all:assert(Known:Yvx en tx(Yv outer)rows tab key);
[destruct Allowed as[(off & Ix & Slot)|[Eq|Reg]];
[left;exists off;split;[exact Ix|];
refine(YgUQ u en tx log off tab _ _ _ Entry Slot);
[pose proof(w2n_lt address);lia|destruct Ix as[<-|[<-|[<-|[]]]];lia|exact(Qbl.YbN _ _ _ _ At)]
|right;left;congruence|right;right;exact(proj2(Registry tab)Reg)]|].
- destruct(Sites en hp outer rows Before Dir Id Registry)as(bs & msg & fence & first & owns & Group & Cov & Ac & St).
destruct(YfDf en bs tx hp log buf outer rows msg fence first owns child warm_floor a b tab key Group Den Cov We Ac St Known)as(r & Eq & Ready & Aa & Ab).
apply(Ye2I en fin warm_floor hp child a b r out We Fr ltac:(lia)Ready Aa Ab(proj1(proj2(proj2(proj2(proj2 Den)))))Fit(path_mapped _ _ _ _ Mu At)ltac:(rewrite Eq;exact T)).
right;exact Del.
- destruct(Sites en hp outer rows Before Dir Id Registry)as(bs & msg & fence & first & owns & Group & Cov & Ac & St).
destruct(YfDf en bs tx hp log buf outer rows msg fence first owns child warm_floor a b tab key Group Den Cov We Ac St Known)as(r & Eq & Ready & Aa & Ab).
apply(Ye2I en fin warm_floor hp child a b r out We Fr ltac:(lia)Ready Aa Ab(proj1(proj2(proj2(proj2(proj2 Den)))))Fit(path_mapped _ _ _ _ Mu At)ltac:(rewrite Eq;exact T)).
left;exists key,val;rewrite Val0 in V;auto.
Qed.

Lemma Yj0o {F}(x y:state 64 F)bs tx msg fence first owns i:
Yl y=Yl(set_global journal_key(ValWord i)x) ->
YZ x bs tx msg fence first owns ->YZ y bs tx msg fence first owns.
Proof.
intros Fr(hp & old & fresh & warm & H & A & Hi & B & T & Fm & M & End & Bs & Ts & Bl & Tl & Wl & Gr & ND & Bounds).
assert(Mem:memory y=memory x)by exact(f_equal(@memory 64 F)Fr).
assert(Dom:memaddrs y=memaddrs x)by exact(f_equal(@memaddrs 64 F)Fr).
assert(Byt:be y=be x)by exact(f_equal(@be 64 F)Fr).
assert(Gl:forall k,k<>journal_key ->FLOOKUP(globals y)k=FLOOKUP(globals x)k).
{ intros k Ne;rewrite(f_equal(@globals 64 F)Fr:globals y=globals(set_global journal_key(ValWord i)x)).
cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;match goal with |-context[if ?c then _ else _]=>destruct c as[E|E]end;[congruence|reflexivity]. }
assert(Rows:forall base specs items,List.Forall2(YaP x base)specs items ->List.Forall2(YaP y base)specs items).
{ intros base specs items All;induction All as[|spec r specs items((Ma & Ce) & W)All IH];constructor;[|exact IH].
split;[split;[rewrite Dom;exact Ma|unfold Yj in *;rewrite Mem;exact Ce]|exact W]. }
exists hp,old,fresh,warm.
unfold Yo in *.
split;[rewrite Gl by discriminate;exact H|].
split;[exact A|split;[exact Hi|split;[exact B|split;[exact T|split;[exact Fm|split;[exact M|split;[exact End|]]]]]]].
split;[rewrite Gl by discriminate;exact Bs|split;[rewrite Gl by discriminate;exact Ts|]].
split;[exact(Rows _ _ _ Bl)|split;[exact(Rows _ _ _ Tl)|split;[exact(Rows _ _ _ Wl)|split;[|exact(conj ND Bounds)]]]].
refine(Yki x y hp hp _ _ Gr(N.le_refl _)Dom Byt _).
intros r b len a _ _ _;now rewrite Mem.
Qed.

 
Theorem Yjvu {F}(e last:state 64 F)bs pl rows n bo arr tx log buf address msg fence first floor child:
let builder:=BuilderKeyBuffer buf in
mapped e ->Yau e ->YbH bs tx log bo arr floor ->
Yrm e bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first ->
YG child ->Ybf e child msg ->YBQ e child ->
witer Qj8.journal_guard journal_body e last ->
YBQ last child /\(forall x,w2n Yy<=w2n x ->memory last x=memory e x) /\
mapped last /\Yau last /\Ybf last child msg /\
Yrm last bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first.
Proof.
intros builder M Links Bounds Live Fc Ml(h0 & a & b & Room & Seed)W.
pose proof Live as(rn & prior & L & Rn & Cap & Dir & Hist & Rt & Own & Ext & Cv).
assert(Low:88<=w2n log /\88<=w2n tx /\w2n tx+72<=w2n address /\w2n bs+80<=w2n log /\w2n log+YH<=w2n tx /\
YR bs pl rows n bo arr tx log builder fence first log YH).
{ destruct Bounds as(Before & After & Bo & Arr & _).
assert(Regs:YR bs pl rows n bo arr tx log builder fence first log YH).
{ left;left;right;right;right;left;right;split;reflexivity. }
pose proof Rt as(h2 & os2 & fs2 & ws2 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bd).
pose proof(proj1(Bd _ _ Regs))as Lo.
assert(Ord:w2n tx+72<=w2n address).
{ pose proof Rt as(h1 & os1 & fs1 & ws1 & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
pose proof Dir as(hp & outer & members & _ & _ & Id & (_ & (_ & Slot) & _) & _).
apply(proj1(Links bs tx Bs Ts)(Build_record_table 32 20 24 8)address);[cbn;auto 8|rewrite <-Id;exact Slot]. }
repeat split;try assumption;lia. }
destruct Low as(LogLow & TxLow & Ord & Before & After & Regs).
assert(Heads:forall w,witer Qj8.journal_guard journal_body e w ->
mapped w /\Yau w /\(forall x,w2n Yy<=w2n x ->memory w x=memory e x) /\Ybf w child msg /\
Yrm w bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first).
{ intros w Wi.
destruct(YJ2 e w bs pl rows n bo arr tx log buf address msg fence first floor M Links Bounds Live Wi)as(Mw & Lw & Pw & _ & Gw).
refine(conj Mw(conj Lw(conj(proj1 Pw)(conj(Ycqi e w bs pl rows n bo arr tx log address builder msg fence first child Live Pw Gw Fc Ml)_)))).
exact(YkLv e w tx first log(n2w 0)address prior rn bs pl rows n bo arr builder msg fence first L
M TxLow Ord LogLow Cap Rn Dir Hist Regs Before After Rt Own Ext Cv Wi). }
assert(Rebase:forall w h,witer Qj8.journal_guard journal_body e w ->YeH w h child a b ->
exists top,Yo w top /\YeH w top child a b).
{ intros w h Wi R;destruct(Heads w Wi)as(_ & _ & _ & (Ac & St) & (_ & _ & Lw & _ & _ & _ & _ & Rw & _ & Ew & _)).
pose proof(Yasj w bs pl rows n bo arr tx log builder msg fence first Lw Rw Ew)as G.
pose proof G as(top & _ & _ & _ & Ht & _);exists top;split;[exact Ht|].
exact(Yxf w bs tx top msg fence first _ child h a b G Ht R Ac St). }
assert(Rows:forall w,witer Qj8.journal_guard journal_body e w ->exists h,YeH w h child a b).
{ intros w Wi;induction Wi as[|w wv r u Wi IH G Nz Tick Step Flow];[exists h0;exact Seed|].
destruct IH as(h & R);destruct(Rebase w h Wi R)as(top & Ht & Rt0).
destruct(Heads w Wi)as(Mw & _ & _ & Lk & Lv).
assert(r=None)by(destruct Flow as[->| ->];[reflexivity|pose proof(YfQ journal_body eq_refl _ _ _ Step)as X;contradiction]);subst r.
destruct(Y6v w(dec_clock w)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Lv)as(count & pr & Lw & Cw & Capw & Dw & Hw & Rw & _ & Ew & Cvw).
destruct(Yaj1 w wv G Nz)as(snap & value & _ & Found & Pos).
assert(value=count)by(change(FLOOKUP(globals(dec_clock w))journal_key=Some(ValWord value))in Found;rewrite Cw in Found;injection Found;auto);subst value.
exists top;refine(proj1(Yjvv(dec_clock w)u tx first log(n2w 0)address pr count count child top a b
Mw Ord Capw Ht Fc Cw _ Dw Hw(Yb9E w(dec_clock w)top child a b eq_refl eq_refl eq_refl Rt0)_ Step)).
- lia.
- intros en hp outer rws Fr Dn Id Reg.
pose proof(YeoB(dec_clock w)bs pl rows n bo arr tx log builder msg fence first(n2w 0)address pr Lw Ew Cvw)as Dx.
pose proof Dn as(_ & _ & _ & _ & Hn & _ & _ & _ & (_ & _ & Rk & _) & _).
pose proof(Yasj(dec_clock w)bs pl rows n bo arr tx log builder msg fence first _ Rw(Dx hp outer rws Hn Id Reg Dn))as G2.
exists bs,msg,fence,first,(YFn(YR bs pl rows n bo arr tx log builder fence first)(List.filter(fun r=>bool_decide(Yas r=32))rws)).
split;[exact(Yj0o(dec_clock w)en bs tx msg fence first _ _ Fr G2)|split].
+ intros r I c k Seg;right;exists r;split;[|exact Seg].
apply filter_In;split;[exact I|apply bool_decide_spec;exact(proj1(proj1(proj2(Rk r I))))].
+ assert(Me:memory en=memory w)by exact(f_equal(@memory 64 F)Fr);rewrite Me;exact Lk. }
destruct(Rows last W)as(h & R);destruct(Heads last W)as(Ml' & Ll & High & Lk & Lv).
split;[exists h,a,b;split;[exact Room|exact R]|exact(conj High(conj Ml'(conj Ll(conj Lk Lv))))].
Qed.

Lemma YarS {F}(x y:state 64 F)child:Yl y=Yl x ->Y1n x child ->Y1n y child.
Proof.
intros E(bs & pl & rows & n & bo & arr & tx & log & buf & address & msg & fence & first & floor & Links & Bounds & Live & Fc & Ml).
exists bs,pl,rows,n,bo,arr,tx,log,buf,address,msg,fence,first,floor.
exact(conj(Yb8 x y E Links)(conj Bounds(conj(Y6v x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E Live)
(conj Fc(Ym7 x y child msg(f_equal(@memory 64 F)E)Ml))))).
Qed.
Theorem YdEs {F}(e last:state 64 F)child:
mapped e ->Y1n e child ->YBQ e child ->witer Qj8.journal_guard journal_body e last ->
YBQ last child /\(forall x,w2n Yy<=w2n x ->memory last x=memory e x) /\Y1n last child.
Proof.
intros M(bs & pl & rows & n & bo & arr & tx & log & buf & address & msg & fence & first & floor & Links & Bounds & Live & Fc & Ml)Seed W.
destruct(Yjvu e last bs pl rows n bo arr tx log buf address msg fence first floor child M Links Bounds Live Fc Ml Seed W)as(R & High & _ & Ll & Lk & Lv).
split;[exact R|split;[exact High|]].
exists bs,pl,rows,n,bo,arr,tx,log,buf,address,msg,fence,first,floor;exact(conj Ll(conj Bounds(conj Lv(conj Fc Lk)))).
Qed.
End QAd.

Module QaPc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import panLang.
Import Ast.
Import QJ Qaf Qac QT QN Qhj Qav Qam QdH QaK5 QaB QcE QU QQ QaJ QaF QZ Qaa QaE Qit Q4i Qre Qfc QdE.
Open Scope N_scope.
Import Parameters.
Import QG Qi3 QaCC QAE Qj8 QaC Qdu Qbt QhJ Qaq5 QhL QaJH QaGt Qaj Qai QbG Qab QA5 Qaw Qjm QQ.
Import lemmas.
Local Opaque evaluate Yi.
Import Qak6 Qoq Qep Qat QaX Qak.
Import Qc0 Qao Qc5.
Lemma YfUw {F}(s t:state 64 F)(P:state 64 F->Prop)lower:
code s=Yi ->
(forall x y,Yl y=Yl x ->P x ->P y) ->
(forall q args x body ls rt v z,reached Qep.epilogue_call s q x ->
YJ q(strlit "state_restore")args ->QJ.entry_call x(strlit "state_restore")args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(Some(panSem.Return v),z) ->
lower<=clock z ->P call ->P z) ->
evaluate(Qep.epilogue_call,s)=(None,t) ->lower<=clock t ->P s ->P t.
Proof.
intros C Move Restore Run Cut Ps.
destruct(YbI _ _ _ _ _ Run Logic.I)as(vs & b & ls & rt & rv & z & Args & L & Body & _ & ->).
assert(Fn:FLOOKUP Yi(strlit "frame_epilogue")=Some([],(Yh guestFn_frame_epilogue,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn L)as ->.
set(en:=set_locals ls(dec_clock s))in *.
assert(Hit:reached Qep.epilogue_call s(Yh guestFn_frame_epilogue)en).
{ eapply reached_child;[apply reached_root|apply called_run with(rt:=rt)].
exists vs;exact(conj Args(conj L(YkY _ _ _ _ Run))). }
cbv[Yh guestFn_frame_epilogue body]in Body,Hit.
lazymatch type of Body with evaluate(Seq ?p _,_)=_=>destruct(Ydl _ _ _ _ _(fun x y v H=>Yih p eq_refl x y _ H)Body)as(mid & Choose & End);
pose proof(reached_child _ _ _ _ _ _ Hit(seq_left_run _ _ en))as IfSite end.
assert(Final:Yl(set_locals(locals s)z)=Yl mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;try discriminate End;injection End as _ <-;reflexivity. }
apply(Move mid _ Final).
assert(Pen:P en)by exact(Move s en eq_refl Ps).
rewrite evaluate_eqn in Choose;cbn[evaluate_body]in Choose.
lazymatch type of IfSite with reached _ _(If ?g ?a ?b)_=>
destruct(eval en g)as[[[w]| |]|]eqn:G in Choose;try discriminate Choose;
pose proof(branch_run g a b en w G)as Arm end.
destruct(negb _)in Choose,Arm.
- pose proof(reached_child _ _ _ _ _ _ IfSite Arm)as Site.
destruct(YbI _ _ _ _ _ Choose Logic.I)as(vs2 & p & locals2 & shape2 & value & out & Args2 & Lookup & E & _ & ->).
apply(Move out(set_locals(locals en)out)eq_refl).
refine(Restore _ _ en p locals2 shape2 value out Site(conj eq_refl eq_refl)_ E _(Move en(set_locals locals2(dec_clock en))eq_refl Pen)).
+ exists vs2;exact(conj Args2(conj Lookup(YkY _ _ _ _ Choose))).
+ pose proof(evaluate_clock _ _ _ _ End)as ClockEnd;cbn[set_locals clock]in Cut,ClockEnd|-*;lia.
- rewrite evaluate_eqn in Choose;injection Choose as <-;exact Pen.
Qed.
End QaPc.

Module QcXQ.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qae.
Import QY QN QrK Qr3 Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import Qcd Qad.
Import QGG Qaq Qu7.
Import QEF.
Import QBf.
 
Lemma storage_only {F}(s:state 64 F)tx hp log buf outer rows:
let xs:=List.filter(fun r=>bool_decide(Yas r=32))rows in
Ym1 s tx hp log buf outer rows ->
Ym1 s tx hp log buf outer xs /\
(forall ptr,YfM xs ptr <->YfM rows ptr).
Proof.
intros xs(Ts & Slot & Base & Al & H & Max & J & Cap & (Ro & Lo & Items & Ne) & ns & next & N1 & N2 & Own).
assert(Sub:forall r,List.In r xs ->List.In r rows)by(intros r I;exact(proj1(proj1(filter_In _ _ _)I))).
assert(Eq:forall ptr,YfM xs ptr <->YfM rows ptr).
{ intro ptr;split;intros(r & I & E & Size);exists r;split;auto.
apply filter_In;split;[exact I|apply bool_decide_spec;exact Size]. }
split;[|exact Eq].
refine(conj Ts(conj Slot(conj Base(conj Al(conj H(conj Max(conj J(conj Cap _)))))))).
split.
- split;[exact Ro|split;[exact Lo|split]].
+ intros r I;exact(Items r(Sub r I)).
+ intros r q I K;exact(Ne r q(Sub r I)(Sub q K)).
- exists ns,next;split;[exact N1|split;[exact N2|]].
intros i v A B C;exact(proj2(Eq v)(Own i v A B C)).
Qed.

Theorem YfFi {F}(s t:state 64 F)tx floor log buf address prior count hp stop:
YM3 s tx floor log buf address prior count ->
Yo s hp ->Yo t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->w2n tx+72<=w2n hp ->
memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k[strlit "ts";strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall a,YA tx 72 a ->memory t a=memory s a) ->
(forall i off,w2n i<count ->off+8<=32 ->Yj t(YgA log i)off=Yj s(YgA log i)off) ->
(forall r,YaM s hp r ->
(Yj s tx 32=Word(Yv r) \/ YfM prior(Yv r)) ->
forall b len a,YV r b len ->YA b len a ->memory t a=memory s a) ->
YM3 t tx floor log buf address prior count.
Proof.
intros(h & outer & rows & Reg & Grow & Id & Dir & Ptr & Keys & Inner)H Pt At Span Tx Dom Byte Names TxK Jc Rows.
pose proof Dir as(_ & (_ & Slot) & _ & Al & P & Lim & _ & _ & (R & _ & Items & _) & _).
unfold Yo in H,P;rewrite H in P;injection P as <-.
destruct(storage_only s tx hp log buf outer rows Dir)as(D & Eq).
set(xs:=List.filter(fun r=>bool_decide(Yas r=32))rows)in *.
assert(Key:forall r,Ykv s log count hp r ->Ykv t log count stop r).
{ intros r;apply(YJ7 s t log count count hp stop r r(N.le_refl _)eq_refl).
- intros i o Lt[->| ->];apply Jc;lia.
- intros k(endp & A & B & C & Dk & E);exists endp;refine(conj A(conj B(conj C(conj _ E))));lia. }
exists stop,outer,xs;split;[intro p;rewrite Eq;apply Reg|split;[lia|split;[exact Id|split;[|split]]]].
- refine(Ybaz s t tx hp stop log buf outer xs D Tx Pt At Span Names Dom Byte _).
intros b len a[(-> & ->)|[Seg|(r & I & Seg)]]A.
+ exact(TxK a A).
+ exact(Rows outer R(or_introl Slot)b len a Seg A).
+ apply filter_In in I as(I & Size);apply bool_decide_spec in Size.
refine(Rows r(proj1(Items r I))_ b len a Seg A).
right;apply(proj1(Reg _));exists r;auto.
- intros i Lt S Nonzero;rewrite(Jc i 0 Lt ltac:(lia))in S;rewrite(Jc i 16 Lt ltac:(lia))in Nonzero.
destruct(Ptr i Lt S Nonzero)as(p & P & RegP);exists p;split;[now rewrite(Jc i 24 Lt ltac:(lia))|exact(proj2(Eq p)RegP)].
- split;[exact(Key outer Keys)|intros r I].
apply filter_In in I as(I & _);destruct(Inner r I)as(L & K);exact(conj L(Key r K)).
Qed.
End QcXQ.

Module Qp7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qar Qaq QY QT.
Open Scope N_scope.
Import QJ7.
Import alignment.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).

Import QbW.
Local Abbreviation setter := (Yh guestFn_htab_set).
Import Qj8 QaD QrK.
Import QuV Qbm QaNl.
Import QcXQ QLt QzN QdL Qcd QZ.
Import Qaoq Qr3 QBf QCH QBQ QaG.
Definition Ybs {F}(x:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L:=
exists prior,(
exists rn,FLOOKUP(globals x)journal_key=Some(ValWord rn) /\w2n rn<=YbC /\
YM3 x tx floor log kbuf address prior(w2n rn) /\
YrX x log(w2n rn)(Yvx x tx address prior) /\
Yak x bs pl rows n bo arr tx log builder msg fence first /\Yte x tx log /\
YtL x bs pl rows n bo arr tx log builder msg fence first L /\
(forall p,YfM prior p ->exists q,List.In q L /\Yv q=p)) /\YPF lo prior.

 
Theorem YbEm {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp stop old fresh warm L:
Ybs s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
Yf5 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
Yf5 t bs pl rows n bo arr tx log builder msg fence first stop old fresh warm ->w2n hp<=w2n stop ->
w2n log+YH<=w2n tx ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap";strlit "ts";strlit "bs"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall a,YA tx 72 a ->memory t a=memory s a) ->
(forall a,YA log YH a ->memory t a=memory s a) ->
(YtL s bs pl rows n bo arr tx log builder msg fence first L ->
YtL t bs pl rows n bo arr tx log builder msg fence first L /\
forall r,List.In r(L++fresh) ->forall b len a,YV r b len ->YA b len a ->memory t a=memory s a) ->
Ybs t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros(prior & (rn & N & Cap & Dir & Hist & _ & OH & Ext & Cv) & Floor)
Lay New Grow After Dom Byte Keys TxK Keep Frame.
pose proof Lay as(H & _ & _ & _ & TX & FM & MF & FH & _ & _ & _ & Tx & _ & Gr & _).
pose proof New as(Pt & At & Max & _).
pose proof(w2n_lt hp)as Top.
destruct(Frame Ext)as(Et & Row).
assert(Txc:forall i,i+8<=72 ->Yj t tx i=Yj s tx i).
{ intros i I;unfold Yj;apply TxK;unfold YA;rewrite Yq by lia;lia. }
assert(Jc:forall i off,w2n i<w2n rn ->off+8<=32 ->Yj t(YgA log i)off=Yj s(YgA log i)off).
{ intros i off Lt O;destruct(Yxp log i ltac:(lia)ltac:(lia))as(P & Q).
unfold Yj;apply Keep.
unfold YA;rewrite Yq by lia;lia. }
assert(Member:forall off r,List.In off[16;32;48;64] ->Yj s tx off=Word(Yv r) ->YaM s hp r ->List.In r fresh).
{ intros off r I Slot R.
destruct(YUJ off I)as(spec & Tin & _ & Eq);subst off.
destruct(Ybg s tx _ _ spec Tx Tin)as(pre & q & post & E & ((_ & Sl) & _)).
assert(Iq:List.In q fresh)by(rewrite E;apply in_elt).
assert(q=r)by(apply(Ya6 s hp hp q r(proj1(proj1 Gr q
(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror Iq))))))(proj1 R));congruence).
congruence. }
assert(Nt:FLOOKUP(globals t)journal_key=Some(ValWord rn))by(rewrite Keys by(now left);exact N).
exists prior;split;[|exact Floor].
exists rn;refine(conj Nt(conj Cap(conj _(conj _(conj(ex_intro _ stop(ex_intro _ old(ex_intro _ fresh(ex_intro _ warm New))))(conj _(conj Et Cv))))))).
- refine(YfFi s t tx floor log kbuf address prior(w2n rn)hp stop Dir H Pt At(conj Grow Max)ltac:(lia)Dom Byte _ TxK Jc _).
+ intros k I;apply Keys;cbn in I|-*;tauto.
+ intros r R Hit;apply(Row r);apply in_or_app.
destruct Hit as[Slot|Reg];[right;exact(Member 32 r ltac:(cbn;auto)Slot R)|left].
destruct(Cv _ Reg)as(q & I & E).
pose proof(proj1(proj1(proj1(Ext hp old fresh warm Lay))q(in_or_app _ _ _(or_introl I))))as Ready.
assert(q=r)by exact(Ya6 s hp hp q r Ready(proj1 R)E);congruence.
- intros i Lt;destruct(Hist i Lt)as(tab & key & val & A & B & C & Known).
exists tab,key,val;rewrite !Jc by lia;refine(conj A(conj B(conj C _))).
destruct Known as[(off & I & Addr & Slot)|K];[left|now right].
exists off;split;[exact I|split;[now rewrite Dom|]].
rewrite Txc by(destruct I as[<-|[<-|[<-|[]]]];lia);exact Slot.
- apply(YaCN s t tx log hp rn stop rn H N(N.le_refl _)OH Pt Grow Nt Dom Byte).
+ intros off r I Slot R;apply(Row r);apply in_or_app;right;exact(Member off r ltac:(cbn in I|-*;tauto)Slot R).
+ exact Txc.
+ intros i off Lt[->| ->];apply Jc;lia.
Qed.

Theorem YfZs {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp stop old fresh warm L:
Ybs s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
Yf5 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
Yf5 t bs pl rows n bo arr tx log builder msg fence first stop old fresh warm ->w2n hp<=w2n stop ->
w2n log+YH<=w2n tx ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap";strlit "ts";strlit "bs"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall a,YA tx 72 a ->memory t a=memory s a) ->
(forall a,YA log YH a ->memory t a=memory s a) ->
(YtL s bs pl rows n bo arr tx log builder msg fence first L ->
YtL t bs pl rows n bo arr tx log builder msg fence first L /\
forall r,List.In r(L++fresh) ->forall b len a,YV r b len ->YA b len a ->memory t a=memory s a) ->
YjE t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Proof.
intros Rows Lay New Grow After Dom Byte Keys TxK Keep Frame.
destruct(YbEm s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp stop old fresh warm L
Rows Lay New Grow After Dom Byte Keys TxK Keep Frame)as(prior & (rn & State) & Floor).
exists prior;split;[exists rn,L;exact State|exact Floor].
Qed.
End Qp7.

Module Qbpl.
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



Import QaA Qbx QaJM Qbb QbM Qas QdU QiI QlH Qcq QY QdJ Qb5 QdL QQ Qbc Qa9 Qbn QbW QSr Qbf QaG Qv9 Qaq Qar QwS Qad Qa4 Qbm QaT Qcb Qae.
Open Scope N_scope.
Theorem Ygfp {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor ceiling hp top os fs:
mapped s ->YEc s bs pl rows n bo arr tx log buf cell dir floor ceiling ->
Yo s hp ->Yo t top ->w2n hp<=w2n top ->w2n tx+72<=w2n hp ->
w2n bs+80<=w2n tx ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(Yae false)=FLOOKUP(globals s)(Yae false) ->
memaddrs t=memaddrs s ->be t=be s ->w2n log<=floor ->w2n log<=w2n arr+128 ->w2n log<=w2n tx ->
List.Forall2(YaP t bs)(block_rows++[YaC])os ->
(forall a,w2n log<=w2n a ->w2n a+8<=ceiling ->memory t a=memory s a) ->
w2n tx+72<=ceiling ->
List.Forall2(YaP s bs)(block_rows++[YaC])os ->
List.Forall2(YaP s tx)tx_rows fs ->
(forall r,List.In r(os++fs) ->Ybb s hp r) ->
(forall r,List.In r(os++fs) ->forall b len a,YV r b len ->YA b len a ->memory t a=memory s a) ->
YEc t bs pl rows n bo arr tx log buf cell dir floor ceiling.
Proof.
intros M(h & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & Reads)
Ptr Stop Grow TxEnd Before Accounts K Dom Byte DirLo IxLo TxLo BlockWord Write TxLow Bl Tr Ready0 RowWords.
unfold Yo in H,Ptr;rewrite Ptr in H;injection H as <-.
set(reg:=Yda(Ybp bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx)in *.
assert(old=os).
{ apply(Yr0 s hp hp bs _ old os B Bl);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl I))))|apply Ready0;apply in_or_app;now left]. }
assert(fresh=fs).
{ apply(Yr0 s hp hp tx _ fresh fs T Tr);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_intror I))))|apply Ready0;apply in_or_app;now right]. }
subst os fs.
assert(Parts:forall b len,Yea s hp dir parts records zones b len ->forall a,YA b len a ->memory t a=memory s a).
{ intros b len Piece a[L U];pose proof(proj1 Reads b len Piece).
pose proof Dir as(_ & _ & _ & _ & _ & Cat).
pose proof(Yun s hp dir parts records zones floor Cat Floor b len Piece).
apply Write;lia. }
assert(Ix:Yay t top index).
{ pose proof(proj2 Reads index Name Ready)as Cap.
destruct Ready as(Base & W & Wide & Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(Yfr s t hp top _ _ _(table_lanes index)_ Live Grow W eq_refl Dom Byte).
intros b len a Seg[L U];pose proof(Cap b len Seg);destruct(Yc1 s hp index b len(conj Base(conj W(conj Wide Live)))Seg);apply Write;lia. }
exists top,parts,records,zones,old,fresh,index;split;[exact Stop|split].
- exact(YoN s t hp top dir parts parts records zones Dir M Dom Byte Stop Grow(or_introl eq_refl)Accounts Parts).
- split.
+ exact BlockWord.
+ split.
* apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a[L U];apply Write;lia]|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
* split;[exact(Yki s t hp top reg _ Group Grow Dom Byte(fun r b len a I=>RowWords r I b len a))|split].
-- intros r I Case;assert(Pre:List.In r old \/exists i,List.In i[8;24;40;56] /\Yj s tx i=Word(Yv r)).
{ destruct Case as[Old|(i & Off & Slot)];[now left|right;exists i;split;[exact Off|]].
unfold Yj in *;rewrite <-Slot;symmetry;apply Write;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite w2n_add,w2n_n2w;change(dimword 64)with 18446744073709551616 in *;pose proof(w2n_lt hp);change(dimword 64)with 18446744073709551616 in *;repeat rewrite N.mod_small by lia;lia. }
destruct(Strong r I Pre)as(Base & W & Wide & Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(Yfr s t hp top _ _ _(table_lanes r)_ Live Grow W eq_refl Dom Byte);exact(RowWords r I).
-- split;[exact Sep|split;[now rewrite K|split;[exact Width|split;[exact Start|split;[exact Ix|split;[exact Apart|split;[exact Scratch|split;[exact Safe|split;[exact Floor|split;[lia|split;[exact Regions|]]]]]]]]]]].
exact(Yacm s t hp top dir parts parts records zones ceiling index Dir Reads Parts Name K Ready Ix).
Qed.

Import lemmas.
Import panLang.
Import Parameters.


 
Theorem Yft1 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns hp top old fresh warm:
mapped s ->YB7 bs pl rows n bo arr tx log buf cell dir msg fence first floor owns s ->
Yf5 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm ->
Yo t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
(forall flag,FLOOKUP(globals t)(Yae flag)=FLOOKUP(globals s)(Yae flag)) ->
memaddrs t=memaddrs s ->be t=be s ->
w2n log<=floor ->w2n log<=w2n arr+128 ->w2n log<=w2n tx ->
(forall a,w2n log<=w2n a ->w2n a+8<=w2n fence ->memory t a=memory s a) ->
Yf5 t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first top old fresh warm ->
(forall r b len a,List.In r((old++fresh)++warm) ->YV r b len ->YA b len a ->memory t a=memory s a) ->
YB7 bs pl rows n bo arr tx log buf cell dir msg fence first floor owns t.
Proof.
intros M(Rt & Cat & P & h & st & H & Nx & Rst & Upper)Lay Hst Al Span BG TG Ac Names Dom Be DirLo IxLo TxLo Early Post LK.
pose proof Post as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bt & Tt & Wt & _).
pose proof Lay as(Hs & AlL & LimL & BsTx & TxEnd & FM & MF & FH & _ & _ & L1 & L2 & L3 & GrL & _).
assert(RL:forall r,List.In r((old++fresh)++warm) ->Ybb s hp r)by(intros r I;exact(proj1(proj1 GrL r I))).
split.
- destruct Rt as(h0 & o & f & w & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & O1 & F1 & W1 & G1 & U & Bounds).
assert(h0=hp)by(unfold Yo in Ptr,Hs;rewrite Hs in Ptr;now injection Ptr);subst h0.
assert(RC:forall r,List.In r((o++f)++w) ->Ybb s hp r)by(intros r I;exact(proj1(proj1 G1 r I))).
assert(E1:old=o)by(apply(Yr0 s hp hp bs _ old o L1 O1);intros r I;[apply RL|apply RC];apply in_or_app;left;apply in_or_app;left;exact I).
assert(E2:fresh=f)by(apply(Yr0 s hp hp tx _ fresh f L2 F1);intros r I;[apply RL|apply RC];apply in_or_app;left;apply in_or_app;right;exact I).
assert(E3:warm=w)by(apply(Yr0 s hp hp msg _ warm w L3 W1);intros r I;[apply RL|apply RC];apply in_or_app;right;exact I).
subst o f w.
exists top,old,fresh,warm.
refine(conj Hst(conj Al(conj(proj2 Span)(conj BsTx(conj TxEnd(conj FM(conj MF(conj(N.le_trans _ _ _ FH(proj1 Span))_)))))))).
destruct Post as(_ & _ & _ & _ & _ & _ & _ & _ & BG' & TG' & _).
refine(conj BG'(conj TG'(conj Bt(conj Tt(conj Wt(conj _(conj U _))))))).
+ exact(Yki s t hp top _ _ G1(proj1 Span)Dom Be LK).
+ intros b len O;specialize(Bounds b len O);lia.
- assert(Ready:forall r,List.In r(old++fresh) ->Ybb s hp r)
by(intros r I;apply RL;apply in_or_app;now left).
split.
+ apply(Ygfp s t bs pl rows n bo arr tx log buf cell dir floor(w2n fence)hp top old fresh M Cat Hs Hst
(proj1 Span)ltac:(lia)BsTx Ac(Names false)Dom Be DirLo IxLo TxLo Bt Early TxEnd L1 L2 Ready).
intros r I b len a Seg C;exact(LK r b len a(in_or_app _ _ _(or_introl I))Seg C).
+ assert(h=hp)by(unfold Yo in H,Hs;rewrite Hs in H;now injection H);subst h.
pose proof(proj1(P hp old fresh st Hs L1 L2 Ready Nx Rst))as Start.
assert(RstV:Yay t top st).
{ destruct Rst as(L & W & Wide & Live).
split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(Yfr s t hp top _ _ _(table_lanes st)_ Live(proj1 Span)W eq_refl Dom Be).
intros b len a Seg C;destruct(Yc1 s hp st b len(conj L(conj W(conj Wide Live)))Seg);specialize(Upper b len Seg);unfold YA in C;apply Early;lia. }
split;[|exists top,st;rewrite Names;exact(conj Hst(conj Nx(conj RstV Upper)))].
intros hp' old' fresh' ix H' B' T' R' G' I'.
assert(ix=st)by(apply(Ya6 t hp' top ix st(YaO t hp' ix I')(YaO t top st RstV));rewrite Names,Nx in G';now injection G').
subst ix.
destruct Post
as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bv & Tv & _ & Gr & _).
assert(Rv:forall r,List.In r(old++fresh) ->Ybb t top r)
by(intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl I))))).
assert(old'=old)by(apply(Yr0 t hp' top bs _ old' old B' Bv);intros r I;[apply R'|apply Rv];apply in_or_app;now left).
assert(fresh'=fresh)by(apply(Yr0 t hp' top tx _ fresh' fresh T' Tv);intros r I;[apply R'|apply Rv];apply in_or_app;now right).
subst old' fresh';exact(P hp old fresh st Hs L1 L2 Ready Nx Rst).
Qed.

Theorem YbUk {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns hp top old fresh warm:
mapped s ->YB7 bs pl rows n bo arr tx log buf cell dir msg fence first floor owns s ->
Yf5 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm ->
Yo t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
(forall flag,FLOOKUP(globals t)(Yae flag)=FLOOKUP(globals s)(Yae flag)) ->
memaddrs t=memaddrs s ->be t=be s ->
w2n log<=floor ->w2n log<=w2n arr+128 ->w2n log<=w2n tx ->
(forall a,w2n log<=w2n a ->w2n a+8<=w2n fence ->memory t a=memory s a) ->
(forall a,YhQ bs tx msg((old++fresh)++warm)a ->memory t a=memory s a) ->
YB7 bs pl rows n bo arr tx log buf cell dir msg fence first floor owns t.
Proof.
intros M Pair Lay Hst Al Span BG TG Ac Names Dom Be DirLo IxLo TxLo Early LK.
refine(Yft1 s t bs pl rows n bo arr tx log buf cell dir msg fence first floor owns hp top old fresh warm
M Pair Lay Hst Al Span BG TG Ac Names Dom Be DirLo IxLo TxLo Early _ _).
- exact(Yqk s t bs pl rows n bo arr tx log _ msg fence first hp top old fresh warm Lay Hst Al Span BG TG Dom Be LK).
- intros r b len a I Seg C;apply LK;right;right;right;exists r,b,len;auto.
Qed.

Lemma YbUj {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns(k:word 64)size:
mapped s ->YB7 bs pl rows n bo arr tx log buf cell dir msg fence first floor owns s ->
Yak s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
w2n log<=floor ->w2n log<=w2n arr+128 ->w2n log<=w2n tx ->
w2n k+size<=w2n log ->(w2n k+size<=w2n bs \/w2n bs+80<=w2n k) ->
(exists b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len /\
w2n b<=w2n k /\w2n k+size<=w2n b+len) ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->YdA s t(w2n k)size ->
YB7 bs pl rows n bo arr tx log buf cell dir msg fence first floor owns t.
Proof.
intros M Pair(hp & old & fresh & warm & Lay)FL Arr Tx High Gap(b & len & R & Low & End)G D B W.
pose proof Lay as(H & A & Cap & _ & TF & FM & _ & _ & _ & _ & _ & _ & _ & Gr & _).
refine(YbUk s t bs pl rows n bo arr tx log buf cell dir msg fence first floor owns hp hp old fresh warm
M Pair Lay _ A(conj(N.le_refl _)Cap)_ _ _ _ D B FL Arr Tx _ _).
- unfold Yo;now rewrite G.
- now rewrite G.
- now rewrite G.
- now rewrite G.
- intros;now rewrite G.
- intros a Above _;apply W;lia.
- intros a[Bs|[T|[Msg|(r & c & l & I & Seg & Cell)]]];apply W;unfold YA in *;try lia.
pose proof(proj2(proj1 Gr r I)b len c l R Seg)as Apart;unfold YS in Apart;lia.
Qed.
End Qbpl.

Module QaV2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QY QT QLt QzN Qp7 QcXQ QZ QaD QrK Qj8 QdL QbW Qaq Qar Qcd.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).

Local Abbreviation setter := (Yh guestFn_htab_set).

 
Definition YagJ {F}(s t:state 64 F)tx hp:=
forall off r,List.In off[16;32;48;64] ->Yj s tx off=Word(Yv r) ->YaM s hp r ->
forall b len a,YV r b len ->YA b len a ->memory t a=memory s a.

Theorem YakP {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp stop old fresh warm old' fresh' warm' L:
Ybs s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
Yf5 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
Yf5 t bs pl rows n bo arr tx log builder msg fence first stop old' fresh' warm' ->w2n hp<=w2n stop ->
w2n log+YH<=w2n tx ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap";strlit "ts";strlit "bs"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall a,YA tx 72 a ->memory t a=memory s a) ->
(forall a,YA log YH a ->memory t a=memory s a) ->
YtL t bs pl rows n bo arr tx log builder msg fence first L ->
YagJ s t tx hp ->
(forall r,List.In r L ->forall b len a,YV r b len ->YA b len a ->memory t a=memory s a) ->
Ybs t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros(prior & (rn & N & Cap & Dir & Hist & _ & OH & Ext & Cv) & Floor)
Lay New Grow After Dom Byte Keys TxK Keep Et Mutable Row.
pose proof Lay as(H & _ & _ & _ & TX & FM & MF & FH & _ & _ & _ & Tx & _ & Gr & _).
pose proof New as(Pt & At & Max & _).
pose proof(w2n_lt hp)as Top.
assert(Txc:forall i,i+8<=72 ->Yj t tx i=Yj s tx i).
{ intros i I;unfold Yj;apply TxK;unfold YA;rewrite Yq by lia;lia. }
assert(Jc:forall i off,w2n i<w2n rn ->off+8<=32 ->Yj t(YgA log i)off=Yj s(YgA log i)off).
{ intros i off Lt O;destruct(Yxp log i ltac:(lia)ltac:(lia))as(P & Q).
unfold Yj;apply Keep.
unfold YA;rewrite Yq by lia;lia. }
assert(Nt:FLOOKUP(globals t)journal_key=Some(ValWord rn))by(rewrite Keys by(now left);exact N).
exists prior;split;[|exact Floor].
exists rn;refine(conj Nt(conj Cap(conj _(conj _(conj(ex_intro _ stop(ex_intro _ old'(ex_intro _ fresh'(ex_intro _ warm' New))))(conj _(conj Et Cv))))))).
- refine(YfFi s t tx floor log kbuf address prior(w2n rn)hp stop Dir H Pt At(conj Grow Max)ltac:(lia)Dom Byte _ TxK Jc _).
+ intros k I;apply Keys;cbn in I|-*;tauto.
+ intros r R[Slot|Reg];[exact(Mutable 32 r ltac:(cbn;auto)Slot R)|apply(Row r)].
destruct(Cv _ Reg)as(q & I & E).
pose proof(proj1(proj1(proj1(Ext hp old fresh warm Lay))q(in_or_app _ _ _(or_introl I))))as Ready.
assert(q=r)by exact(Ya6 s hp hp q r Ready(proj1 R)E);congruence.
- intros i Lt;destruct(Hist i Lt)as(tab & key & val & A & B & C & Known).
exists tab,key,val;rewrite !Jc by lia;refine(conj A(conj B(conj C _))).
destruct Known as[(off & I & Addr & Slot)|K];[left|now right].
exists off;split;[exact I|split;[now rewrite Dom|]].
rewrite Txc by(destruct I as[<-|[<-|[<-|[]]]];lia);exact Slot.
- apply(YaCN s t tx log hp rn stop rn H N(N.le_refl _)OH Pt Grow Nt Dom Byte).
+ intros off r I Slot R;exact(Mutable off r ltac:(cbn in I|-*;tauto)Slot R).
+ exact Txc.
+ intros i off Lt[->| ->];apply Jc;lia.
Qed.
End QaV2.

Module QaOF.
Import Base.
Import words.
Import panSem.
Import QzN QdL QaG QaA Qbn Qbf Qar Qaq Qa4.
Open Scope N_scope.

Theorem YaoZ {F}(s:state 64 F)bs pl rows n bo arr tx log builder fence first hp group r b len:
YcS s hp(YR bs pl rows n bo arr tx log builder fence first)group ->
List.In r group ->YV r b len ->
w2n bs+80<=w2n b.
Proof.
intros Group Member Seg.
destruct(proj1 Group r Member)as((Base & _ & Stride & Ready) & Sep).
pose proof(Ycu s hp _ _ _ _ Ready Base Stride b len Seg)as(Low & Width & End).
assert(Prefix:YR bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88)).
{ left;left;unfold Ybp;right;right;right;right;right;auto. }
pose proof(Sep(n2w 88)_ b len Prefix Seg)as Apart.
unfold YS in Apart;change(w2n(n2w 88:word 64))with 88 in Apart;lia.
Qed.

Theorem YaA2 {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L r b len:
Yf5 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
YtL s bs pl rows n bo arr tx log builder msg fence first L ->
List.In r(L++(old++fresh)++warm) ->YV r b len ->
w2n bs+80<=w2n b.
Proof.
intros Layout Ext Member Seg.
destruct(Ext hp old fresh warm Layout)as(Group & _).
eapply YaoZ;[exact Group|exact Member|exact Seg].
Qed.

Import QNA QEb Qad Qae Qcd Qx2 Qu7 QY QaI Qc9.

Theorem Yb9y {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first kbuf a:
Yak s bs pl rows n bo arr tx log builder msg fence first ->
w2n bs<=w2n log ->Yazn s bs pl rows n bo arr tx log builder msg fence first kbuf a ->
w2n bs<=w2n a.
Proof.
intros(hp & old & fresh & warm & Layout)Log Fp.
change(Yf5 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm)in Layout.
pose proof Layout as(H & _ & _ & Bs & Tx & Fence & _ & _ & _ & _ & _ & _ & _ & Group & _).
destruct Fp as[B|[T|[M|[J|(r & b & len & Row & Seg & Cell)]]]];unfold YA in *;try lia.
assert(Bound:w2n bs<=w2n b);[|lia].
destruct Row as[(h & os & fs & ws & L & Lay & Ext & I)|[(h & off & Ptr & O & Field & Trunc)|(h & outer & peers & Dir & InRow)]].
- pose proof(YaA2 s bs pl rows n bo arr tx log builder msg fence first h os fs ws L r b len Lay Ext I Seg);lia.
- unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
pose proof(Y1D s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm off r Layout O Field Trunc)as I.
pose proof(YaoZ s bs pl rows n bo arr tx log builder fence first hp _ r b len Group I Seg);lia.
- destruct Dir as(_ & _ & _ & _ & _ & _ & _ & _ & (Outer & Bound & Rows & _) & _).
assert(Head:w2n log<=w2n(Yv r) /\YaM s h r).
{ destruct InRow as[->|I];[split;[lia|exact Outer]|destruct(Rows r I)as(R & _ & B & _);split;[lia|exact R]]. }
destruct Head as(B & ((_ & _ & _ & _ & _ & _ & _ & _ & pos & z & ls & free & Lay & _) & _)).
destruct Lay as((K & Nend & Oend) & Key & KeyEnd & _).
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
Qed.
End QaOF.

Module Qbng.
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
Import QtA.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).

 
Theorem YcUq {F}(initial s en fin t:state 64 F)hp owns bs ts arr old o1 dst o2 src rv:
mapped initial ->reached QG.entry_call initial union_body en ->
Yl en=Yl s ->Yl t=Yl fin ->
Ya en(strlit "src")(Yv src) ->Ya en(strlit "dst")(Yv dst) ->
List.In src(old++o1++o2) ->Yas src=Yas dst ->Yay s hp dst ->
Yhn s hp owns bs ts arr old(o1++dst::o2) ->
evaluate(union_body,en)=(Some(panSem.Return rv),fin) ->
exists h a,w2n hp<=w2n h /\Yhn t h owns bs ts arr old(o1++Ydt dst a::o2) /\
Yay t h(Ydt dst a) /\
forall b n x,Ymx owns(old++o1++o2)b n ->YA b n x ->memory t x=memory s x.
Proof.
intros M Root Fen Ft Src Dst Peer Width ReadyD(H & Ah & Hi & Bs & Ts & Bind & TxB & ReadyOld & Grp & ND & Gap & Bounds & KL & KR & Top & OB & OT)Eu.
set(rows:=old++o1++o2).
assert(InEq:forall x,List.In x(old++o1++dst::o2) <->List.In x(dst::rows)).
{ intros x;unfold rows;rewrite !List.in_app_iff;cbn[List.In];rewrite !List.in_app_iff;tauto. }
assert(Hen:Yo en hp)by(change(Yo(Yl en)hp);rewrite Fen;exact H).
assert(ReadyDst:Yay en hp dst)by(change(Yay(Yl en)hp dst);rewrite Fen;exact ReadyD).
assert(GrpE:YcS en hp owns(dst::rows)).
{ apply(YWJ s en hp owns _ Fen);exact(Yaf5 s hp owns _ _ InEq Grp). }
assert(GapE:forall q,List.In q(dst::rows) ->Yat(YBh bs arr)q)by(intros q I;apply Gap;apply InEq;exact I).
assert(Unique:forall q,List.In q rows ->Yv dst<>Yv q).
{ intros q I E.
rewrite List.app_assoc,List.map_app in ND;cbn[List.app List.map]in ND.
apply List.NoDup_remove_2 in ND;apply ND.
rewrite E,<-List.map_app;apply List.in_map;unfold rows in I;rewrite List.app_assoc in I;exact I. }
assert(GB:forall b n,YBh bs arr b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp).
{ intros b n(-> & ->);unfold Yc5;lia. }
destruct(Yd3r initial en fin hp owns(YBh bs arr)dst rows src rv M Root Src Dst Peer Width Unique Bounds GB Hen Ah Hi ReadyDst GrpE GapE Eu)
as(h & a & Hf & Af & Range & _ & ReadyNew & Grp2 & Gap2 & Frame).
assert(DomR:memaddrs t=memaddrs s).
{ change(memaddrs(Yl t)=memaddrs(Yl s));rewrite Ft,<-Fen;change(memaddrs fin=memaddrs en).
exact(proj1(evaluate_invariants _ _ _ _ Eu)). }
assert(ByteR:be t=be s).
{ change(be(Yl t)=be(Yl s));rewrite Ft,<-Fen;change(be fin=be en).
exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Eu)))). }
assert(MemT:forall x,memory t x=memory fin x)by(intros x;exact(f_equal(fun st=>memory st x)Ft)).
assert(MemE:forall x,memory en x=memory s x)by(intros x;exact(f_equal(fun st=>memory st x)Fen)).
assert(Keep:forall b n x,Ymx owns rows b n ->YA b n x ->memory t x=memory s x).
{ intros b n x O W;rewrite MemT,(Frame b n x O W);exact(MemE x). }
assert(Slot:forall base len off',owns base len ->w2n base+len<=dimword 64 ->off'+8<=len ->memory t(base+n2w off')%w=memory s(base+n2w off')%w).
{ intros base len off' O Fit Small;apply(Keep base len);[left;exact O|].
destruct(Bounds base len O)as(Lo & _ & Up).
unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(BsT:FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs)).
{ change(FLOOKUP(globals(Yl t))(strlit "bs")=Some(ValWord bs));rewrite Ft.
change(FLOOKUP(globals fin)(strlit "bs")=Some(ValWord bs)).
rewrite(Yao _ _(proj1 block_pointer_after_init)(union_body,en)(eq_trans(YN _ _(proj1 M)_ _ Root)eq_refl)(proj2(proj2 union_keeps_records))_ _ Eu).
change(FLOOKUP(globals(Yl en))(strlit "bs")=Some(ValWord bs));rewrite Fen;exact Bs. }
assert(TsT:FLOOKUP(globals t)(strlit "ts")=Some(ValWord ts)).
{ change(FLOOKUP(globals(Yl t))(strlit "ts")=Some(ValWord ts));rewrite Ft.
change(FLOOKUP(globals fin)(strlit "ts")=Some(ValWord ts)).
rewrite(Yao _ _(proj1 union_keeps_records)(union_body,en)(YN _ _(proj1 M)_ _ Root)(proj1(proj2 union_keeps_records))_ _ Eu).
change(FLOOKUP(globals(Yl en))(strlit "ts")=Some(ValWord ts));rewrite Fen;exact Ts. }
set(others':=o1++Ydt dst a::o2).
assert(InEq2:forall x,List.In x(Ydt dst a::rows) <->List.In x(old++others')).
{ intros x;unfold rows,others';rewrite !List.in_app_iff;cbn[List.In];rewrite !List.in_app_iff;tauto. }
assert(HT:Yo t h)by(change(Yo(Yl t)h);rewrite Ft;exact Hf).
assert(ReadyT:Yay t h(Ydt dst a))
by(change(Yay(Yl t)h(Ydt dst a));rewrite Ft;exact ReadyNew).
exists h,a;split;[exact(proj1 Range)|split;[|split;[exact ReadyT|exact Keep]]].
split;[exact HT|split;[exact Af|split;[exact(proj2 Range)|split;[exact BsT|split;[exact TsT|split]]]]].
{ apply(YaZ9 s t bs _ old old);[|exact Bind|apply Ybyt].
intros spec I;split;[rewrite DomR;reflexivity|].
unfold Yj;apply(Slot bs 80);[exact OB|destruct(Bounds bs 80 OB);pose proof(w2n_lt hp);lia|exact(YbbO spec I)]. }
split.
{ intros spec I;destruct(TxB spec I)as(q & Iq & ((Dq & Gq) & Bq & Sq)).
assert(Cell:Yj t ts(record_offset spec)=Word(Yv q)).
{ unfold Yj in *;rewrite(Slot ts 72);[exact Gq|exact OT|destruct(Bounds ts 72 OT);pose proof(w2n_lt hp);lia|exact(YBv spec I)]. }
apply List.in_app_or in Iq;destruct Iq as[Iq|[<-|Iq]].
- exists q;split;[unfold others';apply List.in_or_app;left;exact Iq|split;[split;[rewrite DomR;exact Dq|exact Cell]|split;[exact Bq|exact Sq]]].
- exists(Ydt dst a);split;[unfold others';apply List.in_or_app;right;left;reflexivity|].
split;[split;[rewrite DomR;exact Dq|exact Cell]|split;[exact Bq|exact Sq]].
- exists q;split;[unfold others';apply List.in_or_app;right;right;exact Iq|split;[split;[rewrite DomR;exact Dq|exact Cell]|split;[exact Bq|exact Sq]]]. }
split.
{ intros r I;assert(Rr:Yay s hp r)by exact(ReadyOld r I).
destruct Rr as(Base & W & Wide & Cont);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(Yfr s t hp h _ _ _(table_lanes r)_ Cont(proj1 Range)W eq_refl DomR ByteR).
intros b n x Seg Cw;apply(Keep b n x);[right;exists r;split;[unfold rows;rewrite !List.in_app_iff;tauto|exact Seg]|exact Cw]. }
split;[apply(Yaf5 t h owns _ _ InEq2);exact(YWJ fin t h owns _ Ft Grp2)|].
split.
{ unfold others';rewrite !List.map_app;cbn[List.map];rewrite !List.map_app in ND;cbn[List.map]in ND;exact ND. }
split;[intros q I;apply Gap2;apply InEq2;exact I|].
split;[intros b n O;destruct(Bounds b n O);lia|].
repeat split;try assumption;lia.
Qed.
End Qbng.

Module Qay3.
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
Import QY.

Import Qbs Qh3 QaY.
Import Qnd Qaq QbT Qs5.
Import QtH.
Import QXM QXj QaYz Qls Qi5 Qgt Qjd Qak Qdu.
Import QWV.
Import QaZ1 QoG Qbm QzJ QJl QaT Qah Qba Qc8 QaBk Qbx Qa4 Qar Qbb QaO QaZ QJ.
Import QtA Qd0 Qea QaI Qazi QmG Qgn QaX.
Open Scope N_scope.
Local Opaque Yi guestAst.

 
Definition Y72 {F}(s:state 64 F)(tab:word 64)(P:word 64->Prop):=
exists count order nodes,Yaj s tab 24 count /\Yaj s tab 48 order /\Yaj s tab 40 nodes /\
forall j,w2n j<w2n count ->exists i v,memory s(Ye8 order j)=panSem.Word i /\
memory s(YbJ nodes i(n2w 8))=panSem.Word v /\P v.

Local Abbreviation item_body := (Yh guestFn_htab_item).
Local Opaque evaluate.

Lemma loaded_word {F}(s:state 64 F)e p w v:eval s e=Some(ValWord p) ->memory s p=panSem.Word w ->
eval s(panLang.Load One e)=Some v ->v=ValWord w.
Proof.
intros A M L;cbn[eval]in L;rewrite A in L;cbn[ValWord mem_load mem_load_f is_wf_shape]in L.
destruct(classical_dec _)in L;[rewrite M in L;injection L as <-;reflexivity|discriminate L].
Qed.

Theorem YeCk {F} (s t:state 64 F)tab nodes ord index leaf w ret:
Ya s(strlit "t")tab ->Ya s(strlit "ordinal")index ->
Yaj s tab 40 nodes ->Yaj s tab 48 ord ->
memory s(Ye8 ord index)=Word leaf ->
memory s(YbJ nodes leaf(n2w 8))=Word w ->
evaluate(Ybgj,s)=(Some(panSem.Return ret),t) ->
exists key,ret=panSem.RStruct[ValWord(n2w 1);key;ValWord w].
Proof.
intros T I[ND NC]O Cell Val Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(vl & u & L & E & ->).
change(eval s(panLang.Load One Ycp4)=Some vl)in L.
pose proof(YeCd _ _ _ _ _ T I O Cell vl L)as ->.
destruct(returned_decl _ _ _ _ _ _ _ E)as(vs & u2 & S & E2 & ->).
destruct(returned_decl _ _ _ _ _ _ _ E2)as(vk & u3 & K & E3 & ->).
destruct(returned_decl _ _ _ _ _ _ _ E3)as(v & u4 & V & R & ->).
set(a:=set_var(strlit "keyp")vk(set_var(strlit "stride")vs(set_var(strlit "leaf")(ValWord leaf)s)))in *.
assert(Ta:Ya a(strlit "t")tab)by(do 3(apply Yav;[discriminate|]);exact T).
assert(La:Ya a(strlit "leaf")leaf)by(do 2(apply Yav;[discriminate|]);apply YaS).
assert(A:eval a(Op Add[YeB 40;Panop Mul[Var Local(strlit "leaf");Const(n2w 32)];Const(n2w 8)])
=Some(ValWord(YbJ nodes leaf(n2w 8)))).
{ cbn[eval extra.OPT_MMAP];rewrite(Ydn a tab 40 nodes Ta ND NC),La.
change(Some(ValWord(nodes+((leaf*n2w 32)+(n2w 8+n2w 0)))%w)=Some(ValWord(YbJ nodes leaf(n2w 8)))).
rewrite(proj1 WORD_ADD_0);reflexivity. }
change(eval a(panLang.Load One(Op Add[YeB 40;Panop Mul[Var Local(strlit "leaf");Const(n2w 32)];Const(n2w 8)]))=Some v)in V.
pose proof(loaded_word a _ _ w v A Val V)as ->.
rewrite evaluate_eqn in R;cbn[evaluate_body eval extra.OPT_MMAP set_var set_locals locals]in R.
rewrite !FLOOKUP_UPDATE in R;cbn in R;destruct(_<=?_)in R;[injection R as <- _|discriminate R].
eexists;reflexivity.
Qed.

 



Lemma Ycp6 {F}(s t:state 64 F)tab P:
memaddrs t=memaddrs s ->(forall a,memory t a=memory s a) ->Y72 s tab P ->Y72 t tab P.
Proof.
intros D Mem(count & order & nodes & (CD & CC) & (OD & OC) & (ND & NC) & Each).
exists count,order,nodes;unfold Yaj,Yj in *;rewrite D,!Mem.
split;[exact(conj CD CC)|split;[exact(conj OD OC)|split;[exact(conj ND NC)|]]].
intros j L;destruct(Each j L)as(i & v & A & B & Pv);exists i,v;rewrite !Mem;exact(conj A(conj B Pv)).
Qed.
End Qay3.

Module Qbdl.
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
Import QY.

Import Qbs Qh3 QaY.
Import Qnd Qaq QbT Qs5.
Import QtH.
Import QXM QXj QaYz Qls Qi5 Qgt Qjd Qak Qdu.
Import QWV.
Import QaZ1 QoG Qbm QzJ QJl QaT Qah Qba Qc8 QaBk Qbx Qa4 Qar Qbb QaO QaZ QJ.
Import QtA Qd0 Qea QaI Qazi QmG Qgn QaX.
Open Scope N_scope.
Import Qay3 QbhO QDf Qax QapD.
Import Qei Qwe Qs5 QbH.
Local Opaque Yi guestAst.

 
Definition YdZY(p:prog 64):=match p with
|DecCall k _ f(Var Local o::_)_=>bool_decide(k=strlit "s")&&bool_decide(f=strlit "htab_item")&&bool_decide(o=strlit "outer")
|_=>false end.
Example storage_local_checks:
forallb(YaE YdZY Ybhi)(functions guestAst)=true /\
local_path_check(strlit "outer")Ybhi storage_loop=true /\local_path_check(strlit "bouter")Ybhi storage_loop=true /\
YdZY storage_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example storage_body_iteration:storage_body=YX2.
Proof. reflexivity. Qed.

Definition Yct6:exp 64:=match Yv7 with Dec _ _ e _=>e|_=>panLang.Const(n2w 0)end.
Definition Ybog:exp 64:=match YbdA Yv7 with Dec _ _ e _=>e|_=>panLang.Const(n2w 0)end.
Definition YhUJ:exp 64:=match YbdA(YbdA Yv7)with Dec _ _ e _=>e|_=>panLang.Const(n2w 0)end.
Definition Yi8t:exp 64:=match YbdA(YbdA(YbdA Yv7))with Dec _ _ e _=>e|_=>panLang.Const(n2w 0)end.
Example storage_declarations:
Yv7=Dec(strlit "outer")One Yct6(Dec(strlit "bouter")One Ybog
(Dec(strlit "cap")One YhUJ(Dec(strlit "i")One Yi8t storage_seq))) /\
Yct6=panLang.Load One(Op asm.Add[Var Global(strlit "ts");panLang.Const(n2w 32)]) /\
Ybog=panLang.Load One(Op asm.Add[Var Global(strlit "bs");panLang.Const(n2w 32)]).
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma Yblm {F}(s4 s:state 64 F)k:
code s4=Yi ->reached storage_loop s4 storage_body s ->k=strlit "outer" \/k=strlit "bouter" ->
FLOOKUP(locals s)k=FLOOKUP(locals s4)k.
Proof.
intros C R K;destruct storage_local_checks as(Closed & Lo & Lb & Mark).
destruct K as[-> | ->].
- exact(YaAe YdZY Ybhi _ storage_loop s4 Closed C Lo storage_body s R Mark).
- exact(YaAe YdZY Ybhi _ storage_loop s4 Closed C Lb storage_body s R Mark).
Qed.

 
Theorem Yfa3 {F}(root:prog 64)(start y z:state 64 F)(P:panSem.v 64->panSem.v 64->state 64 F->Prop)ret:
code start=Yi ->reached root start Yv7 y ->
(forall o b,eval y Yct6=Some o ->eval y Ybog=Some b ->P o b(Yl y) /\
forall s t r,reached root start storage_body s ->FLOOKUP(locals s)(strlit "outer")=Some o ->
FLOOKUP(locals s)(strlit "bouter")=Some b ->evaluate(storage_body,s)=(r,t) ->YWf r ->
P o b(Yl s) ->P o b(Yl t)) ->
evaluate(Yv7,y)=(Some(panSem.Return ret),z) ->exists o b,P o b(Yl z).
Proof.
intros C R Obl Run.
destruct storage_shapes as(_ & Sq & Sl & Se).
destruct storage_declarations as(S1 & _ & _).
rewrite S1 in R,Run.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ R Run)as(v1 & l1 & O1 & _ & R1 & E1 & ->).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ R1 E1)as(v2 & l2 & O2 & _ & R2 & E2 & ->).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ R2 E2)as(v3 & l3 & _ & _ & R3 & E3 & ->).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ R3 E3)as(v4 & l4 & _ & _ & R4 & E4 & ->).
assert(Ob:eval y Ybog=Some v2)by(rewrite <-O2;reflexivity).
destruct(Obl v1 v2 O1 Ob)as(Py & Body).
set(s4:=set_var(strlit "i")v4(set_var(strlit "cap")v3(set_var(strlit "bouter")v2(set_var(strlit "outer")v1 y))))in *.
assert(C4:code s4=Yi)by exact(YN _ _ C _ _ R4).
assert(Lo:FLOOKUP(locals s4)(strlit "outer")=Some v1)
by(cbn[s4 set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Lb:FLOOKUP(locals s4)(strlit "bouter")=Some v2)
by(cbn[s4 set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
rewrite Sq in R4,E4.
assert(RL:reached root start storage_loop s4)by(eapply reached_child;[exact R4|apply seq_left_run]).
assert(Inner:YEH storage_loop s4(P v1 v2)storage_body).
{ intros s t r Rs E N Ps.
apply(Body s t r(Yn _ _ _ _ _ _ RL Rs));[| |exact E|exact N|exact Ps].
- rewrite(Yblm s4 s _ C4 Rs(or_introl eq_refl));exact Lo.
- rewrite(Yblm s4 s _ C4 Rs(or_intror eq_refl));exact Lb. }
pose proof(YaII storage_loop s4(P v1 v2)storage_guard storage_body Inner)as LoopFrame;rewrite <-Sl in LoopFrame.
exists v1,v2.
rewrite evaluate_eqn in E4;cbn[evaluate_body]in E4;rewrite fix_clock_evaluate in E4.
destruct(evaluate(storage_loop,s4))as[[out|]u]eqn:Loop.
- injection E4 as -> <-.
change(P v1 v2(Yl u));exact(LoopFrame _ _ _(reached_root _ _)Loop Logic.I Py).
- pose proof(LoopFrame _ _ _(reached_root _ _)Loop Logic.I Py)as Pu.
rewrite Se in E4;rewrite evaluate_eqn in E4;cbn[evaluate_body eval]in E4;injection E4 as _ <-.
exact Pu.
Qed.

Lemma YbQL {F}(s:state 64 F)g base w:
FLOOKUP(globals s)g=Some(ValWord base) ->
eval s(panLang.Load One(Op asm.Add[Var Global g;panLang.Const(n2w 32)]))=Some(ValWord w) ->Yj s base 32=panSem.Word w.
Proof.
intros G Read;apply(Ym5 s(Op asm.Add[Var Global g;panLang.Const(n2w 32)])(base+n2w 32)%w w);[|exact Read].
cbn[eval extra.OPT_MMAP];rewrite G;change(Some(ValWord(base+(n2w 32+n2w 0))%w)=Some(ValWord(base+n2w 32)%w));
rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.

 
End Qbdl.

Module Qa4b.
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
Import QY.

Import Qbs Qh3 QaY.
Import Qnd Qaq QbT Qs5.
Import QtH.
Import QXM QXj QaYz Qls Qi5 Qgt Qjd Qak Qdu.
Import QWV.
Import QaZ1 QoG Qbm QzJ QJl QaT Qah Qba Qc8 QaBk Qbx Qa4 Qar Qbb QaO QaZ QJ.
Import QtA Qd0 Qea QaI Qazi QmG Qgn QaX.
Open Scope N_scope.
Import Qay3 Qbdl QapD Qapc Qei Qfo QJ Qcv Qac Qs5 Qazi.
Local Opaque Yi guestAst evaluate.

Example item_read_only:Ylk no_reads(Yh guestFn_htab_item)=true.
Proof. vm_compute;reflexivity. Qed.

 
Lemma item_result {F}(s t:state 64 F)tab index P ret:
Ya s(strlit "t")tab ->Ya s(strlit "ordinal")index ->Y72 s tab P ->
evaluate(Yh guestFn_htab_item,s)=(Some(panSem.Return ret),t) ->
ret=empty_item \/exists key w,ret=panSem.RStruct[ValWord(n2w 1);key;ValWord w] /\P w.
Proof.
intros T I(count & order & nodes & C & O & N & Each)Run.
destruct(Ybgk s t tab index count _ T I C Run)as[Empty|(Lt & Tail)];[left;exact Empty|right].
destruct(Each index Lt)as(leaf & w & Cell & Val & Pw).
destruct(YeCk s t tab nodes order index leaf w _ T I N O Cell Val Tail)as(k & ->).
exists k,w;split;[reflexivity|exact Pw].
Qed.

 



Lemma Yfdz {F}(u z:state 64 F)r:
evaluate(YaPr,u)=(r,z) ->YWf r ->
Yl z=Yl u \/
exists w r1 z1,eval u YaW9=Some(ValWord w) /\w<>n2w 0 /\
evaluate(YKE,u)=(r1,z1) /\YWf r1 /\Yl z=Yl z1.
Proof.
intros E N;unfold YaPr in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(If YaW9 YKE Skip,u))as[r0 m]eqn:B.
rewrite evaluate_eqn in B;cbn[evaluate_body]in B.
destruct(eval u YaW9)as[[[w]| | ]|]eqn:G;
try solve[injection B as <- <-;injection E as <- <-;exact(False_ind _ N)].
destruct(negb _)eqn:Z.
- apply Bool.negb_true_iff in Z;assert(Nz:w<>n2w 0)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
right;exists w.
destruct r0 as[r0|].
+ injection E as E1 E2;subst r z;exists(Some r0),m;split;[reflexivity|split;[exact Nz|split;[exact B|split;[exact N|reflexivity]]]].
+ exists None,m;split;[reflexivity|split;[exact Nz|split;[exact B|split;[exact Logic.I|]]]].
rewrite evaluate_eqn in E;cbn[evaluate_body eval extra.OPT_MMAP]in E.
destruct(FLOOKUP(locals m)(strlit "i"))as[[[iw]| | ]|];cbn in E;try solve[injection E as <- <-;exact(False_ind _ N)].
destruct(is_valid_value _ _ _ _);injection E as <- <-;[reflexivity|exact(False_ind _ N)].
- left;rewrite evaluate_eqn in B;cbn[evaluate_body]in B;injection B as <- <-.
rewrite evaluate_eqn in E;cbn[evaluate_body eval extra.OPT_MMAP]in E.
destruct(FLOOKUP(locals u)(strlit "i"))as[[[iw]| | ]|];cbn in E;try solve[injection E as <- <-;exact(False_ind _ N)].
destruct(is_valid_value _ _ _ _);injection E as <- <-;[reflexivity|exact(False_ind _ N)].
Qed.




Lemma one_nonzero:@n2w 64(1)<>n2w 0.
Proof. intro X;pose proof(f_equal w2n X)as Y;vm_compute in Y;discriminate Y. Qed.

 
End Qa4b.

Module QajG.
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

 
Lemma Yb1P {F}(s t:state 64 F)hp r P:
Y72 s(Yv r)P ->Ybb t hp r ->memaddrs t=memaddrs s ->
(forall b n a,YV r b n ->YA b n a ->memory t a=memory s a) ->
Y72 t(Yv r)P.
Proof.
intros(count & order & nodes & C & O & N & Each)(Base & W & Wide & Rep)Dom Keep.
set(a:=table_arrays_at r)in *;set(cap:=YcT a)in *.
pose proof(Ycu t hp _ _ _ _ Rep Base Wide)as Bounds.
destruct Rep as(Min & _ & _ & _ & End & pos & next & live & slots & Lay & _ & _ & _ & Next & Live & Shape).
destruct Lay as((Head & NodeEnd & OrderEnd) & _ & _ & Pc & _ & _ & _ & _ & Nd & Count & Ord).
assert(Slot:forall off v,off<=48 ->Yaj s(Yv r)off v ->Yaj t(Yv r)off v).
{ intros off v Off[D V];split;[rewrite Dom;exact D|unfold Yj in *;rewrite <-V;apply(Keep(Yv r)88);[left;auto|]].
unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
pose proof(Slot 24 _ ltac:(lia)C)as Ct;pose proof(Slot 48 _ ltac:(lia)O)as Ot;pose proof(Slot 40 _ ltac:(lia)N)as Nt.
pose proof(proj2 Count)as Eq;rewrite(proj2 Ct)in Eq;injection Eq as ->.
pose proof(proj2 Ord)as Eq;rewrite(proj2 Ot)in Eq;injection Eq as ->.
pose proof(proj2 Nd)as Eq;rewrite(proj2 Nt)in Eq;injection Eq as ->.
exists pos,(array_order a),(array_nodes a);split;[exact Ct|split;[exact Ot|split;[exact Nt|]]].
intros j I.
destruct Shape as[(Empty & _)|(_ & root & tag & Index & _)];[rewrite Empty in I;change(w2n j<0)in I;lia|].
destruct Index as(_ & _ & _ & _ & _ & _ & _ & _ & Rows);destruct(Rows j I)as(i & Select & L).
specialize(Live i L);fold a cap in End,NodeEnd,OrderEnd,Pc,Next.
destruct(Each j I)as(i0 & v & Get & Val & Pv).
assert(OrdKeep:memory t(Ye8(array_order a)j)=memory s(Ye8(array_order a)j)).
{ apply(Keep(array_order a)((cap+1)*8));[right;right;right;auto|].
unfold YA,Ye8;fold a;rewrite <-(n2w_w2n j)at 1 2;rewrite !word_mul_n2w,!Yq by(pose proof(w2n_lt hp);lia);lia. }
rewrite OrdKeep,Get in Select;injection Select as <-.
exists i0,v;split;[rewrite OrdKeep;exact Get|split;[|exact Pv]].
rewrite <-Val;apply(Keep(array_nodes a)((cap+1)*32));[right;right;left;auto|].
unfold YA;fold a;rewrite(YqO _ _ _ cap)by(change(w2n(n2w 8:word 64))with 8 || idtac;pose proof(w2n_lt hp);lia).
change(w2n(n2w 8:word 64))with 8;lia.
Qed.

Import QlE Qmx QfJ QBA Qds.
Import QnD QaBw QcD.
Import Qazi QAH QapD Qapc Qfo Qei Qcv Qac Qs5 QtA.

 
Lemma YcUU {F}(s t:state 64 F)tab index keys stride P ret:
Ya s(strlit "t")tab ->Ya s(strlit "ordinal")index ->
Yaj s tab 32 keys ->Yaj s tab 8 stride ->Y72 s tab P ->
evaluate(Yh guestFn_htab_item,s)=(Some(panSem.Return ret),t) ->
ret=empty_item \/exists key w,ret=panSem.RStruct[ValWord(n2w 1);ValWord key;ValWord w] /\P w /\YhJ s tab key.
Proof.
intros T I K S(count & order & nodes & C & O & N & Each)Run.
destruct(Ybgk s t tab index count _ T I C Run)as[Empty|(Lt & Tail)];[left;exact Empty|right].
destruct(Each index Lt)as(leaf & w & Cell & Val & Pw).
destruct(YeCk s t tab nodes order index leaf w ret T I N O Cell Val Tail)as(k & ->).
destruct(Ycp5 s t tab keys stride order index leaf _ T I K S O Cell Tail)as(v & Ev).
injection Ev as -> _.
exists(keys+leaf*stride)%w,w;split;[reflexivity|split;[exact Pw|]].
exists index,count,keys,stride,order,leaf;auto 8.
Qed.

 
Lemma YbLw {F}(s:state 64 F)hp r P:
Yay s hp r ->YgQ s(Yv r)(n2w(Yas r)*n2w 8)%w P ->
Ywi s(Yv r)P.
Proof.
intros(_ & _ & _ & Cont)(nodes & next' & N40 & N64 & Alloc).
destruct Cont as(_ & _ & _ & _ & _ & [(_ & _ & Empty)|(pos & next & RR & _)]);[left;exact Empty|right].
pose proof RR as((Lay & Head) & _).
destruct Lay as(_ & _ & _ & _ & _ & _ & _ & _ & Ns & _ & _).
destruct(Head 64 next(or_intror(or_introl eq_refl)))as(_ & Nx).
pose proof(proj2 N40)as E;rewrite(proj2 Ns)in E;injection E as <-.
pose proof(proj2 N64)as E;rewrite Nx in E;injection E as <-.
apply(Ye3h _ _ _ _ _ _ _ _ _ _ P RR).
rewrite <-word_mul_n2w;exact Alloc.
Qed.

 
Definition YZy(others:list table_instance)(v:word 64):=
exists q,List.In q others /\Qar.Yv q=v /\Yas q=32.
Definition YJw {F}(s:state 64 F)hp(others:list table_instance)(v:word 64):=
exists q,List.In q others /\Qar.Yv q=v /\Yas q=32 /\Yay s hp q.
Definition YlED {F} owns bs ts arr(o b:panSem.v 64)(s:state 64 F):=
exists h old others(Src:word 64->Prop)bw ow,Yhn s h owns bs ts arr old others /\
b=ValWord bw /\Yj s bs 32=panSem.Word bw /\o=ValWord ow /\Yj s ts 32=panSem.Word ow /\
(forall v,Src v ->YZy others v /\v<>ow) /\
YgQ s bw(n2w 20*n2w 8)%w(fun v=>YJw s h others v /\~Src v /\v<>ow) /\
Y72 s ow Src /\(forall r,List.In r old ->Yv r=bw ->YCd s r).
Definition YRl {F} owns bs ts arr o b(s:state 64 F):=exists x,Yl x=Yl s /\YlED owns bs ts arr o b x.

Lemma Yfgk {F} owns bs ts arr o b(s t:state 64 F):
Yl t=Yl s ->YRl owns bs ts arr o b(Yl s) ->YRl owns bs ts arr o b(Yl t).
Proof. intros E(x & Fx & I);exists x;split;[rewrite E;exact Fx|exact I]. Qed.

 
Definition YaEP {F} owns bs ts arr(o b:panSem.v 64)(key src:word 64)(s:state 64 F):=
exists x h old others(Src:word 64->Prop)bw ow,Yl x=Yl s /\Yhn x h owns bs ts arr old others /\
b=ValWord bw /\Yj x bs 32=panSem.Word bw /\o=ValWord ow /\Yj x ts 32=panSem.Word ow /\
(forall v,Src v ->YZy others v /\v<>ow) /\
YgQ x bw(n2w 20*n2w 8)%w(fun v=>YJw x h others v /\~Src v /\v<>ow) /\
Y72 x ow Src /\(forall r,List.In r old ->Yv r=bw ->YCd x r) /\
Src src /\YhJ x ow key.

Lemma Yb73 {F}(s:state 64 F)hp r:
Ybb s hp r ->
exists keys stride,Yaj s(Yv r)32 keys /\Yaj s(Yv r)8 stride.
Proof.
intros(_ & _ & _ & Rep);destruct Rep as(_ & _ & _ & _ & _ & pos & next & live & slots & Lay & _).
destruct Lay as(_ & _ & _ & _ & _ & _ & S8 & S32 & _ & _ & _);do 2 eexists;exact(conj S32 S8).
Qed.

 
Lemma YbAv {F}(s:state 64 F)h owns bs ts arr old others ow:
Yhn s h owns bs ts arr old others ->Yj s ts 32=panSem.Word ow ->
exists q,List.In q others /\Yv q=ow /\Ybb s h q.
Proof.
intros T Cell;destruct T as(_ & _ & _ & _ & _ & _ & Tx & _ & (Items & _) & _).
destruct(Tx(Build_record_table 32 20 24 8)ltac:(cbn;tauto))as(q & In & ((_ & Slot) & _)).
exists q;split;[exact In|split].
- cbn[record_offset]in Slot;rewrite Cell in Slot;injection Slot as ->;reflexivity.
- exact(proj1(Items q(List.in_or_app _ _ _(or_intror In)))).
Qed.

Lemma YamY {F}(x y:state 64 F):Yl x=Yl y ->memaddrs y=memaddrs x /\forall a,memory y a=memory x a.
Proof. intros E;split;[exact(eq_sym(f_equal(@memaddrs 64 F)E))|intros a;exact(eq_sym(f_equal(fun st=>memory st a)E))]. Qed.

Lemma slot_same {F}(x y:state 64 F)tab off v:
memaddrs y=memaddrs x ->(forall a,memory y a=memory x a) ->Yaj x tab off v ->Yaj y tab off v.
Proof. intros D M[A C];split;[rewrite D;exact A|unfold Yj in *;rewrite M;exact C]. Qed.

Lemma Yc7i {F}(x y:state 64 F)tab key:
memaddrs y=memaddrs x ->(forall a,memory y a=memory x a) ->YhJ x tab key ->YhJ y tab key.
Proof.
intros D M(i & count & keys & stride & ord & leaf & C & L & K & S & O & Cell & E).
exists i,count,keys,stride,ord,leaf;split;[exact(slot_same x y _ _ _ D M C)|split;[exact L|split;[exact(slot_same x y _ _ _ D M K)|
split;[exact(slot_same x y _ _ _ D M S)|split;[exact(slot_same x y _ _ _ D M O)|split;[rewrite M;exact Cell|exact E]]]]]].
Qed.

 
Theorem YlEF {F}(root:prog 64)(start:state 64 F)owns bs ts arr o b:
code start=Yi ->
(forall u v r flag key src,reached root start YKE u ->
FLOOKUP(locals u)(strlit "outer")=Some o ->FLOOKUP(locals u)(strlit "bouter")=Some b ->
FLOOKUP(locals u)(strlit "s")=Some(panSem.RStruct[ValWord flag;ValWord key;ValWord src]) ->flag<>n2w 0 ->
evaluate(YKE,u)=(r,v) ->YWf r ->
YaEP owns bs ts arr o b key src(Yl u) ->YRl owns bs ts arr o b(Yl v)) ->
forall s t r,reached root start storage_body s ->
FLOOKUP(locals s)(strlit "outer")=Some o ->FLOOKUP(locals s)(strlit "bouter")=Some b ->
evaluate(storage_body,s)=(r,t) ->YWf r ->
YRl owns bs ts arr o b(Yl s) ->YRl owns bs ts arr o b(Yl t).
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
[change(YRl owns bs ts arr o b(Yl z));exact(Back z Fz)|].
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
change(YRl owns bs ts arr o b(Yl z));rewrite Fz.
apply(Arm u z1 r1(n2w 1)key src Rg);[rewrite Lu;[exact Lo|discriminate]|rewrite Lu;[exact Lb|discriminate]| |
exact Qa4b.one_nonzero|exact Arm1|exact N1|].
+ cbn[u set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+ destruct(YamY en x0(eq_sym(eq_trans Fx eq_refl)))as(Dx & Mx).
exists x0,h,old,others,Src,bw,ow;split;[rewrite Fu;exact Fx|].
do 9(split;[assumption|]);split;[exact Psrc|exact(Yc7i en x0 _ _ Dx Mx Krow)].
Qed.

 
Lemma YXY {F}(s t:state 64 F)hp r:
Yay s hp r ->YCd s r ->memaddrs t=memaddrs s ->be t=be s ->
(forall b n a,YV r b n ->YA b n a ->memory t a=memory s a) ->YCd t r.
Proof.
intros(Base & W & Wide & Cont)L Dom Byte Keep.
destruct Cont as(Min & Ak & An & Ao & End & Shape).
assert(Head:w2n(Yv r)+88<=w2n(array_nodes(table_arrays_at r))).
{ destruct Shape as[(Lay & _ & _)|(pos' & next' & ((Lay & _) & _) & _)];exact(proj1(proj1 Lay)). }
destruct L as[Empty|(pos & next & live & tag & slots & root & P & Lr)].
- left;unfold Yd5,Yj in *;rewrite <-Empty;apply(Keep(Yv r)88);[left;auto|].
unfold YA;rewrite Yq by(pose proof(w2n_lt(array_nodes(table_arrays_at r)));lia);lia.
- right;exists pos,next,live,tag,slots,root;split;[exact P|].
exact(YeFK s t r pos next live tag slots root Ak W Dom Byte Keep Lr).
Qed.
End QajG.

Module Qac4.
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




Lemma Ycn0 {F}(x:state 64 F)body ls rt:
code x=Yi ->QJ.entry_call x(strlit "htab_get")[Var Local(strlit "bouter");RField 1(Var Local(strlit "s"))]body ls rt ->
body=get_body /\exists bw key,FLOOKUP(locals x)(strlit "bouter")=Some(ValWord bw) /\eval x(RField 1(Var Local(strlit "s")))=Some(ValWord key) /\
FLOOKUP ls(strlit "t")=Some(ValWord bw) /\FLOOKUP ls(strlit "key")=Some(ValWord key).
Proof.
intros C(vs & Args & Look & Tick);cbn[extra.OPT_MMAP]in Args.
destruct(eval x(Var Local(strlit "bouter")))as[a|]eqn:A in Args;[|discriminate Args].
destruct(eval x(RField 1(Var Local(strlit "s"))))as[k|]eqn:K in Args;[injection Args as <-|discriminate Args].
unfold lookup_code in Look;rewrite C,get_decl in Look;destruct(_ && _)%bool eqn:Shape in Look;[injection Look as <- <- <-|discriminate Look].
apply andb_true_iff in Shape as(_ & R);apply bool_decide_spec in R;inversion R;subst;
match goal with H:list.LIST_REL _[_;_] [_;_] |- _=>inversion H;subst end;
match goal with H:list.LIST_REL _[_] [_] |- _=>inversion H;subst end.
match goal with H:snd(_,One)=shape_of a |- _=>destruct(Ye4 a(eq_sym H))as[bw ->]end.
match goal with H:snd(_,One)=shape_of k |- _=>destruct(Ye4 k(eq_sym H))as[key ->]end.
split;[reflexivity|exists bw,key;split;[exact A|split;[exact K|split;reflexivity]]].
Qed.

Import QlE Qmx QfJ QBA Qds Qbd Qea Qad Qc9.

 
Lemma Y59 {F}(s t:state 64 F)hp r bits P:
Yay s hp r ->YgQ s(Yv r)bits P ->memaddrs t=memaddrs s ->
(forall b n a,YV r b n ->YA b n a ->memory t a=memory s a) ->
YgQ t(Yv r)bits P.
Proof.
intros(Base & W & Wide & Cont)(nodes & nx & N40 & N64 & Alloc)Dom Keep.
set(a:=table_arrays_at r)in *;set(cap:=YcT a)in *.
destruct Cont as(Min & Ak & An & Ao & End & Shape).
assert(Ranges:YlR(Yv r)(array_nodes a)(array_order a)cap /\
exists next,Ydj s(Yv r)(n2w 0)next cap(table_stride r) /\w2n next<=cap+1 /\
Yaj s(Yv r)40(array_nodes a)).
{ destruct Shape as[(Lay & Hd & _)|(pos & next & ((Lay & Hd) & _) & Nx & _)].
- split;[exact(proj1 Lay)|exists(n2w 1);split;[exact Hd|split;[change(w2n(n2w 1:word 64))with 1;lia|]]].
destruct Lay as(_ & _ & _ & _ & _ & _ & _ & _ & Ns & _ & _);exact Ns.
- split;[exact(proj1 Lay)|exists next;split;[exact Hd|split;[lia|]]].
destruct Lay as(_ & _ & _ & _ & _ & _ & _ & _ & Ns & _ & _);exact Ns. }
destruct Ranges as((Head & NodeEnd & OrderEnd) & next & Hd & Nx & Ns).
pose proof(proj2 N40)as E;rewrite(proj2 Ns)in E;injection E as <-.
destruct(Hd 64 next(or_intror(or_introl eq_refl)))as(_ & Next).
pose proof(proj2 N64)as E;rewrite Next in E;injection E as <-.
assert(Slot:forall off v,off+8<=88 ->Yaj s(Yv r)off v ->Yaj t(Yv r)off v).
{ intros off v Off[D V];split;[rewrite Dom;exact D|unfold Yj in *;rewrite <-V;apply(Keep(Yv r)88);[left;auto|]].
unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(NodeKeep:forall i off,w2n i<=cap ->off<=24 ->
memory t(YbJ(array_nodes a)i(n2w off))=memory s(YbJ(array_nodes a)i(n2w off))).
{ intros i off Li Lo.
assert(Off:w2n(n2w off:word 64)=off)by(rewrite w2n_n2w;apply N.mod_small;change(dimword 64)with 18446744073709551616;lia).
apply(Keep(array_nodes a)((cap+1)*32));[right;right;left;auto|].
unfold YA;rewrite(YqO _ _ _ cap);[|pose proof(w2n_lt hp);lia|exact Li|rewrite Off;lia].
rewrite Off;lia. }
exists(array_nodes a),next;split;[exact(Slot 40 _ ltac:(lia)N40)|split;[exact(Slot 64 _ ltac:(lia)N64)|]].
intros i v Li L24 L8;apply(Alloc i v Li);unfold Yfa in *;
[rewrite <-NodeKeep by lia;exact L24|rewrite <-NodeKeep by lia;exact L8].
Qed.

Lemma Ysd {F}(s t:state 64 F)hp h q:
Yay s hp q ->w2n hp<=w2n h ->memaddrs t=memaddrs s ->be t=be s ->
(forall b n a,YV q b n ->YA b n a ->memory t a=memory s a) ->Yay t h q.
Proof.
intros(Base & W & Wide & Cont)Grow Dom Byte Keep;split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(Yfr s t hp h _ _ _(table_lanes q)_ Cont Grow W eq_refl Dom Byte Keep).
Qed.

 
Lemma Y2O {F}(s:state 64 F)h owns bs ts arr old others bw:
Yhn s h owns bs ts arr old others ->Yj s bs 32=panSem.Word bw ->
exists rb,List.In rb old /\Yv rb=bw /\Yas rb=20 /\Yay s h rb.
Proof.
intros T Cell;destruct T as(_ & _ & _ & _ & _ & Bind & _ & ReadyOld & _).
destruct(Ybg s bs _ old(Build_record_table 32 20 24 32)Bind ltac:(cbn;tauto))as(pre & rb & post & -> & ((_ & Slot) & Bytes & _)).
assert(In:List.In rb(pre++rb::post))by(apply List.in_or_app;right;left;reflexivity).
exists rb;split;[exact In|split;[|split;[exact Bytes|exact(ReadyOld rb In)]]].
cbn[record_offset]in Slot;rewrite Cell in Slot;injection Slot as ->;reflexivity.
Qed.

Lemma YbAA {F}(x:state 64 F)body ls rt:
code x=Yi ->QJ.entry_call x(strlit "htab_union_into")[Var Local(strlit "binner");RField 2(Var Local(strlit "s"))]body ls rt ->
body=union_body /\exists dw sw,FLOOKUP(locals x)(strlit "binner")=Some(ValWord dw) /\eval x(RField 2(Var Local(strlit "s")))=Some(ValWord sw) /\
FLOOKUP ls(strlit "dst")=Some(ValWord dw) /\FLOOKUP ls(strlit "src")=Some(ValWord sw).
Proof.
intros C(vs & Args & Look & Tick);cbn[extra.OPT_MMAP]in Args.
destruct(eval x(Var Local(strlit "binner")))as[a|]eqn:A in Args;[|discriminate Args].
destruct(eval x(RField 2(Var Local(strlit "s"))))as[k|]eqn:K in Args;[injection Args as <-|discriminate Args].
unfold lookup_code in Look;rewrite C,union_decl in Look;destruct(_ && _)%bool eqn:Shape in Look;[injection Look as <- <- <-|discriminate Look].
apply andb_true_iff in Shape as(_ & R);apply bool_decide_spec in R;inversion R;subst;
match goal with H:list.LIST_REL _[_;_] [_;_] |- _=>inversion H;subst end;
match goal with H:list.LIST_REL _[_] [_] |- _=>inversion H;subst end.
match goal with H:snd(_,One)=shape_of a |- _=>destruct(Ye4 a(eq_sym H))as[dw ->]end.
match goal with H:snd(_,One)=shape_of k |- _=>destruct(Ye4 k(eq_sym H))as[sw ->]end.
split;[reflexivity|exists dw,sw;split;[exact A|split;[exact K|split;reflexivity]]].
Qed.

Lemma YbLi {F}(x y:state 64 F)tab P:
Yl x=Yl y ->Ywi x tab P ->Ywi y tab P.
Proof. intros E O;change(Ywi(Yl y)tab P);rewrite <-E;exact O. Qed.

Lemma YUR {F}(s:state 64 F)tab bits(P Q:word 64->Prop):
(forall v,P v ->Q v) ->YgQ s tab bits P ->YgQ s tab bits Q.
Proof. intros PQ(nodes & next & N & X & A);exists nodes,next;split;[exact N|split;[exact X|intros i v L a b;exact(PQ v(A i v L a b))]]. Qed.

Lemma Ygob(o1 o2:list table_instance)q a q':
List.In q'(o1++q::o2) ->
(q'=q /\List.In(Ydt q a)(o1++Ydt q a::o2)) \/(q'<>q /\List.In q'(o1++o2) /\List.In q'(o1++Ydt q a::o2)).
Proof.
intros I;destruct(classic(q'=q))as[->|Ne];[left;split;[reflexivity|apply List.in_or_app;right;left;reflexivity]|right].
apply List.in_app_or in I;destruct I as[I|[E|I]].
- split;[exact Ne|split;apply List.in_or_app;left;exact I].
- exfalso;exact(Ne(eq_sym E)).
- split;[exact Ne|split;apply List.in_or_app;right;[exact I|right;exact I]].
Qed.

Lemma YaA9 {F}(x:state 64 F)k v:FLOOKUP(locals(set_var k v x))k=Some v.
Proof. cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[reflexivity|congruence]. Qed.
Lemma Yaal {F}(x:state 64 F)k j v:k<>j ->FLOOKUP(locals(set_var k v x))j=FLOOKUP(locals x)j.
Proof. intros D;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|reflexivity]. Qed.

Lemma YagW {F}(s t:state 64 F)hp owns bs ts arr old others rows base len off:
Yhn s hp owns bs ts arr old others ->owns base len ->off+8<=len ->
(forall b n x,Ymx owns rows b n ->YA b n x ->memory t x=memory s x) ->
Yj t base off=Yj s base off.
Proof.
intros(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds & _)O Small Keep.
destruct(Bounds base len O)as(Lo & _ & Up).
unfold Yj;apply(Keep base len);[left;exact O|].
unfold YA;rewrite Yq by(pose proof(w2n_lt(n2w 0:word 64));pose proof(w2n_lt hp);lia);pose proof(w2n_lt hp);lia.
Qed.

 
Import Qi4.
Definition YeJW {F}(initial:state 64 F)owns bs ts arr o b:=
forall u2 v2 r2 flag key src,reached QG.entry_call initial YWQ u2 ->
FLOOKUP(locals u2)(strlit "bouter")=Some b ->
FLOOKUP(locals u2)(strlit "s")=Some(panSem.RStruct[ValWord flag;ValWord key;ValWord src]) ->
eval u2 YSy=Some(ValWord(n2w 1)) ->
evaluate(YWQ,u2)=(r2,v2) ->YWf r2 ->
YaEP owns bs ts arr o b key src(Yl u2) ->YRl owns bs ts arr o b(Yl v2) /\Yb0 owns(Yl u2)(Yl v2).

Theorem YcW1 {F}(initial:state 64 F)owns bs ts arr o b:
mapped initial ->YeJW initial owns bs ts arr o b ->
forall u v r flag key src,reached QG.entry_call initial YKE u ->
FLOOKUP(locals u)(strlit "outer")=Some o ->FLOOKUP(locals u)(strlit "bouter")=Some b ->
FLOOKUP(locals u)(strlit "s")=Some(panSem.RStruct[ValWord flag;ValWord key;ValWord src]) ->flag<>n2w 0 ->
evaluate(YKE,u)=(r,v) ->YWf r ->
YaEP owns bs ts arr o b key src(Yl u) ->YRl owns bs ts arr o b(Yl v) /\Yb0 owns(Yl u)(Yl v).
Proof.
intros M Miss u v r flag key src R Lo Lb Ls Nf E N Arm.
pose proof(YN _ _(proj1 M)_ _ R)as C.
pose proof R as R0;unfold YKE in R0,E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as <- <-;exact(False_ind _ N)].
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|injection E as <- <-;exact(False_ind _ N)].
destruct(clock u=?0)eqn:Cl;[injection E as <- <-;exact(False_ind _ N)|apply N.eqb_neq in Cl].
assert(Entry:QJ.entry_call u(strlit "htab_get")[Var Local(strlit "bouter");RField 1(Var Local(strlit "s"))]pc ls sh)by(exists vs;auto).
destruct(Ycn0 u pc ls sh C Entry)as(-> & bw' & key' & Lbw & Ek & Lt & Lk).
rewrite fix_clock_evaluate in E.
set(eg:=set_locals ls(dec_clock u))in *.
destruct(evaluate(get_body,eg))as[res g0]eqn:Run.
destruct res as[[| | | |m| |]|];try solve[injection E as <- <-;exact(False_ind _ N)].
destruct(_ && _)%bool eqn:Sh;[|injection E as <- <-;exact(False_ind _ N)].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1,S2.
pose proof(continuation_run(strlit "m")(Comb[One;One])_ _ Yaf2 u _ _ _ m g0 Entry Run S1 S2)as Step1.
destruct(YKh m S1)as(f & val & ->).
set(u1:=set_var(strlit "m")(panSem.RStruct[ValWord f;ValWord val])(set_locals(locals u)g0))in *.
destruct(evaluate(Yaf2,u1))as[r1 z]eqn:Cont;injection E as <- <-.
assert(Ru1:reached QG.entry_call initial Yaf2 u1)by exact(reached_child _ _ _ _ _ _ R0 Step1).
assert(Fg:Yl g0=Yl eg)by exact(YAJ eg g0 _ C Run).
set(u2:=set_var(strlit "binner")(ValWord(n2w 0))u1).
assert(Ru2:reached QG.entry_call initial YWQ u2)
by(eapply reached_child;[exact Ru1|exact(dec_run(strlit "binner")One(panLang.Const(n2w 0))YWQ u1(ValWord(n2w 0))eq_refl eq_refl)]).
unfold Yaf2 in Cont;rewrite evaluate_eqn in Cont;cbn[evaluate_body eval]in Cont.
rewrite(proj2(bool_decide_spec _)eq_refl)in Cont.
change(set_locals(locals u1|+(strlit "binner",ValWord(n2w 0)))u1)with u2 in Cont.
change(Seq(If(Cmp Equal(RField 0(Var Local(strlit "m")))(panLang.Const(n2w 0)))miss_arm
(Assign Local(strlit "binner")(RField 1(Var Local(strlit "m")))))
(Call(Some(None,None))(strlit "htab_union_into")[Var Local(strlit "binner");RField 2(Var Local(strlit "s"))]))with YWQ in Cont.
destruct(evaluate(YWQ,u2))as[r2 z2]eqn:Body;injection Cont as <- <-.
change(YRl owns bs ts arr o b(Yl z2) /\Yb0 owns(Yl u)(Yl z2)).
assert(Lu2:forall k,k<>strlit "binner" ->k<>strlit "m" ->FLOOKUP(locals u2)k=FLOOKUP(locals u)k).
{ intros k K1 K2;unfold u2,u1;rewrite Yaal by congruence;rewrite Yaal by congruence;reflexivity. }
assert(Mloc:FLOOKUP(locals u2)(strlit "m")=Some(panSem.RStruct[ValWord f;ValWord val])).
{ unfold u2;rewrite Yaal by discriminate;apply YaA9. }
assert(G:eval u2 YSy=Some(ValWord(if word_cmp Equal f(n2w 0)then n2w 1 else n2w 0))).
{ unfold YSy;cbn[eval];rewrite Mloc;reflexivity. }
destruct(word_cmp Equal f(n2w 0))eqn:Fz.
{  
assert(Back:Yl u=Yl u2)by(change(Yl u=Yl g0);rewrite Fg;reflexivity).
rewrite Back;apply(Miss u2 z2 r2 flag key src Ru2);[rewrite Lu2 by discriminate;exact Lb|rewrite Lu2 by discriminate;exact Ls|exact G|exact Body|exact N|].
destruct Arm as(x0 & h & old & others & Src & bw & ow & Fx & Rest);exists x0,h,old,others,Src,bw,ow;split;[|exact Rest].
rewrite Fx;change(Yl u=Yl g0);rewrite Fg;reflexivity. }
pose proof Body as Body0;unfold YWQ in Body.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate in Body.
destruct(evaluate(If YSy Yaao YacI,u2))as[ri zi]eqn:Br.
pose proof Br as Br0.
rewrite evaluate_eqn in Br;cbn[evaluate_body]in Br;rewrite G in Br.
cbn[ValWord]in Br;rewrite(proj2(bool_decide_spec(n2w 0=n2w 0))eq_refl)in Br;cbn[negb]in Br.
unfold YacI in Br;rewrite evaluate_eqn in Br;cbn[evaluate_body eval]in Br;rewrite Mloc in Br.
replace(if 1 <? list.LENGTH[ValWord f;ValWord val]then Some(list.EL 1[ValWord f;ValWord val])else None)with(Some(ValWord val))in Br by reflexivity.
assert(Valid:is_valid_value u2 Local(strlit "binner")(ValWord val)=true).
{ unfold is_valid_value;change(match FLOOKUP(locals u2)(strlit "binner")with Some w=>bool_decide(shape_of(ValWord val)=shape_of w)|None=>false end=true).
unfold u2;rewrite YaA9;apply(proj2(bool_decide_spec _));reflexivity. }
rewrite Valid in Br;injection Br as <- <-.
set(u3:=set_var(strlit "binner")(ValWord val)u2)in Body.
assert(Ru3:reached QG.entry_call initial YarC u3)
by(eapply reached_child;[exact Ru2|exact(seq_right_run _ _ u2 u3 Br0)]).
assert(C3:code u3=Yi)by exact(YN _ _(proj1 M)_ _ Ru3).
unfold YarC in Body;rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite ?fix_clock_evaluate in Body.
destruct(extra.OPT_MMAP(eval u3)[Var Local(strlit "binner");RField 2(Var Local(strlit "s"))])as[vs2|]eqn:A2;[|injection Body as <- <-;exact(False_ind _ N)].
destruct(lookup_code(code u3)(strlit "htab_union_into")vs2)as[[pc2[ls2 sh2]]|]eqn:L2;[|injection Body as <- <-;exact(False_ind _ N)].
destruct(clock u3=?0)eqn:Cl2;[injection Body as <- <-;exact(False_ind _ N)|apply N.eqb_neq in Cl2].
assert(Entry2:QJ.entry_call u3(strlit "htab_union_into")[Var Local(strlit "binner");RField 2(Var Local(strlit "s"))]pc2 ls2 sh2)
by(exists vs2;auto).
destruct(YbAA u3 pc2 ls2 sh2 C3 Entry2)as(-> & dw & sw & Ldw & Esw & Ld & Lsr).
rewrite ?fix_clock_evaluate in Body.
set(en2:=set_locals ls2(dec_clock u3))in *.
destruct(evaluate(union_body,en2))as[res2 fin]eqn:Run2.
destruct res2 as[[| | | |rv| |]|];try solve[injection Body as <- <-;exact(False_ind _ N)].
destruct(negb _);[injection Body as <- <-;exact(False_ind _ N)|injection Body as <- <-].
change(YRl owns bs ts arr o b(Yl fin) /\Yb0 owns(Yl u)(Yl fin)).
assert(Ren:reached QG.entry_call initial union_body en2)
by(eapply reached_child;[exact Ru3|exact(called_run _ _ _ u3 _ _ _ Entry2)]).
assert(Fu3:Yl u3=Yl u)by(change(Yl g0=Yl u);rewrite Fg;reflexivity).
destruct Arm as(x0 & h & old & others & Src & bw & ow & Fx & T & Eb & Cb & Eo & Co & SrcP & Own & Iv & Lnk & Psrc & Krow).
assert(Fx0:Yl en2=Yl x0)by(rewrite Fx;change(Yl u3=Yl u);exact Fu3).
assert(Ebw:bw'=bw)by(rewrite Lb,Eb in Lbw;injection Lbw as ->;reflexivity);subst bw'.
set(P:=fun v=>YJw x0 h others v /\~Src v /\v<>ow)in Own.
destruct(Y2O x0 h owns bs ts arr old others bw T Cb)as(rb & Irb & Arb & Brb & Rrb).
assert(Ov:Ywi x0 bw P).
{ pose proof(YbLw x0 h rb P Rrb)as Oo;rewrite Arb,Brb in Oo;exact(Oo Own). }
assert(Oven:Ywi eg bw P)by(apply(YbLi x0 eg bw P);[rewrite Fx;reflexivity|exact Ov]).
assert(F1:f=n2w 1).
{ destruct(YOj eg g0 _ Run)as[E0|(st & vl & _ & _ & E1)].
- injection E0 as -> _;exfalso;cbn in Fz;discriminate Fz.
- injection E1 as -> _;reflexivity. }
subst f.
destruct(YQM eg g0 bw key' val P C Lt Lk Oven Run)as((q & Iq & Aq & Bq & Rq) & NSrc & Nw).
destruct(SrcP src Psrc)as((qs & Iqs & Aqs & Bqs) & Nsw).
destruct(List.in_split q others Iq)as(o1 & o2 & Eoth).
assert(Peer:List.In qs(old++o1++o2)).
{ rewrite Eoth in Iqs;apply List.in_app_or in Iqs;apply List.in_or_app;right;apply List.in_or_app.
destruct Iqs as[I|[<-|I]];[left;exact I|exfalso;apply NSrc;rewrite <-Aq,Aqs;exact Psrc|right;exact I]. }
assert(Edw:dw=val).
{ unfold u3 in Ldw;rewrite YaA9 in Ldw;injection Ldw as ->;reflexivity. }
assert(Es3:eval u3(RField 2(Var Local(strlit "s")))=Some(ValWord src)).
{ cbn[eval];unfold u3;rewrite Yaal by discriminate;rewrite Lu2 by discriminate;rewrite Ls;reflexivity. }
assert(Esw':sw=src)by(rewrite Es3 in Esw;injection Esw as ->;reflexivity).
assert(HS:Ya en2(strlit "src")(Yv qs))by(unfold Ya;rewrite Aqs,<-Esw';exact Lsr).
assert(HD:Ya en2(strlit "dst")(Yv q))by(unfold Ya;rewrite Aq,<-Edw;exact Ld).
rewrite Eoth in T.
destruct(YcUq initial x0 en2 fin fin h owns bs ts arr old o1 q o2 qs rv M Ren Fx0 eq_refl HS HD Peer
ltac:(rewrite Bqs,Bq;reflexivity)Rq T Run2)as(h' & a & Grow & T2 & Ready2 & Keep).
assert(Dom:memaddrs fin=memaddrs x0).
{ rewrite(proj1(evaluate_invariants _ _ _ _ Run2));exact(f_equal(@memaddrs 64 F)Fx0). }
assert(Byte:be fin=be x0).
{ rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run2))));exact(f_equal(@be 64 F)Fx0). }
pose proof T as T';destruct T' as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & OB & OT).
split.
2:{ intros base len addr O Cw;change(memory fin addr=memory u addr).
rewrite(Keep base len addr(or_introl O)Cw);exact(f_equal(fun x=>memory x addr)Fx). }
exists fin;split;[reflexivity|].
exists h',old,(o1++Ydt q a::o2),Src,bw,ow;split;[exact T2|split;[exact Eb|split]].
{ rewrite(YagW x0 fin h owns bs ts arr old _ _ bs 80 32 T OB ltac:(lia)Keep);exact Cb. }
split;[exact Eo|split].
{ rewrite(YagW x0 fin h owns bs ts arr old _ _ ts 72 32 T OT ltac:(lia)Keep);exact Co. }
split.
{ intros w Sw;destruct(SrcP w Sw)as((q' & Iq' & A' & B') & Ne);split;[|exact Ne].
rewrite Eoth in Iq';destruct(Ygob o1 o2 q a q' Iq')as[(-> & I2)|(_ & _ & I2)].
- exists(Ydt q a);exact(conj I2(conj A' B')).
- exists q';exact(conj I2(conj A' B')). }
split.
{ apply(YUR fin bw _ P);[|rewrite <-Arb;apply(Y59 x0 fin h rb _ P Rrb);
[rewrite Arb;exact Own|exact Dom|intros b' n x Seg Cw;apply(Keep b' n x);[right;exists rb;split;[apply List.in_or_app;left;exact Irb|exact Seg]|exact Cw]]].
intros w((q' & Iq' & A' & B' & R') & NS & NO);split;[|split;[exact NS|exact NO]].
rewrite Eoth in Iq';destruct(Ygob o1 o2 q a q' Iq')as[(-> & I2)|(_ & I1 & I2)].
- exists(Ydt q a);exact(conj I2(conj A'(conj B' Ready2))).
- exists q';split;[exact I2|split;[exact A'|split;[exact B'|]]].
apply(Ysd x0 fin h h' q' R'(proj1(conj Grow I))Dom Byte).
intros b' n x Seg Cw;apply(Keep b' n x);[right;exists q';split;[apply List.in_or_app;right;exact I1|exact Seg]|exact Cw]. }
pose proof T as T'';destruct T'' as(_ & _ & _ & _ & _ & _ & _ & ReadyOld & _).
split;[|intros r' Ir Ar;apply(YXY x0 fin h r'(ReadyOld r' Ir)(Lnk r' Ir Ar)Dom Byte);
intros b' n x Seg Cw;apply(Keep b' n x);[right;exists r';split;[apply List.in_or_app;left;exact Ir|exact Seg]|exact Cw]].
destruct(YbAv fin h' owns bs ts arr old _ ow T2
ltac:(rewrite(YagW x0 fin h owns bs ts arr old _ _ ts 72 32 T OT ltac:(lia)Keep);exact Co))as(qt & Iqt & Aqt & Rqt).
rewrite <-Aqt;apply(Yb1P x0 fin h' qt Src);[rewrite Aqt;exact Iv|exact Rqt|exact Dom|].
intros b' n x Seg Cw;apply(Keep b' n x);[right;exists qt;split;[|exact Seg]|exact Cw].
apply List.in_or_app;right;apply List.in_app_or in Iqt;apply List.in_or_app.
destruct Iqt as[I|[E'|I]];[left;exact I|exfalso;apply Nw;rewrite <-Aq,<-Aqt,<-E';reflexivity|right;exact I].
Qed.


Theorem Yjyu {F}(initial:state 64 F)owns bs ts arr o b:
mapped initial ->YeJW initial owns bs ts arr o b ->
forall u v r flag key src,reached QG.entry_call initial YKE u ->
FLOOKUP(locals u)(strlit "outer")=Some o ->FLOOKUP(locals u)(strlit "bouter")=Some b ->
FLOOKUP(locals u)(strlit "s")=Some(panSem.RStruct[ValWord flag;ValWord key;ValWord src]) ->flag<>n2w 0 ->
evaluate(YKE,u)=(r,v) ->YWf r ->
YaEP owns bs ts arr o b key src(Yl u) ->YRl owns bs ts arr o b(Yl v).
Proof.
intros M Miss u v r flag key src R Lo Lb Ls Nf E N Arm.
exact(proj1(YcW1 initial owns bs ts arr o b M Miss u v r flag key src R Lo Lb Ls Nf E N Arm)).
Qed.
End Qac4.

Module Qa4c.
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
Import Qac4 QayN QacU Qbs Qah QbtV.
Import Permutation.

Example new_keeps_records:
keeps_key(strlit "ts")Yd2X(Yh guestFn_htab_new)=true /\
keeps_key(strlit "bs")Ydm(Yh guestFn_htab_new)=true.
Proof. vm_compute;split;reflexivity. Qed.

Lemma Ylzg {F}(s:state 64 F)hp owns bs ts arr old others:
Yhn s hp owns bs ts arr old others ->sourceBase<=w2n hp.
Proof.
intros T;pose proof T as(_ & _ & _ & _ & _ & Bind & _ & ReadyOld & _).
destruct(Ybg s bs _ old(Build_record_table 32 20 24 32)Bind ltac:(cbn;tauto))as(pre & rb & post & -> & _).
destruct(ReadyOld rb ltac:(apply List.in_or_app;right;left;reflexivity))as(Base & _ & Wide & Cont).
destruct(YgU s hp _ _ _ _ Cont Base Wide(Yv rb)88 ltac:(left;auto))as(_ & _ & Up);lia.
Qed.

 
Theorem alloc_step {F}(s t:state 64 F)hp owns bs ts arr old others:
mapped s ->Yhn s hp owns bs ts arr old others ->evaluate(YVt,s)=(None,t) ->
exists top dst,w2n hp+88<=w2n top /\Yhn t top owns bs ts arr old(dst::others) /\
FLOOKUP(locals t)(strlit "binner")=Some(ValWord(Yv dst)) /\Yv dst=hp /\Yas dst=32 /\
Yay t top dst /\(forall r,List.In r(old++others) ->Yv r<>hp) /\
(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) /\
(forall k,k<>strlit "binner" ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) /\memaddrs t=memaddrs s /\be t=be s.
Proof.
intros M T Run.
pose proof(Ylzg s hp owns bs ts arr old others T)as Base.
pose proof T as(H & Ah & Hi & Bs & Ts & Bind & TxB & ReadyOld & Grp & ND & Gap & Bounds & KL & KR & Top & OB & OT).
set(owns':=fun b n=>owns b n \/YBh bs arr b n).
assert(Grp':YcS s hp owns'(old++others))by exact(proj2(YczG s hp owns(YBh bs arr)_)(conj Grp Gap)).
assert(Bnd':forall b n,owns' b n ->w2n b+n<=w2n hp)
by(intros b n[O|(-> & ->)];[destruct(Bounds b n O);lia|unfold Yc5;lia]).
destruct(YjEU s t hp owns'(old++others)M H Base Hi Ah Grp' Bnd' Run)
as(top & dst & Ht & At & Range & Hw & Adr & Bd & Sd & Rd & Ne & Grp2).
destruct(YcW s t(Some(strlit "binner"))_ _ Run)as(body & ls & rt & rv & mid & (vs & Args & Lookup & Tick) & Body & Frame & Loc).
cbn[extra.OPT_MMAP eval]in Args;injection Args as <-.
rewrite(proj1 M)in Lookup.
assert(D:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
destruct(YcUm _ _ _ _ _ _ D Lookup)as(-> & _).
set(en:=set_locals ls(dec_clock s))in *.
assert(Men:mapped en)by exact M.
assert(Hen:Yo en hp)by exact H.
assert(Below:forall a,w2n a+8<=w2n hp ->memory t a=memory s a).
{ intros a Bound;change(memory(Yl t)a=memory s a);rewrite Frame;exact(Yafw en mid hp rv Men Hen Hi Body a Bound). }
assert(Dom:memaddrs t=memaddrs s).
{ change(memaddrs(Yl t)=memaddrs s);rewrite Frame;exact(proj1(evaluate_invariants _ _ _ _ Body)). }
assert(Byte:be t=be s).
{ change(be(Yl t)=be s);rewrite Frame;exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Body)))). }
assert(Glob:forall k,(k=strlit "bs" \/k=strlit "ts") ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k[->| ->].
- change(FLOOKUP(globals(Yl t))(strlit "bs")=FLOOKUP(globals en)(strlit "bs"));rewrite Frame;change(FLOOKUP(globals mid)(strlit "bs")=FLOOKUP(globals en)(strlit "bs")).
exact(Yao _ _(proj1 block_pointer_after_init)(Yh guestFn_htab_new,en)(proj1 M)(proj2 new_keeps_records)_ _ Body).
- change(FLOOKUP(globals(Yl t))(strlit "ts")=FLOOKUP(globals en)(strlit "ts"));rewrite Frame;change(FLOOKUP(globals mid)(strlit "ts")=FLOOKUP(globals en)(strlit "ts")).
exact(Yao _ _(proj1 union_keeps_records)(Yh guestFn_htab_new,en)(proj1 M)(proj1 new_keeps_records)_ _ Body). }
assert(Cell:forall base len off,owns base len ->off+8<=len ->Yj t base off=Yj s base off).
{ intros base len off O Small;destruct(Bounds base len O)as(Lo & _ & Up);unfold Yj;apply Below.
rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
exists top,dst;split;[lia|split;[|split;[rewrite Adr;exact Hw|split;[exact Adr|split;[exact Bd|split;[exact Rd|split;[exact Ne|split;[exact Below|split;[|split;[exact Dom|exact Byte]]]]]]]]]].
2:{ intros k K;rewrite Loc;cbn[YCU];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct(proj1(YczG t top owns(YBh bs arr)_)Grp2)as(G1 & G2).
split;[exact Ht|split;[exact At|split;[exact(proj2 Range)|split;[rewrite Glob by tauto;exact Bs|split;[rewrite Glob by tauto;exact Ts|split]]]]].
{ apply(YaZ9 s t bs _ old old);[|exact Bind|apply Ybyt].
intros spec I;split;[rewrite Dom;reflexivity|exact(Cell bs 80 _ OB(YbbO spec I))]. }
split.
{ intros spec I;destruct(TxB spec I)as(q & Iq & ((Dq & Gq) & Bq & Sq)).
exists q;split;[right;exact Iq|split;[split;[rewrite Dom;exact Dq|rewrite Cell with(len:=72);[exact Gq|exact OT|exact(YBv spec I)]]|split;[exact Bq|exact Sq]]]. }
split.
{ intros r I;destruct(ReadyOld r I)as(B & W & Wide & Cont).
apply(Ysd s t hp top r(conj B(conj W(conj Wide Cont)))ltac:(lia)Dom Byte).
intros b n a Seg Cw;apply Below;destruct(YgU s hp _ _ _ _ Cont B Wide b n Seg)as(_ & _ & Up).
unfold YA in Cw;lia. }
split.
{ apply(Yaf5 t top owns(dst::old++others));[|exact G1].
intros x;cbn[List.In];rewrite !List.in_app_iff;cbn[List.In];tauto. }
split.
{ rewrite List.map_app;cbn[List.map].
apply(Permutation_NoDup(Permutation_middle _ _ _)).
constructor;[rewrite <-List.map_app;intros Inm;apply List.in_map_iff in Inm as(r & Ar & Ir);exact(Ne r Ir(eq_trans Ar Adr))|rewrite <-List.map_app;exact ND]. }
split;[intros q I;apply G2;rewrite List.in_app_iff in I;cbn[List.In]in I;cbn[List.In];rewrite List.in_app_iff;tauto|].
split;[intros b n O;destruct(Bounds b n O);lia|].
repeat split;try assumption;lia.
Qed.

Import Q6e QI7 Qadg QAH QamJ Qcd Qdp QnD Qbf Qzl Qfp QlE Qbd Qara Qli QbT.
Local Abbreviation set_body:=(Yh guestFn_htab_set).

Example set_keeps_records:
keeps_key(strlit "ts")Yd2X set_body=true /\keeps_key(strlit "bs")Ydm set_body=true.
Proof. vm_compute;split;reflexivity. Qed.

Lemma nodup_app_apart {A B}(f:A->B)l1 l2 a b:List.NoDup(map f(l1++l2)) ->List.In a l1 ->List.In b l2 ->f a<>f b.
Proof.
induction l1 as[|x l1 IH];intros ND Ia Ib E;[destruct Ia|].
cbn[List.app List.map]in ND;inversion ND as[|y ys Nx ND'];subst.
destruct Ia as[<-|Ia];[apply Nx;rewrite E;apply List.in_map;apply List.in_or_app;right;exact Ib|exact(IH ND' Ia Ib E)].
Qed.

Lemma YgxT {F}(x y:state 64 F)tab bits P:
memaddrs y=memaddrs x ->(forall a,memory y a=memory x a) ->YgQ x tab bits P ->YgQ y tab bits P.
Proof.
intros D Mm(nodes & next & N & X & A);exists nodes,next;split;[exact(slot_same x y _ _ _ D Mm N)|split;[exact(slot_same x y _ _ _ D Mm X)|]].
intros i v L l24 l8;apply(A i v L);unfold Yfa in *;rewrite <-Mm;assumption.
Qed.

 
Theorem Ya7w {F}(w en fin:state 64 F)top owns bs ts arr pre rb post others qt key value ret(Q:word 64->Prop):
mapped en ->Yl en=Yl w ->
Yhn w top owns bs ts arr(pre++rb::post)others ->
YCd w rb ->YgQ w(Yv rb)(n2w 20*n2w 8)%w Q ->Q value ->Yas rb=20 ->
List.In qt others ->Yas qt=20 ->YhJ w(Yv qt)key ->
Ya en(strlit "t")(Yv rb) ->Ya en(strlit "key")key ->Ya en(strlit "value")value ->
evaluate(set_body,en)=(Some(panSem.Return ret),fin) ->
exists stop new,w2n top<=w2n stop /\Yhn fin stop owns bs ts arr(pre++Ydt rb new::post)others /\
YCd fin(Ydt rb new) /\YgQ fin(Yv rb)(n2w 20*n2w 8)%w Q /\
(forall b n x,Ymx owns(pre++post++others)b n ->YA b n x ->memory fin x=memory w x) /\
memaddrs fin=memaddrs w /\be fin=be w.
Proof.
intros M Fen T Lnk Own Qv Brb Iqt Bqt Key Ht Hk Hv Run.
pose proof T as(H & Ah & Hi & Bs & Ts & Bind & TxB & ReadyOld & Grp & ND & Gap & Bounds & KL & KR & Tp & OB & OT).
set(rows:=pre++post++others).
assert(InEq:forall x,List.In x((pre++rb::post)++others) <->List.In x(rb::rows)).
{ intros x;unfold rows;rewrite !List.in_app_iff;cbn[List.In];rewrite !List.in_app_iff;tauto. }
assert(Irb:List.In rb((pre++rb::post)++others))by(apply InEq;left;reflexivity).
assert(Iqt':List.In qt((pre++rb::post)++others))by(apply List.in_or_app;right;exact Iqt).
assert(Hen:Yo en top)by(change(Yo(Yl en)top);rewrite Fen;exact H).
assert(ReadyRb:Yay en top rb).
{ change(Yay(Yl en)top rb);rewrite Fen;apply ReadyOld;apply List.in_or_app;right;left;reflexivity. }
assert(GrpE:YcS en top owns(rb::rows)).
{ apply(YWJ w en top owns _ Fen);exact(Yaf5 w top owns _ _ InEq Grp). }
assert(GapE:forall q,List.In q(rb::rows) ->Yat(YBh bs arr)q)by(intros q I;apply Gap;apply InEq;exact I).
assert(Unique:forall q,List.In q rows ->Yv rb<>Yv q).
{ intros q I E.
rewrite <-List.app_assoc,List.map_app in ND;cbn[List.app List.map]in ND.
apply List.NoDup_remove_2 in ND;apply ND.
rewrite E,<-List.map_app;apply List.in_map;unfold rows in I;exact I. }
assert(GB:forall b n,YBh bs arr b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n top).
{ intros b n(-> & ->);unfold Yc5;lia. }
assert(Rqt:Ybb w top qt)by exact(proj1(proj1 Grp qt Iqt')).
destruct(YbIi w top qt key Rqt Key)as(Fit & Cells).
rewrite Bqt in Fit,Cells.
assert(Query:forall cell,Yct key(Yas rb)cell ->exists b n,Ymx owns rows b n /\YA b n cell).
{ intros cell Qc;rewrite Brb in Qc;destruct(Cells cell Qc)as(b & n & Seg & Cw);exists b,n;split;[right;exists qt;split;[unfold rows;rewrite !List.in_app_iff;tauto|exact Seg]|exact Cw]. }
destruct(YkSf en fin top owns(YBh bs arr)rb rows key value ret ReadyRb GrpE GapE Unique Bounds GB Query
ltac:(rewrite Brb;exact Fit)Hen Ah Hi M Ht Hk Hv Run)
as(stop & new & Hf & Af & Range & _ & Rd2 & Grp2 & Gap2 & Frame).
assert(MemE:forall x,memory en x=memory w x)by(intros x;exact(f_equal(fun st=>memory st x)Fen)).
assert(Keep:forall b n x,Ymx owns rows b n ->YA b n x ->memory fin x=memory w x).
{ intros b n x O C;rewrite(Frame b n x O C);exact(MemE x). }
assert(DomR:memaddrs fin=memaddrs w).
{ rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact(f_equal(@memaddrs 64 F)Fen). }
assert(ByteR:be fin=be w).
{ rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))));exact(f_equal(@be 64 F)Fen). }
 
assert(Trunc:YaM en top rb).
{ apply(Yhs w en top rb(f_equal(@memory 64 F)Fen)(f_equal(@memaddrs 64 F)Fen)(f_equal(@be 64 F)Fen)).
split;[exact(proj1(proj1 Grp rb Irb))|exact Lnk]. }
assert(SizeStride:20<=table_stride rb).
{ destruct ReadyRb as(_ & _ & _ & _ & _ & _ & _ & _ & Shape);rewrite <-Brb.
destruct Shape as[(Lay & _ & _)|(pos & next & ((Lay & _) & _) & _)];destruct Lay as(_ & _ & _ & _ & S & _);exact S. }
assert(RQ:Yoi(Yv rb)top(array_keys(table_arrays_at rb))(array_nodes(table_arrays_at rb))
(array_order(table_arrays_at rb))(YcT(table_arrays_at rb))(Qar.table_stride rb)key 20).
{ apply Ycy9;[lia|exact SizeStride|exact Fit| |].
- intros a Qa;destruct(Cells a Qa)as(b & n & Seg & Cw).
destruct Rqt as(B & _ & Wide & Rc).
destruct(Ycu w top _ _ _ _ Rc B Wide b n Seg)as(_ & _ & Up);unfold YA in Cw;lia.
- intros a Qa Reg;destruct(Cells a Qa)as(b & n & Seg & (Lo & Up)).
assert(Ne:Yv rb<>Yv qt)by(apply Unique;unfold rows;rewrite !List.in_app_iff;tauto).
pose proof(proj2 Grp rb qt Irb Iqt' Ne)as Ap.
unfold YbRt,Yu4 in Reg.
destruct Reg as[R|[R|[R|R]]];apply R;
[destruct(Ap b n(Yv rb)88 Seg ltac:(left;auto))as[X|X]
|destruct(Ap b n _ _ Seg ltac:(right;left;auto))as[X|X]
|destruct(Ap b n _ _ Seg ltac:(right;right;left;auto))as[X|X]
|destruct(Ap b n _ _ Seg ltac:(right;right;right;auto))as[X|X]];lia. }
assert(OwnE:YgQ en(Yv rb)(n2w(Yas rb)*n2w 8)%w Q)
by(rewrite Brb;exact(YgxT w en _ _ Q(f_equal(@memaddrs 64 F)Fen)MemE Own)).
destruct(YcE1 en fin top rb key value ret Q Trunc Hen Ah Hi ltac:(rewrite Brb;exact RQ)M Ht Hk Hv Qv OwnE Run)as(TR & Own2).
assert(LinkedT:YCd fin(Ydt rb new)).
{ destruct TR as[(Rr & L)|(nodes & order & stop' & _ & _ & (Rr & L))];
[rewrite(Yc4l fin stop top(Ydt rb new)rb Rd2 Rr eq_refl);exact L|
rewrite(Yc4l fin stop stop'(Ydt rb new)_ Rd2 Rr eq_refl);exact L]. }
 
assert(Slot:forall base len off',owns base len ->off'+8<=len ->Yj fin base off'=Yj w base off').
{ intros base len off' O Small;destruct(Bounds base len O)as(Lo & _ & Up);unfold Yj;apply(Keep base len);[left;exact O|].
unfold YA;rewrite Yq by(pose proof(w2n_lt top);lia);lia. }
assert(Glob:forall k,(k=strlit "bs" \/k=strlit "ts") ->FLOOKUP(globals fin)k=FLOOKUP(globals w)k).
{ intros k[-> | ->].
- rewrite(Yao _ _(proj1 block_pointer_after_init)(set_body,en)(proj1 M)(proj2 set_keeps_records)_ _ Run).
exact(f_equal(fun st=>FLOOKUP(globals st)(strlit "bs"))Fen).
- rewrite(Yao _ _(proj1 union_keeps_records)(set_body,en)(proj1 M)(proj1 set_keeps_records)_ _ Run).
exact(f_equal(fun st=>FLOOKUP(globals st)(strlit "ts"))Fen). }
set(old':=pre++Ydt rb new::post).
assert(InEq2:forall x,List.In x(Ydt rb new::rows) <->List.In x(old'++others)).
{ intros x;unfold rows,old';rewrite !List.in_app_iff;cbn[List.In];rewrite !List.in_app_iff;tauto. }
exists stop,new;split;[exact(proj1 Range)|split;[|split;[exact LinkedT|split;[rewrite <-Brb;exact Own2|split;[exact Keep|split;[exact DomR|exact ByteR]]]]]].
split;[exact Hf|split;[exact Af|split;[exact(proj2 Range)|split;[rewrite Glob by tauto;exact Bs|split;[rewrite Glob by tauto;exact Ts|split]]]]].
{ apply(YaZ9 w fin bs _(pre++rb::post)old');[|exact Bind|].
- intros spec I;split;[rewrite DomR;reflexivity|exact(Slot bs 80 _ OB(YbbO spec I))].
- unfold old';apply List.Forall2_app;[apply Ybyt|constructor;[repeat split|apply Ybyt]]. }
split.
{ intros spec I;destruct(TxB spec I)as(q & Iq & ((Dq & Gq) & Bq & Sq)).
exists q;split;[exact Iq|split;[split;[rewrite DomR;exact Dq|rewrite Slot with(len:=72);[exact Gq|exact OT|exact(YBv spec I)]]|split;[exact Bq|exact Sq]]]. }
split.
{ intros r I;unfold old' in I;apply List.in_app_or in I;destruct I as[I|[<-|I]];[| exact Rd2|].
all:apply(Ysd w fin top stop r);[apply ReadyOld;rewrite List.in_app_iff;cbn[List.In];tauto|exact(proj1 Range)|exact DomR|exact ByteR|].
all:intros b n x Seg Cw;apply(Keep b n x);[right;exists r;split;[unfold rows;rewrite !List.in_app_iff;tauto|exact Seg]|exact Cw]. }
split;[apply(Yaf5 fin stop owns _ _ InEq2);exact Grp2|].
split.
{ unfold old';rewrite !List.map_app;cbn[List.map];rewrite !List.map_app in ND;cbn[List.map]in ND;exact ND. }
split;[intros q I;apply Gap2;apply InEq2;exact I|].
split;[intros b n O;destruct(Bounds b n O);lia|].
repeat split;try assumption;lia.
Qed.

Import QajU.
Example htab_set_decl:FLOOKUP Yi(strlit "htab_set")=
Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(set_body,One)).
Proof. vm_compute;reflexivity. Qed.

Lemma YcA8 {F}(x:state 64 F)body ls rt:
code x=Yi ->
QJ.entry_call x(strlit "htab_set")[Var Local(strlit "bouter");RField 1(Var Local(strlit "s"));Var Local(strlit "binner")]body ls rt ->
body=set_body /\exists tw kw vw,FLOOKUP(locals x)(strlit "bouter")=Some(ValWord tw) /\eval x(RField 1(Var Local(strlit "s")))=Some(ValWord kw) /\
FLOOKUP(locals x)(strlit "binner")=Some(ValWord vw) /\
FLOOKUP ls(strlit "t")=Some(ValWord tw) /\FLOOKUP ls(strlit "key")=Some(ValWord kw) /\FLOOKUP ls(strlit "value")=Some(ValWord vw).
Proof.
intros C(vs & Args & Look & Tick);cbn[extra.OPT_MMAP]in Args.
destruct(eval x(Var Local(strlit "bouter")))as[a|]eqn:A in Args;[|discriminate Args].
destruct(eval x(RField 1(Var Local(strlit "s"))))as[k|]eqn:K in Args;[|discriminate Args].
destruct(eval x(Var Local(strlit "binner")))as[c|]eqn:V in Args;[injection Args as <-|discriminate Args].
unfold lookup_code in Look;rewrite C,htab_set_decl in Look;destruct(_ && _)%bool eqn:Shape in Look;[injection Look as <- <- <-|discriminate Look].
apply andb_true_iff in Shape as(_ & R);apply bool_decide_spec in R;inversion R;subst;
match goal with H:list.LIST_REL _[_;_;_] [_;_;_] |- _=>inversion H;subst end;
match goal with H:list.LIST_REL _[_;_] [_;_] |- _=>inversion H;subst end;
match goal with H:list.LIST_REL _[_] [_] |- _=>inversion H;subst end.
match goal with H:snd(_,One)=shape_of a |- _=>destruct(Ye4 a(eq_sym H))as[tw ->]end.
match goal with H:snd(_,One)=shape_of k |- _=>destruct(Ye4 k(eq_sym H))as[kw ->]end.
match goal with H:snd(_,One)=shape_of c |- _=>destruct(Ye4 c(eq_sym H))as[vw ->]end.
split;[reflexivity|exists tw,kw,vw;split;[exact A|split;[exact K|split;[exact V|split;[reflexivity|split;reflexivity]]]]].
Qed.

Lemma Yapx {F}(x y:state 64 F)h owns bs ts arr old others:
Yl x=Yl y ->Yhn x h owns bs ts arr old others ->Yhn y h owns bs ts arr old others.
Proof.
intros E(H & Ah & Hi & Bs & Ts & Bind & TxB & ReadyOld & Grp & ND & Gap & Bounds & Rest).
destruct(YamY x y E)as(Dm & Mm).
split;[change(Yo(Yl y)h);rewrite <-E;exact H|split;[exact Ah|split;[exact Hi|split;[|split;[|split;[|split;[|split;[|split]]]]]]]].
- change(FLOOKUP(globals(Yl y))(strlit "bs")=Some(ValWord bs));rewrite <-E;exact Bs.
- change(FLOOKUP(globals(Yl y))(strlit "ts")=Some(ValWord ts));rewrite <-E;exact Ts.
- apply(List.Forall2_impl(R1:=YaP x bs));[|exact Bind].
intros spec r(Sl & Rb);exact(conj(slot_same x y _ _ _ Dm Mm Sl)Rb).
- intros spec I;destruct(TxB spec I)as(q & Iq & Sl & Rb);exists q;exact(conj Iq(conj(slot_same x y _ _ _ Dm Mm Sl)Rb)).
- intros r I;exact(ready_frame x y h r(eq_sym E)(ReadyOld r I)).
- exact(YWJ x y h owns _(eq_sym E)Grp).
- exact(conj ND(conj Gap(conj Bounds Rest))).
Qed.

Lemma YbDy {F}(s t:state 64 F)d f args r:
evaluate(Call(Some(d,None))f args,s)=(r,t) ->YWf r ->r=None.
Proof.
intros E N;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
destruct(extra.OPT_MMAP(eval s)args)as[vs|];[|injection E as <- <-;exact(False_ind _ N)].
destruct(lookup_code(code s)f vs)as[[p[ls sh]]|];[|injection E as <- <-;exact(False_ind _ N)].
destruct(clock s=?0);[injection E as <- <-;exact(False_ind _ N)|].
rewrite ?fix_clock_evaluate in E.
destruct(evaluate(p,set_locals ls(dec_clock s)))as[[[| | | |v| |]|]u];
try solve[injection E as <- <-;first[exact(False_ind _ N)|reflexivity]];
destruct d as[[[]k]|];
repeat match type of E with context[if ?c then _ else _]=>destruct c end;
injection E as <- <-;first[exact(False_ind _ N)|reflexivity].
Qed.

Lemma Ygr2 {A B}(f:A->B)pre x post rest r:
List.NoDup(map f((pre++x::post)++rest)) ->List.In r(pre++post) ->f r<>f x.
Proof.
intros ND I E;rewrite <-List.app_assoc,List.map_app in ND;cbn[List.app List.map]in ND.
apply List.NoDup_remove_2 in ND;apply ND;rewrite <-E,<-List.map_app;apply List.in_map.
apply List.in_app_or in I;apply List.in_or_app;destruct I as[I|I];[left;exact I|right;apply List.in_or_app;left;exact I].
Qed.

Example miss_names:Yaao=Seq YVt YaJx.
Proof. reflexivity. Qed.

Import Qi4.
Theorem miss_arm {F}(initial:state 64 F)owns bs ts arr o b:
mapped initial ->YeJW initial owns bs ts arr o b.
Proof.
intros M u2 v2 r2 flag key src Ru2 Lb Ls G Body N Arm.
pose proof(YN _ _(proj1 M)_ _ Ru2)as C2.
assert(Hb:bool_decide(@n2w 64 1=n2w 0)=false)
by(destruct(bool_decide(@n2w 64 1=n2w 0))eqn:X;[apply bool_decide_spec in X;exfalso;exact(Qa4b.one_nonzero X)|reflexivity]).
unfold YWQ in Body;rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate in Body.
destruct(evaluate(If YSy Yaao YacI,u2))as[ri w2]eqn:Br.
pose proof Br as Br0.
rewrite evaluate_eqn in Br;cbn[evaluate_body]in Br;rewrite G in Br;cbn[ValWord]in Br;rewrite Hb in Br;cbn[negb]in Br.
rewrite miss_names in Br;rewrite evaluate_eqn in Br;cbn[evaluate_body]in Br;rewrite fix_clock_evaluate in Br.
destruct(evaluate(YVt,u2))as[ra w1]eqn:Ba.
destruct ra as[ra|].
{ exfalso;injection Br as E1 E2;subst ri w2;injection Body as E3 E4;subst r2 v2.
pose proof(YbDy u2 w1 _ _ _ _ Ba N)as X;discriminate X. }
destruct ri as[ri|].
{ exfalso;injection Body as E3 E4;subst r2 v2.
pose proof(YbDy w1 w2 _ _ _ _ Br N)as X;discriminate X. }
assert(Rif:reached QG.entry_call initial(If YSy Yaao YacI)u2)
by(eapply reached_child;[exact Ru2|apply seq_left_run]).
assert(Rfresh:reached QG.entry_call initial Yaao u2).
{ pose proof(reached_child _ _ _ _ _ _ Rif(branch_run _ Yaao YacI u2(n2w 1)G))as Rb.
exact Rb. }
rewrite miss_names in Rfresh.
assert(Ralloc:reached QG.entry_call initial YVt u2)by(eapply reached_child;[exact Rfresh|apply seq_left_run]).
assert(Rpub:reached QG.entry_call initial YaJx w1)by(eapply reached_child;[exact Rfresh|exact(seq_right_run _ _ _ _ Ba)]).
assert(Runion:reached QG.entry_call initial YarC w2)by(eapply reached_child;[exact Ru2|exact(seq_right_run _ _ _ _ Br0)]).
pose proof(path_mapped _ _ _ _ M Ru2)as M2.
destruct Arm as(x0 & h & old & others & Src & bw & ow & Fx & T & Eb & Cb & Eo & Co & SrcP & Own & Iv & Lnk & Psrc & Krow).
assert(Fx2:Yl x0=Yl u2)by(rewrite Fx;reflexivity).
destruct(YamY x0 u2 Fx2)as(Dm2 & Mm2).
assert(Be2:be u2=be x0)by exact(eq_sym(f_equal(@be 64 F)Fx2)).
pose proof(Yapx x0 u2 h owns bs ts arr old others Fx2 T)as Tu.
destruct(alloc_step u2 w1 h owns bs ts arr old others M2 Tu Ba)
as(top1 & dst & G1 & T1 & Lbin & Adst & Bdst & Rdst & Ne1 & Below1 & Loc1 & Dom1 & Byte1).
pose proof T as(H0 & _ & _ & _ & _ & Bind & TxB & ReadyOld & Grp & ND & _ & Bounds & _ & _ & _ & OB & OT).
 
assert(K1:forall a,w2n a+8<=w2n h ->memory w1 a=memory x0 a)by(intros a L;rewrite Below1 by exact L;exact(Mm2 a)).
assert(D1:memaddrs w1=memaddrs x0)by(rewrite Dom1;exact Dm2).
assert(B1:be w1=be x0)by(rewrite Byte1;exact Be2).
assert(SegBelow:forall q c n a,List.In q(old++others) ->YV q c n ->YA c n a ->w2n a+8<=w2n h).
{ intros q c n a I Seg Cw;destruct(proj1(proj1 Grp q I))as(Bq & _ & Wq & Cq).
destruct(Ycu x0 h _ _ _ _ Cq Bq Wq c n Seg)as(_ & _ & Up);unfold YA in Cw;lia. }
destruct(Y2O x0 h owns bs ts arr old others bw T Cb)as(rb & Irb & Arb & Brb & Rrb).
destruct(TxB(Build_record_table 32 20 24 8)ltac:(cbn;tauto))as(qt & Iqt & ((_ & Sqt) & Bqt & _)).
assert(Aqt:Yv qt=ow)by(cbn[record_offset]in Sqt;rewrite Co in Sqt;injection Sqt as ->;reflexivity).
cbn[record_key_size]in Bqt.
assert(Iqt':List.In qt(old++others))by(apply List.in_or_app;right;exact Iqt).
assert(Irb':List.In rb(old++others))by(apply List.in_or_app;left;exact Irb).
assert(Rqt:Ybb x0 h qt)by exact(proj1(proj1 Grp qt Iqt')).
assert(KeepX1:forall q c n a,List.In q(old++others) ->YV q c n ->YA c n a ->memory w1 a=memory x0 a)
by(intros q c n a I Seg Cw;exact(K1 a(SegBelow q c n a I Seg Cw))).
 
pose proof(YP _ _ _ _ Ba M2)as Mw1.
assert(Cw1:code w1=Yi)by exact(proj1 Mw1).
unfold YaJx in Br;rewrite evaluate_eqn in Br;cbn[evaluate_body]in Br;rewrite ?fix_clock_evaluate in Br.
destruct(extra.OPT_MMAP(eval w1)[Var Local(strlit "bouter");RField 1(Var Local(strlit "s"));Var Local(strlit "binner")])as[vs|]eqn:A;[|discriminate Br].
destruct(lookup_code(code w1)(strlit "htab_set")vs)as[[pc[ls sh]]|]eqn:L;[|discriminate Br].
destruct(clock w1=?0)eqn:Cl;[discriminate Br|apply N.eqb_neq in Cl].
assert(Es:QJ.entry_call w1(strlit "htab_set")[Var Local(strlit "bouter");RField 1(Var Local(strlit "s"));Var Local(strlit "binner")]pc ls sh)
by(exists vs;auto).
destruct(YcA8 w1 pc ls sh Cw1 Es)as(-> & tw & kw & vw & Ltw & Ekw & Lvw & Lt & Lk & Lv).
rewrite ?fix_clock_evaluate in Br.
set(es:=set_locals ls(dec_clock w1))in *.
destruct(evaluate(set_body,es))as[res fs]eqn:Rs.
destruct res as[[| | | |rv| |]|];try discriminate Br.
destruct(negb _);[discriminate Br|injection Br as <-].
assert(Ls1:FLOOKUP(locals w1)(strlit "s")=Some(panSem.RStruct[ValWord flag;ValWord key;ValWord src]))by(rewrite Loc1 by discriminate;exact Ls).
assert(Etw:tw=bw)by(rewrite Loc1 in Ltw by discriminate;rewrite Lb,Eb in Ltw;injection Ltw as ->;reflexivity).
assert(Ekw':kw=key)by(cbn[eval]in Ekw;rewrite Ls1 in Ekw;injection Ekw as ->;reflexivity).
assert(Evw:vw=h)by(rewrite Lbin,Adst in Lvw;injection Lvw as ->;reflexivity).
subst tw kw vw.
destruct(List.in_split rb old Irb)as(pre & post & Eold).
set(P:=fun v=>YJw x0 h others v /\~Src v /\v<>ow)in Own.
set(Q:=fun v=>YJw w1 top1(dst::others)v /\~Src v /\v<>ow).
assert(Own1:YgQ w1(Yv rb)(n2w 20*n2w 8)%w Q).
{ apply(YUR w1 _ _ P Q);[|apply(Y59 x0 w1 h rb _ P Rrb);[rewrite Arb;exact Own|exact D1|exact(fun c n a=>KeepX1 rb c n a Irb')]].
intros v((q & Iq & Aq & Bq & Rq) & NS & NO);split;[|split;[exact NS|exact NO]].
exists q;split;[right;exact Iq|split;[exact Aq|split;[exact Bq|]]].
apply(Ysd x0 w1 h top1 q Rq ltac:(lia)D1 B1(fun c n a=>KeepX1 q c n a(List.in_or_app _ _ _(or_intror Iq)))). }
assert(Qh:Q h).
{ split;[exists dst;split;[left;reflexivity|split;[exact Adst|split;[exact Bdst|exact Rdst]]]|split].
- intros Sh;destruct(SrcP h Sh)as((q & Iq & Aq & _) & _);exact(Ne1 q(List.in_or_app _ _ _(or_intror Iq))Aq).
- intros E;apply(Ne1 qt Iqt');rewrite Aqt;exact(eq_sym E). }
assert(Key1:YhJ w1(Yv qt)key)by(apply(Yb06 x0 w1 h qt key Rqt);[rewrite Aqt;exact Krow|exact D1|exact K1]).
assert(Lnk1:YCd w1 rb)by exact(YXY x0 w1 h rb Rrb(Lnk rb Irb Arb)D1 B1(fun c n a=>KeepX1 rb c n a Irb')).
rewrite Eold in T1.
destruct(Ya7w w1 es fs top1 owns bs ts arr pre rb post(dst::others)qt key h rv Q Mw1 eq_refl T1 Lnk1 Own1 Qh Brb
(or_intror Iqt)Bqt Key1 ltac:(unfold Ya;rewrite Arb;exact Lt)Lk Lv Rs)
as(stop & new & Gs & T2 & Lnk2 & Own2 & Keep2 & Dom2 & Byte2).
 
set(w2:=set_locals(locals w1)fs)in *.
assert(Cw2:code w2=Yi)by exact(YN _ _(proj1 M)_ _ Runion).
unfold YarC in Body;rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite ?fix_clock_evaluate in Body.
destruct(extra.OPT_MMAP(eval w2)[Var Local(strlit "binner");RField 2(Var Local(strlit "s"))])as[vs2|]eqn:A2;[|injection Body as <- <-;exact(False_ind _ N)].
destruct(lookup_code(code w2)(strlit "htab_union_into")vs2)as[[pc2[ls2 sh2]]|]eqn:L2;[|injection Body as <- <-;exact(False_ind _ N)].
destruct(clock w2=?0)eqn:Cl2;[injection Body as <- <-;exact(False_ind _ N)|apply N.eqb_neq in Cl2].
assert(Eu:QJ.entry_call w2(strlit "htab_union_into")[Var Local(strlit "binner");RField 2(Var Local(strlit "s"))]pc2 ls2 sh2)
by(exists vs2;auto).
destruct(YbAA w2 pc2 ls2 sh2 Cw2 Eu)as(-> & dw & sw & Ldw & Esw & Ld & Lsr).
rewrite ?fix_clock_evaluate in Body.
set(eu:=set_locals ls2(dec_clock w2))in *.
destruct(evaluate(union_body,eu))as[res2 fu]eqn:Ru.
destruct res2 as[[| | | |rv2| |]|];try solve[injection Body as <- <-;exact(False_ind _ N)].
destruct(negb _);[injection Body as <- <-;exact(False_ind _ N)|injection Body as <- <-].
change(YRl owns bs ts arr o b(Yl fu) /\Yb0 owns(Yl u2)(Yl fu)).
assert(Edw:dw=h)by(change(FLOOKUP(locals w1)(strlit "binner")=Some(ValWord dw))in Ldw;rewrite Lbin,Adst in Ldw;injection Ldw as ->;reflexivity).
assert(Esw':sw=src)by(change(eval w1(RField 2(Var Local(strlit "s")))=Some(ValWord sw))in Esw;cbn[eval]in Esw;rewrite Ls1 in Esw;injection Esw as ->;reflexivity).
subst dw sw.
destruct(SrcP src Psrc)as((qs & Iqs & Aqs & Bqs) & Nsw).
assert(Ren:reached QG.entry_call initial union_body eu)by(eapply reached_child;[exact Runion|exact(called_run _ _ _ w2 _ _ _ Eu)]).
set(old':=pre++Ydt rb new::post).
assert(InRows2:forall q,List.In q others ->List.In q(pre++post++dst::others))
by(intros q I;rewrite !List.in_app_iff;cbn[List.In];tauto).
assert(ReadyD:Yay fs stop dst).
{ apply(Ysd w1 fs top1 stop dst Rdst Gs Dom2 Byte2).
intros c n a Seg Cw;apply(Keep2 c n a);[right;exists dst;split;[rewrite !List.in_app_iff;cbn[List.In];tauto|exact Seg]|exact Cw]. }
destruct(YcUq initial fs eu fu fu stop owns bs ts arr old' []dst others qs rv2 M Ren eq_refl eq_refl
ltac:(unfold Ya;rewrite Aqs;exact Lsr)ltac:(unfold Ya;rewrite Adst;exact Ld)
ltac:(apply List.in_or_app;right;exact Iqs)ltac:(rewrite Bqs,Bdst;reflexivity)ReadyD T2 Ru)
as(h3 & a3 & G3 & T3 & Ready3 & Keep3).
assert(Dom3:memaddrs fu=memaddrs fs)by exact(proj1(evaluate_invariants _ _ _ _ Ru)).
assert(Byte3:be fu=be fs)by exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Ru)))).
assert(InRows3:forall q,List.In q(old'++others) ->List.In q(old'++[]++others))by(intros q I;exact I).
assert(KeepAll:forall q c n a,List.In q others ->YV q c n ->YA c n a ->memory fu a=memory x0 a).
{ intros q c n a I Seg Cw.
rewrite(Keep3 c n a(or_intror(ex_intro _ q(conj(List.in_or_app _ _ _(or_intror I))Seg)))Cw).
rewrite(Keep2 c n a(or_intror(ex_intro _ q(conj(InRows2 q I)Seg)))Cw).
exact(KeepX1 q c n a(List.in_or_app _ _ _(or_intror I))Seg Cw). }
assert(Irb'2:List.In(Ydt rb new)(old'++[]++others))by(apply List.in_or_app;left;unfold old';apply List.in_or_app;right;left;reflexivity).
pose proof T2 as(_ & _ & _ & _ & _ & _ & _ & ReadyOld2 & _).
assert(Rrb2:Yay fs stop(Ydt rb new))by(apply ReadyOld2;unfold old';apply List.in_or_app;right;left;reflexivity).
assert(KeepRb:forall c n a,YV(Ydt rb new)c n ->YA c n a ->memory fu a=memory fs a)
by(intros c n a Seg Cw;exact(Keep3 c n a(or_intror(ex_intro _ _(conj Irb'2 Seg)))Cw)).
pose proof(Bounds bs 80 OB)as(BL & _ & BU).
pose proof(Bounds ts 72 OT)as(TL & _ & TU).
split.
2:{ intros base len addr O Cw;change(memory fu addr=memory u2 addr).
rewrite(Keep3 base len addr(or_introl O)Cw),(Keep2 base len addr(or_introl O)Cw).
apply Below1;destruct(Bounds base len O)as(_ & _ & HiB);unfold YA in Cw;lia. }
exists fu;split;[reflexivity|].
exists h3,old',(Ydt dst a3::others),Src,bw,ow;split;[exact T3|split;[exact Eb|split]].
{ rewrite(YagW fs fu stop owns bs ts arr old' _ _ bs 80 32 T2 OB ltac:(lia)Keep3).
rewrite(YagW w1 fs top1 owns bs ts arr _ _ _ bs 80 32 T1 OB ltac:(lia)Keep2).
unfold Yj;rewrite K1;[exact Cb|rewrite Yq by(pose proof(w2n_lt h);lia);lia]. }
split;[exact Eo|split].
{ rewrite(YagW fs fu stop owns bs ts arr old' _ _ ts 72 32 T2 OT ltac:(lia)Keep3).
rewrite(YagW w1 fs top1 owns bs ts arr _ _ _ ts 72 32 T1 OT ltac:(lia)Keep2).
unfold Yj;rewrite K1;[exact Co|rewrite Yq by(pose proof(w2n_lt h);lia);lia]. }
split.
{ intros v Sv;destruct(SrcP v Sv)as((q & Iq & Aq & Bq) & Ne);split;[exists q;split;[right;exact Iq|split;[exact Aq|exact Bq]]|exact Ne]. }
split.
{ apply(YUR fu _ _ Q).
- intros v((q & Iq & Aq & Bq & Rq) & NS & NO);split;[|split;[exact NS|exact NO]].
destruct Iq as[<-|Iq].
+ exists(Ydt dst a3);split;[left;reflexivity|split;[exact Aq|split;[exact Bq|exact Ready3]]].
+ exists q;split;[right;exact Iq|split;[exact Aq|split;[exact Bq|]]].
apply(Ysd fs fu stop h3 q);[|exact G3|exact Dom3|exact Byte3|].
* apply(Ysd w1 fs top1 stop q Rq Gs Dom2 Byte2).
intros c n a Seg Cw;exact(Keep2 c n a(or_intror(ex_intro _ q(conj(InRows2 q Iq)Seg)))Cw).
* intros c n a Seg Cw;exact(Keep3 c n a(or_intror(ex_intro _ q(conj(List.in_or_app _ _ _(or_intror Iq))Seg)))Cw).
- rewrite <-Arb;change(YgQ fu(Yv(Ydt rb new))(n2w 20*n2w 8)%w Q).
exact(Y59 fs fu stop(Ydt rb new)_ Q Rrb2 Own2 Dom3 KeepRb). }
split.
{ destruct(T3)as(_ & _ & _ & _ & _ & _ & _ & _ & Grp3 & _).
rewrite <-Aqt;apply(Yb1P x0 fu h3 qt Src).
- rewrite Aqt;exact Iv.
- exact(proj1(proj1 Grp3 qt ltac:(apply List.in_or_app;right;right;exact Iqt))).
- rewrite Dom3,Dom2,D1;reflexivity.
- intros c n a Seg Cw;exact(KeepAll qt c n a Iqt Seg Cw). }
intros r Ir Ar;unfold old' in Ir;apply List.in_app_or in Ir;destruct Ir as[Ir|[<-|Ir]].
- exfalso;destruct T3 as(_ & _ & _ & _ & _ & _ & _ & _ & _ & ND3 & _).
apply(Ygr2 Yv pre(Ydt rb new)post _ r ND3);[apply List.in_or_app;left;exact Ir|rewrite Ar;exact(eq_sym Arb)].
- exact(YXY fs fu stop(Ydt rb new)Rrb2 Lnk2 Dom3 Byte3 KeepRb).
- exfalso;destruct T3 as(_ & _ & _ & _ & _ & _ & _ & _ & _ & ND3 & _).
apply(Ygr2 Yv pre(Ydt rb new)post _ r ND3);[apply List.in_or_app;right;exact Ir|rewrite Ar;exact(eq_sym Arb)].
Qed.
End Qa4c.

Module QbjF.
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

Lemma load_word {F}(s:state 64 F)e v:eval s(panLang.Load One e)=Some v ->exists w,v=ValWord w.
Proof.
cbn[eval];destruct(eval s e)as[[[a]| | ]|];try discriminate.
cbn[mem_load mem_load_f is_wf_shape];destruct(classical_dec _);[|discriminate].
destruct(memory s a)as[w];intros E;injection E as <-;exists w;reflexivity.
Qed.

 
Definition storage_seed {F}(y:state 64 F)owns bs ts arr:=
forall h old others bw ow,Yhn y h owns bs ts arr old others ->
Yj y bs 32=panSem.Word bw ->Yj y ts 32=panSem.Word ow ->
exists Src:word 64->Prop,(forall v,Src v ->YZy others v /\v<>ow) /\
YgQ y bw(n2w 20*n2w 8)%w(fun v=>YJw y h others v /\~Src v /\v<>ow) /\
Y72 y ow Src /\(forall r,List.In r old ->Yv r=bw ->YCd y r).
End QbjF.

Module Qatu.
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

Theorem YcDS {F}(initial s t:state 64 F)hp owns bs ts arr old others off bspec tspec:
mapped initial ->reached QG.entry_call initial(YAH off)s ->
List.In bspec(block_rows++[YaC]) ->record_offset bspec=off ->
List.In tspec tx_rows ->record_offset tspec=off ->record_key_size tspec=record_key_size bspec ->
Yhn s hp owns bs ts arr old others ->evaluate(YAH off,s)=(None,t) ->
exists h pre dst post a,old=pre++dst::post /\Yaj s bs off(Yv dst) /\w2n hp<=w2n h /\
Yhn t h owns bs ts arr(pre++Ydt dst a::post)others /\
(forall b n x,Ymx owns(pre++post++others)b n ->YA b n x ->memory t x=memory s x) /\
memaddrs t=memaddrs s /\be t=be s.
Proof.
intros M At Ib Ob It Ot Wd(H & Ah & Hi & Bs & Ts & Bind & TxB & ReadyOld & Grp & ND & Gap & Bounds & KL & KR & Top & OB & OT)Run.
pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(Ybg s bs _ old bspec Bind Ib)as(pre & dst & post & -> & Rd).
destruct(TxB tspec It)as(src & Isrc & Rs).
pose proof Rd as((Dd & Sd) & Bd & Std);pose proof Rs as((Ds & Ss) & Bsr & Sts).
rewrite Ob in Sd,Dd;rewrite Ot in Ss,Ds.
destruct(Yavf s t off bs ts(Yv src)(Yv dst)C Bs Ts(conj Dd Sd)(conj Ds Ss)Run)
as(en & fin & ret & Edge & Dst & Src & Fen & Eu & Ft).
assert(Root:reached QG.entry_call initial union_body en)by(eapply reached_child;[exact At|exact Edge]).
set(rows:=pre++post++others).
assert(InEq:forall x,List.In x((pre++dst::post)++others) <->List.In x(dst::rows)).
{ intros x;unfold rows;rewrite !List.in_app_iff;cbn[List.In];rewrite !List.in_app_iff;tauto. }
assert(Hen:Yo en hp)by(change(Yo(Yl en)hp);rewrite Fen;exact H).
assert(ReadyDst:Yay en hp dst).
{ change(Yay(Yl en)hp dst);rewrite Fen;apply ReadyOld;apply List.in_or_app;right;left;reflexivity. }
assert(GrpE:YcS en hp owns(dst::rows)).
{ apply(YWJ s en hp owns _ Fen);exact(Yaf5 s hp owns _ _ InEq Grp). }
assert(GapE:forall q,List.In q(dst::rows) ->Yat(YBh bs arr)q)by(intros q I;apply Gap;apply InEq;exact I).
assert(Peer:List.In src rows)by(unfold rows;rewrite !List.in_app_iff;tauto).
assert(Width:Yas src=Yas dst)by(rewrite Bsr,Bd;exact Wd).
assert(Unique:forall q,List.In q rows ->Yv dst<>Yv q).
{ intros q I E.
rewrite <-List.app_assoc,List.map_app in ND;cbn[List.app List.map]in ND.
apply List.NoDup_remove_2 in ND;apply ND.
rewrite E,<-List.map_app;apply List.in_map;unfold rows in I;rewrite List.map_app in *;exact I. }
assert(GB:forall b n,YBh bs arr b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp).
{ intros b n(-> & ->);unfold Yc5;lia. }
destruct(Yd3r initial en fin hp owns(YBh bs arr)dst rows src ret M Root Src Dst Peer Width Unique Bounds GB Hen Ah Hi ReadyDst GrpE GapE Eu)
as(h & a & Hf & Af & Range & _ & ReadyNew & Grp2 & Gap2 & Frame).
destruct(evaluate_invariants _ _ _ _ Run)as(DomR & _ & ByteR & _).
assert(MemT:forall x,memory t x=memory fin x)by(intros x;exact(f_equal(fun st=>memory st x)Ft)).
assert(MemE:forall x,memory en x=memory s x)by(intros x;exact(f_equal(fun st=>memory st x)Fen)).
assert(Keep:forall b n x,Ymx owns rows b n ->YA b n x ->memory t x=memory s x).
{ intros b n x O W;rewrite MemT,(Frame b n x O W);exact(MemE x). }
assert(Slot:forall base len off',owns base len ->w2n base+len<=dimword 64 ->off'+8<=len ->memory t(base+n2w off')%w=memory s(base+n2w off')%w).
{ intros base len off' O Fit Small;apply(Keep base len);[left;exact O|].
destruct(Bounds base len O)as(Lo & _ & Up).
unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(BsT:FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs)).
{ change(FLOOKUP(globals(Yl t))(strlit "bs")=Some(ValWord bs));rewrite Ft.
change(FLOOKUP(globals fin)(strlit "bs")=Some(ValWord bs)).
rewrite(Yao _ _(proj1 block_pointer_after_init)(union_body,en)(eq_trans(YN _ _(proj1 M)_ _ Root)eq_refl)(proj2(proj2 union_keeps_records))_ _ Eu).
change(FLOOKUP(globals(Yl en))(strlit "bs")=Some(ValWord bs));rewrite Fen;exact Bs. }
assert(TsT:FLOOKUP(globals t)(strlit "ts")=Some(ValWord ts)).
{ change(FLOOKUP(globals(Yl t))(strlit "ts")=Some(ValWord ts));rewrite Ft.
change(FLOOKUP(globals fin)(strlit "ts")=Some(ValWord ts)).
rewrite(Yao _ _(proj1 union_keeps_records)(union_body,en)(YN _ _(proj1 M)_ _ Root)(proj1(proj2 union_keeps_records))_ _ Eu).
change(FLOOKUP(globals(Yl en))(strlit "ts")=Some(ValWord ts));rewrite Fen;exact Ts. }
set(old':=pre++Ydt dst a::post).
assert(InEq2:forall x,List.In x(Ydt dst a::rows) <->List.In x(old'++others)).
{ intros x;unfold rows,old';rewrite !List.in_app_iff;cbn[List.In];rewrite !List.in_app_iff;tauto. }
assert(HT:Yo t h)by(change(Yo(Yl t)h);rewrite Ft;exact Hf).
exists h,pre,dst,post,a;split;[reflexivity|split;[exact(conj Dd Sd)|split;[lia|]]].
split;[|split;[exact Keep|split;[exact DomR|exact ByteR]]].
split;[exact HT|split;[exact Af|split;[exact(proj2 Range)|split;[exact BsT|split;[exact TsT|split]]]]].
{ apply(YaZ9 s t bs _(pre++dst::post)old');[|exact Bind|].
- intros spec I;split;[rewrite DomR;reflexivity|].
unfold Yj;apply(Slot bs 80);[exact OB|destruct(Bounds bs 80 OB);pose proof(w2n_lt hp);lia|exact(YbbO spec I)].
- unfold old';apply List.Forall2_app;[apply Ybyt|constructor;[repeat split|apply Ybyt]]. }
split.
{ intros spec I;destruct(TxB spec I)as(q & Iq & ((Dq & Gq) & Bq & Sq)).
exists q;split;[exact Iq|split;[split|split;[exact Bq|exact Sq]]].
- rewrite DomR;exact Dq.
- unfold Yj in *;rewrite(Slot ts 72);[exact Gq|exact OT|destruct(Bounds ts 72 OT);pose proof(w2n_lt hp);lia|exact(YBv spec I)]. }
split.
{ intros r I;unfold old' in I;apply List.in_app_or in I;destruct I as[I|[<-|I]].
2:{ change(Yay(Yl t)h(Ydt dst a));rewrite Ft;exact ReadyNew. }
all:assert(Rr:Yay s hp r)by(apply ReadyOld;rewrite List.in_app_iff;cbn[List.In];tauto).
all:destruct Rr as(Base & W & Wide & Cont);split;[exact Base|split;[exact W|split;[exact Wide|]]].
all:apply(Yfr s t hp h _ _ _(table_lanes r)_ Cont(proj1 Range)W eq_refl DomR ByteR).
all:intros b n x Seg Cw;apply(Keep b n x);[right;exists r;split;[unfold rows;rewrite !List.in_app_iff;tauto|exact Seg]|exact Cw]. }
split;[apply(Yaf5 t h owns _ _ InEq2);exact(YWJ fin t h owns _ Ft Grp2)|].
split.
{ unfold old';rewrite !List.map_app;cbn[List.map];rewrite !List.map_app in ND;cbn[List.map]in ND;exact ND. }
split;[intros q I;apply Gap2;apply InEq2;exact I|].
split;[intros b n O;destruct(Bounds b n O);lia|].
repeat split;try assumption;lia.
Qed.

Lemma YdX4 {F}(s:state 64 F)b off v v':Yaj s b off v ->Yaj s b off v' ->v=v'.
Proof. intros(_ & A)(_ & B);rewrite A in B;injection B as ->;reflexivity. Qed.

Lemma YcJy {F}(s:state 64 F)base specs items sp:
List.Forall2(YaP s base)specs items ->List.In sp specs ->exists r,List.In r items /\YaP s base sp r.
Proof.
induction 1 as[|x r xs rs R Rest IH];intros I;[destruct I|].
destruct I as[<-|I];[exists r;split;[left;reflexivity|exact R]|destruct(IH I)as(q & Iq & Rq);exists q;split;[right;exact Iq|exact Rq]].
Qed.

Lemma Yaqj {F}(s:state 64 F)base specs items:
List.Forall2(YaP s base)specs items ->List.NoDup(map Yv items) ->
forall sp1 sp2 a1 a2,List.In sp1 specs ->List.In sp2 specs ->record_offset sp1<>record_offset sp2 ->
Yaj s base(record_offset sp1)a1 ->Yaj s base(record_offset sp2)a2 ->a1<>a2.
Proof.
induction 1 as[|x r xs rs R Rest IH];intros ND sp1 sp2 a1 a2 I1 I2 Ne S1 S2 E;[destruct I1|].
cbn[List.map]in ND;apply List.NoDup_cons_iff in ND as[Nin ND'].
destruct I1 as[<-|I1];destruct I2 as[<-|I2].
- exact(Ne eq_refl).
- destruct(YcJy s base xs rs sp2 Rest I2)as(q & Iq & (Sq & _)).
pose proof(YdX4 s base _ _ _ S1(proj1 R))as X1;pose proof(YdX4 s base _ _ _ S2 Sq)as X2.
apply Nin;replace(Yv r)with(Yv q)by congruence;apply List.in_map;exact Iq.
- destruct(YcJy s base xs rs sp1 Rest I1)as(q & Iq & (Sq & _)).
pose proof(YdX4 s base _ _ _ S2(proj1 R))as X1;pose proof(YdX4 s base _ _ _ S1 Sq)as X2.
apply Nin;replace(Yv r)with(Yv q)by congruence;apply List.in_map;exact Iq.
- exact(IH ND' sp1 sp2 a1 a2 I1 I2 Ne S1 S2 E).
Qed.

 
Definition YSx {F}(s:state 64 F)h(old others:list table_instance)(Src:word 64->Prop)bs ts bw ow:=
Yj s bs 32=panSem.Word bw /\Yj s ts 32=panSem.Word ow /\
(forall v,Src v ->YZy others v /\v<>ow) /\
YgQ s bw(n2w 20*n2w 8)%w(fun v=>YJw s h others v /\~Src v /\v<>ow) /\
Y72 s ow Src /\(forall r,List.In r old ->Yv r=bw ->YCd s r).

 
Theorem Yael {F}(initial s t:state 64 F)hp owns bs ts arr old others off bspec tspec Src bw ow:
mapped initial ->reached QG.entry_call initial(YAH off)s ->
List.In bspec(block_rows++[YaC]) ->record_offset bspec=off ->
List.In tspec tx_rows ->record_offset tspec=off ->record_key_size tspec=record_key_size bspec ->off<>32 ->
Yhn s hp owns bs ts arr old others ->YSx s hp old others Src bs ts bw ow ->
evaluate(YAH off,s)=(None,t) ->
exists h old',w2n hp<=w2n h /\Yhn t h owns bs ts arr old' others /\YSx t h old' others Src bs ts bw ow.
Proof.
intros M At Ib Ob It Ot Wd Off T(Cb & Co & SrcP & Own & Iv & Lnk)Run.
destruct(YcDS initial s t hp owns bs ts arr old others off bspec tspec M At Ib Ob It Ot Wd T Run)
as(h & pre & dst & post & a & Eold & Sdst & G & T2 & Keep & Dom & Byte).
pose proof T as(H & _ & _ & _ & _ & Bind & TxB & ReadyOld & Grp & ND & _ & Bounds & _ & _ & _ & OB & OT).
assert(NDold:List.NoDup(map Yv old))by(rewrite List.map_app in ND;exact(List.NoDup_app_remove_r _ _ ND)).
destruct(YcJy s bs _ old(Build_record_table 32 20 24 32)Bind ltac:(cbn;tauto))as(r32 & _ & (S32 & _)).
assert(A32:Yv r32=bw)by(cbn[record_offset]in S32;pose proof(proj2 S32)as E;rewrite Cb in E;injection E as ->;reflexivity).
rewrite A32 in S32.
assert(Dne:Yv dst<>bw).
{ apply(Yaqj s bs _ old Bind NDold bspec(Build_record_table 32 20 24 32)_ _ Ib ltac:(cbn;tauto));
[rewrite Ob;cbn[record_offset];exact Off|rewrite Ob;exact Sdst|exact S32]. }
destruct(Y2O s hp owns bs ts arr old others bw T Cb)as(rb & Irb & Arb & Brb & Rrb).
set(rows:=pre++post++others).
assert(Irbr:List.In rb rows).
{ rewrite Eold in Irb;apply List.in_app_or in Irb;unfold rows;rewrite !List.in_app_iff.
destruct Irb as[I|[E|I]];[tauto|exfalso;apply Dne;rewrite E;exact Arb|tauto]. }
assert(KeepOf:forall q,List.In q rows ->forall c n x,YV q c n ->YA c n x ->memory t x=memory s x)
by(intros q I c n x Seg Cw;exact(Keep c n x(or_intror(ex_intro _ q(conj I Seg)))Cw)).
assert(Oth:forall q,List.In q others ->List.In q rows)by(intros q I;unfold rows;rewrite !List.in_app_iff;tauto).
destruct(TxB(Build_record_table 32 20 24 8)ltac:(cbn;tauto))as(qt & Iqt & ((_ & Sqt) & _ & _)).
assert(Aqt:Yv qt=ow)by(cbn[record_offset]in Sqt;rewrite Co in Sqt;injection Sqt as ->;reflexivity).
exists h,(pre++Ydt dst a::post);split;[exact G|split;[exact T2|]].
split;[rewrite(YagW s t hp owns bs ts arr old others rows bs 80 32 T OB ltac:(lia)Keep);exact Cb|].
split;[rewrite(YagW s t hp owns bs ts arr old others rows ts 72 32 T OT ltac:(lia)Keep);exact Co|].
split;[exact SrcP|split].
{ apply(YUR t _ _(fun v=>YJw s hp others v /\~Src v /\v<>ow)).
- intros v((q & Iq & Aq & Bq & Rq) & NS & NO);split;[|split;[exact NS|exact NO]].
exists q;split;[exact Iq|split;[exact Aq|split;[exact Bq|]]].
exact(Ysd s t hp h q Rq G Dom Byte(KeepOf q(Oth q Iq))).
- rewrite <-Arb;apply(Y59 s t hp rb _ _ Rrb);[rewrite Arb;exact Own|exact Dom|exact(KeepOf rb Irbr)]. }
split.
{ destruct T2 as(_ & _ & _ & _ & _ & _ & _ & _ & Grp2 & _).
rewrite <-Aqt;apply(Yb1P s t h qt Src);[rewrite Aqt;exact Iv| |exact Dom|exact(KeepOf qt(Oth qt Iqt))].
exact(proj1(proj1 Grp2 qt(List.in_or_app _ _ _(or_intror Iqt)))). }
intros r Ir Ar;apply List.in_app_or in Ir;destruct Ir as[Ir|[E|Ir]].
- assert(Io:List.In r old)by(rewrite Eold;apply List.in_or_app;left;exact Ir).
exact(YXY s t hp r(ReadyOld r Io)(Lnk r Io Ar)Dom Byte(KeepOf r ltac:(unfold rows;rewrite !List.in_app_iff;tauto))).
- exfalso;apply Dne;rewrite <-Ar,<-E;reflexivity.
- assert(Io:List.In r old)by(rewrite Eold;apply List.in_or_app;right;right;exact Ir).
exact(YXY s t hp r(ReadyOld r Io)(Lnk r Io Ar)Dom Byte(KeepOf r ltac:(unfold rows;rewrite !List.in_app_iff;tauto))).
Qed.

 






Import QaiB Qr3 Qd0 Qea.

 
Lemma YdAh {F}(s:state 64 F)hp r sources:
Ybb s hp r ->YTl s r sources ->
Y72 s(Yv r)(YfM sources).
Proof.
intros(Base & W & Wide & Rep)Values.
destruct Rep as(_ & _ & _ & _ & _ & pos & next & live & slots & Lay & _).
destruct Lay as(_ & _ & _ & _ & _ & _ & _ & _ & Ns & Count & Ord).
exists pos,(array_order(table_arrays_at r)),(array_nodes(table_arrays_at r));split;[exact Count|split;[exact Ord|split;[exact Ns|]]].
intros j I.
destruct(memory s(Ye8(array_order(table_arrays_at r))j))as[i]eqn:Oi.
destruct(memory s(YbJ(array_nodes(table_arrays_at r))i(n2w 8)))as[v]eqn:Vi.
exists i,v;split;[reflexivity|split;[exact Vi|]].
exact(Values j pos i v Count I Oi Vi).
Qed.

 
End Qatu.

Module Qbpm.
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
Import QdV QaV2 QaNl Qbb QY QT QU QlY QaOF QEb Qqa QQ Qa9 Qac QbW Qmy Qayq Qbf QaG QaR QN Qaq Qar Qatu QaO Qad Qbm QaT QeE Qcd.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.




Theorem YcEr {F}(s t:state 64 F)bs tx msg fence first(owns:word 64->N->Prop)hp0 row name key:
YZ s bs tx msg fence first owns ->List.In row tx_rows ->
mapped s ->Ya s(strlit name)key ->evaluate(YdR(record_offset row)name,s)=(None,t) ->
List.In(record_offset row) [8;24;40;56] -> Yo s hp0 ->YagJ s t tx hp0.
Proof.
intros Tables Member M K Run.
pose proof Tables as(hp & old & fresh & warm & H & Al & Limit & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Block & Tx & Warm & Group & ND & Bound).
destruct(Ybg s tx tx_rows fresh row Tx Member)as(pre & item & post & ListEq & (Slot & _)).
assert(In:List.In item((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite ListEq;apply in_elt).
destruct(YkP s t _ name tx(Yv item)key(proj1 M)TG Slot K Run)
as(en & fin & ret & T & Key & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Ptr:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact H).
destruct(proj1 Group item In)as(Ready & Apart).
assert(Re:Ybb en hp item).
{ pose proof(Yki s en hp hp _ _ Group(N.le_refl _)
(f_equal(@memaddrs 64 F)Entry) (f_equal(@be 64 F)Entry)
(fun r b n a _ _ _=>f_equal(fun st:state 64 F=>memory st a)Entry))as Eg.
exact(proj1(proj1 Eg item In)). }
intros Read Ptr0 off r I SlotR Tr b len a Seg Cell.
pose proof(Yc7 s hp hp0 H Ptr0)as Eq;subst hp0.
destruct(YUJ off I)as(spec & InSpec & Mut & Eq);subst off.
destruct(Ybg s tx tx_rows fresh spec Tx InSpec)as(preR & q & postR & PartsR & (Sq & _)).
assert(Iq:List.In q fresh)by(rewrite PartsR;apply in_elt).
assert(Im:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;exact Iq).
pose proof(proj1(proj1 Group q Im))as Rq.
assert(q=r)by(apply(Ya6 s hp hp q r Rq(proj1 Tr));pose proof(proj2 Sq);congruence).
subst r.
rewrite map_app in ND.
pose proof(proj1(YNg _ _ ND))as Dist.
assert(Ne:Yv item<>Yv q).
{ rewrite map_app in Dist.
refine(Yaqj s tx _ _ Tx(proj2(YNg _ _ Dist))row spec _ _ Member InSpec _ Slot Sq).
intro E;apply Mut;now rewrite <-E. }
pose proof(proj2 Group item q In Im Ne)as Peer.
destruct Rq as(Base & _ & Str & Rep).
destruct(Ycu s hp _ _ _ _ Rep Base Str b len Seg)as(Low & Size & End).
change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry.
exact(YjU en fin hp item key(n2w 1)ret Re Ptr Limit Me T Key V Body b len a Low Size End(proj1(YeZ _ _)Peer b len Seg)Cell).
Qed.

Theorem YdjQ {F}(s t:state 64 F)bs tx msg fence first(owns:word 64->N->Prop)hp0 ret:
YZ s bs tx msg fence first owns ->mapped s ->
evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
Yo s hp0 ->YagJ s t tx hp0.
Proof.
intros G M Run.
pose proof G as(hp & old & fresh & warm & H & Al & Lim & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Block & Tx & Warm & Group & ND & Bounds).
set(row:=YaC).
assert(Member:List.In row(block_rows++[YaC]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybg s bs _ old row Block Member)as(pre & item & post & Parts & (Slot & _)).
assert(In:List.In item((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;left;rewrite Parts;apply in_elt).
destruct(Yoj s t bs(Yv item)ret(proj1 M)BG Slot Run)
as(en & fin & rv & key & Entry & Exit & Input & T & K & V & Body).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Ptr:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact H).
destruct(proj1 Group item In)as(Ready & Apart).
assert(Re:Ybb en hp item).
{ pose proof(Yki s en hp hp _ _ Group(N.le_refl _)
(f_equal(@memaddrs 64 F)Entry) (f_equal(@be 64 F)Entry)
(fun r b n a _ _ _=>f_equal(fun st:state 64 F=>memory st a)Entry))as Eg.
exact(proj1(proj1 Eg item In)). }
intros Ptr0 off r I SlotR Tr b len a Seg Cell.
pose proof(Yc7 s hp hp0 H Ptr0)as Eq;subst hp0.
destruct(YUJ off I)as(spec & InSpec & Mut & Eq);subst off.
destruct(Ybg s tx tx_rows fresh spec Tx InSpec)as(preR & q & postR & PartsR & (Sq & _)).
assert(Iq:List.In q fresh)by(rewrite PartsR;apply in_elt).
assert(Im:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;exact Iq).
pose proof(proj1(proj1 Group q Im))as Rq.
assert(q=r)by(apply(Ya6 s hp hp q r Rq(proj1 Tr));pose proof(proj2 Sq);congruence).
subst r.
rewrite map_app in ND.
pose proof(proj1(YNg _ _ ND))as Dist.
assert(Ne:Yv item<>Yv q).
{ apply(YadE old fresh item q Dist);[rewrite Parts;apply in_elt|exact Iq]. }
pose proof(proj2 Group item q In Im Ne)as Peer.
destruct Rq as(Base & _ & Str & Rep).
destruct(Ycu s hp _ _ _ _ Rep Base Str b len Seg)as(Low & Size & End).
change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry.
exact(YjU en fin hp item key(n2w 1)rv Re Ptr Lim Me T K V Body b len a Low Size End(proj1(YeZ _ _)Peer b len Seg)Cell).
Qed.


Lemma Yb33 {F}(s:state 64 F)tx hp h off r old fresh warm owns:
List.Forall2(YaP s tx)tx_rows fresh ->
YcS s hp owns((old++fresh)++warm) ->
List.In off[16;32;48;64] ->Yj s tx off=Word(Yv r) ->YaM s h r ->
List.In r((old++fresh)++warm).
Proof.
intros Tx G I Slot Tr.
destruct(YUJ off I)as(spec & InSpec & Mut & Eq);subst off.
destruct(Ybg s tx tx_rows fresh spec Tx InSpec)as(pre & q & post & Parts & (Sq & _)).
assert(Im:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Parts;apply in_elt).
assert(q=r)by(apply(Ya6 s hp h q r(proj1(proj1 G q Im))(proj1 Tr));pose proof(proj2 Sq);congruence).
now subst q.
Qed.

 
Lemma YjKS {F}(s u t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:
YagJ s u tx hp ->memaddrs u=memaddrs s ->be u=be s ->
(forall off,List.In off[16;32;48;64] ->Yj u tx off=Yj s tx off) ->
Yak u bs pl rows n bo arr tx log builder msg fence first ->
Yo u stop ->YagJ u t tx stop ->YagJ s t tx hp.
Proof.
intros Past D B Slots(h & old & fresh & warm & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Tx & _ & G & _)Ptr Step off r I Slot Tr b len a Seg Cell.
pose proof(Yc7 u stop h Ptr H)as Eq;subst h.
pose proof(Past off r I Slot Tr)as Keep.
pose proof(Yed s u hp r Tr D B Keep)as Mid.
assert(Su:Yj u tx off=Word(Yv r))by(now rewrite Slots).
pose proof(Yb33 u tx stop hp off r old fresh warm _ Tx G I Su Mid)as Im.
rewrite(Step off r I Su(conj(proj1(proj1 G r Im))(proj2 Mid))b len a Seg Cell).
exact(Keep b len a Seg Cell).
Qed.

Lemma YjKT {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp:
Yak s bs pl rows n bo arr tx log builder msg fence first ->
Yo s hp ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
YagJ s t tx hp.
Proof.
intros(h & old & fresh & warm & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Tx & _ & G & _)Ptr Keep off r I Slot Tr b len a Seg Cell.
pose proof(Yc7 s hp h Ptr H)as Eq;subst h.
pose proof(Yb33 s tx hp hp off r old fresh warm _ Tx G I Slot Tr)as Im.
pose proof(YaoZ s bs pl rows n bo arr tx log builder fence first hp _ r b len G Im Seg)as Low.
destruct(proj1 Tr)as(Base & _ & Str & Rep).
pose proof(Ycu s hp _ _ _ _ Rep Base Str b len Seg)as(_ & _ & End).
unfold YA in Cell;apply Keep;lia.
Qed.
End Qbpm.

Module Qbzj.
Import QaMV.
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
Import Qbpl Qbpm Qtj QaV2 QbM Qas QY Qqa QNA Qp7 QZ QaD Qj8 QQ QtA QlT QN Qaq QfG Qad Qeu Qae.
Import QaA QdL QzN Qar QaG QKl Qbf QaO.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Definition YdZF {F}(s:state 64 F)(bs pl rows n bo arr tx log:word 64)(builder:Qas.builder_region)(msg fence first:word 64)L(r:table_instance):=
(exists hp old fresh warm,Yf5 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm /\
YtL s bs pl rows n bo arr tx log builder msg fence first L /\List.In r(L++(old++fresh)++warm)).
Definition Ydba {F}(s:state 64 F)(bs pl rows n bo arr tx log:word 64)(builder:Qas.builder_region)(msg fence first:word 64)L(a:word 64):=
YA bs 80 a \/YA tx 72 a \/YA msg 176 a \/YA log YH a \/
exists r b len,YdZF s bs pl rows n bo arr tx log builder msg fence first L r /\YV r b len /\YA b len a.
Section StorageFrame.
Context {F:Type}(s t:state 64 F)(bs pl rows n bo arr tx log:word 64)(builder:Qas.builder_region)(msg fence first hp stop:word 64)(L:list table_instance).
Hypothesis H:Yo s hp.
Hypothesis Pt:Yo t stop.
Hypothesis Al:aligned 3 stop.
Hypothesis Span:w2n hp<=w2n stop<=w2n Yy.
Hypothesis Dom:memaddrs t=memaddrs s.
Hypothesis Byt:be t=be s.
Hypothesis Keep:forall a,Ydba s bs pl rows n bo arr tx log builder msg fence first L a ->memory t a=memory s a.
Lemma YhcC r b len a:YdZF s bs pl rows n bo arr tx log builder msg fence first L r ->YV r b len ->YA b len a ->memory t a=memory s a.
Proof. intros R Sg C;apply Keep;right;right;right;right;exists r,b,len;auto. Qed.
Theorem Ylmq:
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
Yak s bs pl rows n bo arr tx log builder msg fence first ->
YtL s bs pl rows n bo arr tx log builder msg fence first L ->
Yak t bs pl rows n bo arr tx log builder msg fence first /\
YtL t bs pl rows n bo arr tx log builder msg fence first L.
Proof.
intros Gbs Gts(hq & old & fresh & warm & Lay)Ext.
pose proof Lay as(Hq & _).
pose proof(Yc7 s hp hq H Hq)as E;subst hq.
destruct(Ext hp old fresh warm Lay)as(Gr & Ne).
assert(Layt:Yf5 t bs pl rows n bo arr tx log builder msg fence first stop old fresh warm).
{ apply(Yqk s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm Lay Pt Al Span Gbs Gts Dom Byt).
intros a[La|[La|[La|(r & b & len & I & Sg & C)]]];[apply Keep;left;exact La|apply Keep;right;left;exact La|apply Keep;right;right;left;exact La|].
apply(YhcC r b len a);[exists hp,old,fresh,warm;split;[exact Lay|split;[exact Ext|apply in_or_app;right;exact I]]|exact Sg|exact C]. }
split;[exists stop,old,fresh,warm;exact Layt|].
assert(Gt:YcS t stop(YR bs pl rows n bo arr tx log builder fence first)(L++(old++fresh)++warm)).
{ apply(Yki s t hp stop _ _ Gr(proj1 Span)Dom Byt).
intros r b len x I Seg Cell;apply(YhcC r b len x);[exists hp,old,fresh,warm;split;[exact Lay|split;[exact Ext|exact I]]|exact Seg|exact Cell]. }
intros hq o2 f2 w2 Lay2.
pose proof Layt as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bl & Tl & Wl & _).
pose proof Lay2 as(Hq2 & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bo & To & Wo & Gr2 & _).
pose proof(Yc7 t stop hq Pt Hq2)as Eq;subst hq.
assert(RdA:forall x,List.In x((old++fresh)++warm) ->Ybb t stop x)by(intros x I;exact(proj1(proj1 Gt x(in_or_app _ _ _(or_intror I))))).
assert(RdB:forall x,List.In x((o2++f2)++w2) ->Ybb t stop x)by(intros x I;exact(proj1(proj1 Gr2 x I))).
assert(Eo:o2=old)by(apply(Yxw t bs _ stop stop o2 old Bo Bl);intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;left;exact I).
assert(Ef:f2=fresh)by(apply(Yxw t tx _ stop stop f2 fresh To Tl);intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;right;exact I).
assert(Ew:w2=warm)by(apply(Yxw t msg _ stop stop w2 warm Wo Wl);intros x I;[apply RdB|apply RdA];apply in_or_app;right;exact I).
subst o2 f2 w2;exact(conj Gt Ne).
Qed.
End StorageFrame.

Definition YaEz:=[strlit "bs";strlit "ts";strlit "bal_accounts";Yae true;
Yae false;journal_key;strlit "journal";strlit "journal_cap"].

 
Theorem YlnO {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo L hp top:
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>Ybs x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
mapped s ->G s ->R s ->w2n log+YH<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
Yo s hp ->Yo t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->
(forall k,List.In k YaEz ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n log<=w2n a ->w2n a+8<=w2n fence ->memory t a=memory s a) ->
(forall a,YgB pl bo a ->memory t a=memory s a) ->
(forall a,Ydba s bs pl rows n bo arr tx log builder msg fence first L a ->memory t a=memory s a) ->
((forall a,YaGP head bs pl bo a ->w2n a+16<=w2n pl ->memory t a=memory s a) ->G t) /\R t.
Proof.
intros builder G R M(Pair & (Warm & Fields) & Early)Rows After O BA Low Ptr Pt Al Span Names D B Slab Initial Keep.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & RM & _ & Ext & _) & _).
pose proof RM as(h & old & fresh & warm & Lay).
pose proof(Yc7 s hp h Ptr(proj1 Lay))as E;subst h.
pose proof Lay as(H & A & Max & BT & TF & FM & MF & FH & _ & _ & _ & Tx & _ & Group & _).
assert(BG:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))by(apply Names;now left).
assert(TG:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))by(apply Names;right;now left).
split.
- intros LowKeep;split.
+ refine(YbUk s t bs pl rows n bo arr tx log buf cell dir msg fence first floor _ hp top old fresh warm
M Pair Lay Pt Al Span BG TG _ _ D B Low ltac:(lia)ltac:(lia)Slab _).
* apply Names;cbn;tauto.
* intros[];apply Names;cbn;tauto.
* intros a[C|[C|[C|(r & b & len & I & S & C)]]];apply Keep;[now left|right;now left|right;right;now left|].
right;right;right;right;exists r,b,len;split;[|auto].
exists hp,old,fresh,warm;exact(conj Lay(conj Ext(in_or_app _ _ _(or_intror I)))).
+ pose proof(w2n_lt hp);split.
* split.
-- apply(YqU s t msg ltac:(lia));[intros a C;apply Keep;right;right;now left|exact Warm].
-- apply(Yhg s t tx Fields);intros spec I;pose proof(YBv spec I).
unfold Yj;apply Keep;right;left;unfold YA;rewrite Yq by lia;lia.
* intros a E;rewrite <-(Early a E).
destruct E as[Old|New];[exact(Initial a Old)|exact(LowKeep a(or_intror New)(proj1 New))].
- destruct(Ylmq s t bs pl rows n bo arr tx log builder msg fence first hp top L Ptr Pt Al
Span D B Keep BG TG RM Ext)as((ht & old' & fresh' & warm' & New) & Et).
pose proof(Yc7 t top ht Pt(proj1 New))as E;subst ht.
refine(YakP s t bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo hp top old fresh warm old' fresh' warm' L
Rows Lay New(proj1 Span)After D B _ _ _ Et _ _).
+ intros k I;apply Names;cbn in I|-*;tauto.
+ intros a C;apply Keep;right;now left.
+ intros a C;apply Keep;right;right;right;now left.
+ intros off r I Slot Tr b len a Seg C.
pose proof(Yb33 s tx hp hp off r old fresh warm _ Tx Group I Slot Tr)as InR.
apply Keep;right;right;right;right;exists r,b,len;split;[|auto].
exists hp,old,fresh,warm;exact(conj Lay(conj Ext(in_or_app _ _ _(or_intror InR)))).
+ intros r I b len a Seg C;apply Keep;right;right;right;right;exists r,b,len;split;[|auto].
exists hp,old,fresh,warm;exact(conj Lay(conj Ext(in_or_app _ _ _(or_introl I)))).
Qed.
End Qbzj.

Module Qbwo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import Parameters.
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
Import finite_map alist.
Import extra.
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
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QCL QlZ.
Import QN QQ Qa3 QJ Qao QU QaG QrK Qge QyX QaD Qae Qat Qee Qbc Qa0 Qik Qdl QbD Qbe Qag QCQ Qie Qi8 QjK Qd9 Qro QdP Qcw QxD QZ Qkp.
Import alignment.

Import QdL QbY QnW Qff QaL Qee Qan.
Import Qqa QeN QhY Qmt Qla Qav Qak QhF Qbc Qbe.
Import QCL QJL Qbb QzQ.
Import QAK QFB QEK Qy3 Qpg Qcj QbA QaA Qap QkV Qax Qbt QGT QxC QN FirstDirectRows Qgr QaT QaO Qas Qa6 Qby QaD.
Open Scope N_scope.
Import QHK QA6 QD8 QIX QDy QzQ Qav QgW Qsz QrC Qbc QxD QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd Qcr QlZ QZ Qas Qgr.
Import QLV QG5 QLn Qa3 QaC QFG Qdf QIv QIc QIT Qab QGZ Qu7.
Import QCQ Qac.
Import QaA QbC Qb5 Qbn.
Import QaR QbW.

Import QH4 Qbs Qgt.
Import Qie QD5 QGf QCw QeH Qba Qah QzJ QLc QuG QaB QBY.
Import QLk.
Import QxW QFy QwO.
Import QLJ QEF.
Import QMV.
Import Qa9 QaI Qjc.
Import QEb.
Import QJB QDl QFW Qoi.


Import QLb QMO Qbm.
Import QNh.
Import QNz QJ7 QHP.
Import QGG Qx2 QF7.
Import QMm QNU.
Import QFN QNc Qli.
Import QLt Qge QnS.
Import QNd QNV QG4 QrK Qag.
Import QNl QkQ QnD Qjo QaL.
Import QOB QN2 QNN QNE Qr3.
Import QdR QaO Qco QaT Qsj.
Import QOD QzN QJl QqH.
Import QOQ QBf QCH QBQ QOZ Qi8 QxC QL3.
Import QNi QagW QafN Qv2 QNA QKl Qar Qaq QdL Qbf Qmy Qcd QeE Qim Qqa QaG Qj8 QaD QQ Ql2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Import Parameters.
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw QnV HandlerFam3 QpI Qrt Qah Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qcw Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qln Qbnc Qbeq Qd1 Qbe QeL QOL Qbv QaV QQ QbU Qj8 QaD Qbo Qae Q4s Qaf ProtectedGlobal Qqa.
Import Qadw Qbpg FirstDirectRows Qc5 QQm QG7.
Import Qv2 QNA QafN Qaa QeV.
Local Opaque Yi guestAst evaluate.
Definition gallow(l:list string.string):=fun g=>existsb(fun h=>bool_decide(g=h))(List.map strlit l).




Local Opaque arithmetic_reader arithmetic_read_only YeM Ym9.
 
Definition within {F}(p:prog 64)(e:state 64 F)(Q:funname ->state 64 F ->prog 64 ->state 64 F ->Prop):=
forall s0 site0 g a0 p0 ls0 rt0,reached p e site0 s0 ->YJ site0 g a0 ->QJ.entry_call s0 g a0 p0 ls0 rt0 ->Q g s0 p0(set_locals ls0(dec_clock s0)).


Section GetAccount.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>Yrm x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YH<=w2n tx.
 


 


 


Theorem reader_invocation root(start:state 64 F)site f args:mapped start ->arithmetic_reader 8 f=true ->YcC root start P site f args.
Proof.
intros Ms Hf s p ls rt r t At Live En Run Fin.
pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(reader_entry s t f args p ls rt r(proj1 M)Hf En Run)as(Mz & Gz & Dz & Bz & _).
apply(YjvE bs pl rows n bo arr tx floor log kbuf address builder msg fence first Before After s t);[|exact Dz|exact Bz|exact Live].
unfold Yx;rewrite Mz,Gz;reflexivity.
Qed.


 


Ltac gpick Ag:=unfold gallow in Ag;simpl in Ag;
repeat(apply orb_true_iff in Ag as[Ag|Ag];[apply bool_decide_spec in Ag;subst|]);try(apply bool_decide_spec in Ag;subst);try discriminate Ag.


 










 


End GetAccount.
End Qbwo.

Module Qbzk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import Parameters.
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
Import finite_map alist.
Import extra.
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
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QCL QlZ.
Import QN QQ Qa3 QJ Qao QU QaG QrK Qge QyX QaD Qae Qat Qee Qbc Qa0 Qik Qdl QbD Qbe Qag QCQ Qie Qi8 QjK Qd9 Qro QdP Qcw QxD QZ Qkp.
Import alignment.

Import QdL QbY QnW Qff QaL Qee Qan.
Import Qqa QeN QhY Qmt Qla Qav Qak QhF Qbc Qbe.
Import QCL QJL Qbb QzQ.
Import QAK QFB QEK Qy3 Qpg Qcj QbA QaA Qap QkV Qax Qbt QGT QxC QN FirstDirectRows Qgr QaT QaO Qas Qa6 Qby QaD.
Open Scope N_scope.
Import QHK QA6 QD8 QIX QDy QzQ Qav QgW Qsz QrC Qbc QxD QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd Qcr QlZ QZ Qas Qgr.
Import QLV QG5 QLn Qa3 QaC QFG Qdf QIv QIc QIT Qab QGZ Qu7.
Import QCQ Qac.
Import QaA QbC Qb5 Qbn.
Import QaR QbW.

Import QH4 Qbs Qgt.
Import Qie QD5 QGf QCw QeH Qba Qah QzJ QLc QuG QaB QBY.
Import QLk.
Import QxW QFy QwO.
Import QLJ QEF.
Import QMV.
Import Qa9 QaI Qjc.
Import QEb.
Import QJB QDl QFW Qoi.


Import QLb QMO Qbm.
Import QNh.
Import QNz QJ7 QHP.
Import QGG Qx2 QF7.
Import QMm QNU.
Import QFN QNc Qli.
Import QLt Qge QnS.
Import QNd QNV QG4 QrK Qag.
Import QNl QkQ QnD Qjo QaL.
Import QOB QN2 QNN QNE Qr3.
Import QdR QaO Qco QaT Qsj.
Import QOD QzN QJl QqH.
Import QOQ QBf QCH QBQ QOZ Qi8 QxC QL3.
Import QNi QagW QafN Qv2 QNA QKl Qar Qaq QdL Qbf Qmy Qcd QeE Qim Qqa QaG Qj8 QaD QQ Ql2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Import Parameters.
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw QnV HandlerFam3 QpI Qrt Qah Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qcw Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qln Qbnc Qbeq Qd1 Qbe QeL QOL Qbv QaV QQ QbU Qj8 QaD Qbo Qae Q4s Qaf ProtectedGlobal Qqa.
Import FirstDirectRows Qc5 QQm QG7.
Import Qv2 QNA QafN Qaa QeV.
Import Qbwo Qadw Qbpg.
Local Opaque Yi guestAst evaluate.
Section SetCode.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>Yrm x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Hypothesis Tx:88<=w2n tx.
Hypothesis Low:88<=w2n log.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YH<=w2n tx.
 


 
Definition copy_entry(e:state 64 F):=exists dst size,Ya e(strlit "dst")dst /\Ya e(strlit "n")(n2w size) /\
size+32<dimword 64 /\w2n dst+size<=dimword 64 /\
forall a,Yazn e bs pl rows n bo arr tx log builder msg fence first kbuf a ->w2n a+8<=w2n dst \/w2n dst+size<=w2n a.
 


 


End SetCode.
End Qbzk.

Module Qb2X.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import Parameters.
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
Import finite_map alist.
Import extra.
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
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QCL QlZ.
Import QN QQ Qa3 QJ Qao QU QaG QrK Qge QyX QaD Qae Qat Qee Qbc Qa0 Qik Qdl QbD Qbe Qag QCQ Qie Qi8 QjK Qd9 Qro QdP Qcw QxD QZ Qkp.
Import alignment.

Import QdL QbY QnW Qff QaL Qee Qan.
Import Qqa QeN QhY Qmt Qla Qav Qak QhF Qbc Qbe.
Import QCL QJL Qbb QzQ.
Import QAK QFB QEK Qy3 Qpg Qcj QbA QaA Qap QkV Qax Qbt QGT QxC QN FirstDirectRows Qgr QaT QaO Qas Qa6 Qby QaD.
Open Scope N_scope.
Import QHK QA6 QD8 QIX QDy QzQ Qav QgW Qsz QrC Qbc QxD QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd Qcr QlZ QZ Qas Qgr.
Import QLV QG5 QLn Qa3 QaC QFG Qdf QIv QIc QIT Qab QGZ Qu7.
Import QCQ Qac.
Import QaA QbC Qb5 Qbn.
Import QaR QbW.

Import QH4 Qbs Qgt.
Import Qie QD5 QGf QCw QeH Qba Qah QzJ QLc QuG QaB QBY.
Import QLk.
Import QxW QFy QwO.
Import QLJ QEF.
Import QMV.
Import Qa9 QaI Qjc.
Import QEb.
Import QJB QDl QFW Qoi.


Import QLb QMO Qbm.
Import QNh.
Import QNz QJ7 QHP.
Import QGG Qx2 QF7.
Import QMm QNU.
Import QFN QNc Qli.
Import QLt Qge QnS.
Import QNd QNV QG4 QrK Qag.
Import QNl QkQ QnD Qjo QaL.
Import QOB QN2 QNN QNE Qr3.
Import QdR QaO Qco QaT Qsj.
Import QOD QzN QJl QqH.
Import QOQ QBf QCH QBQ QOZ Qi8 QxC QL3.
Import QNi QagW QafN Qv2 QNA QKl Qar Qaq QdL Qbf Qmy Qcd QeE Qim Qqa QaG Qj8 QaD QQ Ql2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Import Parameters.
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw QnV HandlerFam3 QpI Qrt Qah Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qcw Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qln Qbnc Qbeq Qbe QeL QOL Qbv QaV QQ QbU Qj8 QaD Qbo Q4s Qaf ProtectedGlobal Qqa.
Import FirstDirectRows Qc5 QQm QG7.
Import Qv2 QNA QafN Qaa.
Import Qbpg.
Import Qbwo Qbzk Qadw Qrt Qmw Qd1 Qkp QbV0 QaI7 QpH Qae Qro QCx Qbr Qav QeV.
Local Opaque Yi guestAst evaluate.


Local Opaque arithmetic_reader arithmetic_read_only YeM Ym9.
Section Destroy.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>Yrm x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Hypothesis Tx:88<=w2n tx.
Hypothesis Low:88<=w2n log.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YH<=w2n tx.
 


End Destroy.
End Qb2X.

Module Qb9B.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import Parameters.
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
Import finite_map alist.
Import extra.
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
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QCL QlZ.
Import QN QQ Qa3 QJ Qao QU QaG QrK Qge QyX QaD Qae Qat Qee Qbc Qa0 Qik Qdl QbD Qbe Qag QCQ Qie Qi8 QjK Qd9 Qro QdP Qcw QxD QZ Qkp.
Import alignment.

Import QdL QbY QnW Qff QaL Qee Qan.
Import Qqa QeN QhY Qmt Qla Qav Qak QhF Qbc Qbe.
Import QCL QJL Qbb QzQ.
Import QAK QFB QEK Qy3 Qpg Qcj QbA QaA Qap QkV Qax Qbt QGT QxC QN FirstDirectRows Qgr QaT QaO Qas Qa6 Qby QaD.
Open Scope N_scope.
Import QHK QA6 QD8 QIX QDy QzQ Qav QgW Qsz QrC Qbc QxD QsA.
Import QAK Qpg FirstDirectRows Qtd Qcr QlZ QZ Qas Qgr.
Import QLV QG5 QLn Qj8 QCH Qi8 QxC Qa3 QaC QFG Qdf QIv QIc QIT Qim Qab QGZ Qu7 Qr3.
Import Qac.
Import QdL Qar QaA QbC Qb5 Qbn Qbf.
Import QaR QbW Qcd.
Import QKl.
Import QH4 Qbs Qgt QaG.
Import Qie QD5 QGf QCw Qge QeH Qba Qah QzJ QLc QuG QQ QaB QBY.
Import QLk.
Import QxW QFy QwO Ql2 Qaq.
Import QLJ QEF.

Import QaT Qa9 QaI QeE Qjc QrK.
Import QEb QzN QqH QJl Qjo QaL.
Import QJB QDl QFW Qoi QnS.
Import QkQ QnD.
Import QNl.
Import QLb QMO Qbm.
Import QNh.
Import QNz QJ7 QL3 QHP.
Import QNE QGG Qx2 QF7 QBQ QBf.
Import QNN QMm QNU.
Import QN2 QFN QNc Qli.
Import QLt.
Import QNi QNd QNV QG4 Qt5 QMV QCQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Import Parameters.
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw QnV HandlerFam3 QpI Qrt Qah Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qcw Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qln Qbnc QG7 Qbeq Qd1 Qbe QeL QOL Qbv QaV QQ QbU Qj8 QaD Qbo Qae Q4s Qaf ProtectedGlobal Qqa.
Import QbCO Qbwo Qbzk Qadw Qb2X QQm Qc5 QeV.
Import QagW QafN QNA Qv2 Qbpg QaHq.
Local Opaque Yi guestAst evaluate.


Local Opaque arithmetic_reader arithmetic_read_only YeM Ym9.
Section DestroyStorage.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>Yrm x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Hypothesis Tx:88<=w2n tx.
Hypothesis Low:88<=w2n log.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YH<=w2n tx.
 






 


 


 


End DestroyStorage.
End Qb9B.

Module Qb9C.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import Parameters.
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
Import finite_map alist.
Import extra.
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
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QCL QlZ.
Import QN QQ Qa3 QJ Qao QU QaG QrK Qge QyX QaD Qae Qat Qee Qbc Qa0 Qik Qdl QbD Qbe Qag QCQ Qie Qi8 QjK Qd9 Qro QdP Qcw QxD QZ Qkp.
Import alignment.

Import QdL QbY QnW Qff QaL Qee Qan.
Import Qqa QeN QhY Qmt Qla Qav Qak QhF Qbc Qbe.
Import QCL QJL Qbb QzQ.
Import QAK QFB QEK Qy3 Qpg Qcj QbA QaA Qap QkV Qax Qbt QGT QxC QN FirstDirectRows Qgr QaT QaO Qas Qa6 Qby QaD.
Open Scope N_scope.
Import QHK QA6 QD8 QIX QDy QzQ Qav QgW Qsz QrC Qbc QxD QsA.
Import QAK Qpg FirstDirectRows Qtd Qcr QlZ QZ Qas Qgr.
Import QLV QG5 QLn Qj8 QCH Qi8 QxC Qa3 QaC QFG Qdf QIv QIc QIT Qim Qab QGZ Qu7 Qr3.
Import Qac.
Import QdL Qar QaA QbC Qb5 Qbn Qbf.
Import QaR QbW Qcd.
Import QKl.
Import QH4 Qbs Qgt QaG.
Import Qie QD5 QGf QCw Qge QeH Qba Qah QzJ QLc QuG QQ QaB QBY.
Import QLk.
Import QxW QFy QwO Ql2 Qaq.
Import QLJ QEF.

Import QaT Qa9 QaI QeE Qjc QrK.
Import QEb QzN QqH QJl Qjo QaL.
Import QJB QDl QFW Qoi QnS.
Import QkQ QnD.
Import QNl.
Import QLb QMO Qbm.
Import QNh.
Import QNz QJ7 QL3 QHP.
Import QNE QGG Qx2 QF7 QBQ QBf.
Import QNN QMm QNU.
Import QN2 QFN QNc Qli.
Import QLt.
Import QNi QNd QNV QG4 Qt5 QMV QCQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Import Parameters.
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw QnV HandlerFam3 QpI Qrt Qah Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qcw Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qln Qbnc QG7 Qbeq Qd1 Qbe QeL QOL Qbv QaV QQ QbU Qj8 QaD Qbo Qae Q4s Qaf ProtectedGlobal Qqa.
Import Qblp Qb9B QbCO Qbwo Qbzk Qadw Qb2X QQm Qc5 QeV.
Import QagW QafN QNA Qv2 Qbpg QaHq.
Local Opaque Yi guestAst evaluate.
Local Opaque arithmetic_reader arithmetic_read_only YeM Ym9.
Section DestroyStorage3.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>Yrm x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Hypothesis Tx:88<=w2n tx.
Hypothesis Low:88<=w2n log.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YH<=w2n tx.
 
Definition Yjj3(e:state 64 F):=exists addr,Ya e(strlit "t")address /\Ya e(strlit "key")addr /\
(forall hp outer rws,Ym1 e tx hp log kbuf outer rws ->
w2n tx+72<=w2n(Yv outer) /\YzD(Yh guestFn_jdel)e log).








End DestroyStorage3.
End Qb9C.

Module Qbwp.
Import Base.
Import words alignment.
Import panSem.
Import QdL QaA Qbn Qaz Qli QXX Qa4 Qad Qar.
Open Scope N_scope.

Theorem Ye2H {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm r:
Yf5 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
List.In r((old++fresh)++warm) ->Yas r<=64 ->
let a:=table_arrays_at r in
Yoi(Yv r)hp(array_keys a)(array_nodes a)(array_order a)
(YcT a)(table_stride r)(YE bs)(Yas r).
Proof.
intros(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Group & _ & Bounds)Member Width.
assert(Buf:YR bs pl rows n bo arr tx log builder fence first(YE bs)64).
{ left;left;unfold Ybp;right;right;right;left;left;left;split;reflexivity. }
apply(YazE hp r(YE bs)8).
- apply aligned_align.
- exact Width.
- exact(proj2(proj2(Bounds _ _ Buf))).
- intros b len c k(-> & ->)Seg;exact(proj2(proj1 Group r Member)_ _ c k Buf Seg).
Qed.
End Qbwp.

Module QbXz.
Import Base.
Import words.
Import panSem.
Import QNA QEb QzN QaG QdL QaA Qaq Qar Qad Qbn Qaz Qu7 Qx2 Qcd QY QaI Qc9.
Open Scope N_scope.

Theorem YgXX {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first kbuf a:
let buf:=YE bs in
Yak s bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n log ->w2n log<=w2n tx ->
Yazn s bs pl rows n bo arr tx log builder msg fence first kbuf a ->
w2n a+8<=w2n buf \/w2n buf+64<=w2n a.
Proof.
intros buf(hp & old & fresh & warm & Layout)BsBuf Log Tx Fp.
change(Yf5 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm)in Layout.
pose proof Layout as(H & _ & _ & _ & TxEnd & Fence & _ & _ & _ & _ & _ & _ & _ & Group & _).
assert(Buf:YR bs pl rows n bo arr tx log builder fence first buf 64).
{ left;left;unfold Ybp;right;right;right;left;left;left;split;reflexivity. }
destruct Fp as[B|[T|[M|[J|(r & b & len & Row & Seg & Cell)]]]];unfold YA in *;try lia.
assert(Away:YS buf 64 b len);[|unfold YS in Away;lia].
destruct Row as[(h & os & fs & ws & L & Lay & Ext & I)|[(h & off & Ptr & O & Field & Trunc)|(h & outer & peers & Dir & InRow)]].
- destruct(Ext h os fs ws Lay)as(G & _);exact(proj2(proj1 G r I)buf 64 b len Buf Seg).
- unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
pose proof(Y1D s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm off r Layout O Field Trunc)as I.
exact(proj2(proj1 Group r I)buf 64 b len Buf Seg).
- destruct Dir as(_ & _ & _ & _ & _ & _ & _ & _ & (Outer & Bound & Rows & _) & _).
assert(Head:w2n log<=w2n(Yv r) /\YaM s h r).
{ destruct InRow as[->|I];[split;[lia|exact Outer]|destruct(Rows r I)as(R & _ & B & _);split;[lia|exact R]]. }
destruct Head as(B & ((_ & _ & _ & _ & _ & _ & _ & _ & pos & z & ls & free & Lay & _) & _)).
destruct Lay as((K & Nend & Oend) & Key & KeyEnd & _).
left;destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
Qed.

Import string.
Import mlstring.
Import Qbzk QU QT.




Import finite_map.
Import panProps.
Import Ast.
Import QN QaD Qv2 Qdl Qae QQ.
End QbXz.

Module Qcsv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import Parameters.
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
Import finite_map alist.
Import extra.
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
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QCL QlZ.
Import QN QQ Qa3 QJ Qao QU QaG QrK Qge QyX QaD Qae Qat Qee Qbc Qa0 Qik Qdl QbD Qbe Qag QCQ Qie Qi8 QjK Qd9 Qro QdP Qcw QxD QZ Qkp.
Import alignment.

Import QdL QbY QnW Qff QaL Qee Qan.
Import Qqa QeN QhY Qmt Qla Qav Qak QhF Qbc Qbe.
Import QCL QJL Qbb QzQ.
Import QAK QFB QEK Qy3 Qpg Qcj QbA QaA Qap QkV Qax Qbt QGT QxC QN FirstDirectRows Qgr QaT QaO Qas Qa6 Qby QaD.
Open Scope N_scope.
Import QHK QA6 QD8 QIX QDy QzQ Qav QgW Qsz QrC Qbc QxD QsA.
Import QAK Qpg FirstDirectRows Qtd Qcr QlZ QZ Qas Qgr.
Import QLV QG5 QLn Qj8 QCH Qi8 QxC Qa3 QaC QFG Qdf QIv QIc QIT Qim Qab QGZ Qu7 Qr3.
Import Qac.
Import QdL Qar QaA QbC Qb5 Qbn Qbf.
Import QaR QbW Qcd.
Import QKl.
Import QH4 Qbs Qgt QaG.
Import Qie QD5 QGf QCw Qge QeH Qba Qah QzJ QLc QuG QQ QaB QBY.
Import QLk.
Import QxW QFy QwO Ql2 Qaq.
Import QLJ QEF.

Import QaT Qa9 QaI QeE Qjc QrK.
Import QEb QzN QqH QJl Qjo QaL.
Import QJB QDl QFW Qoi QnS.
Import QkQ QnD.
Import QNl.
Import QLb QMO Qbm.
Import QNh.
Import QNz QJ7 QL3 QHP.
Import QNE QGG Qx2 QF7 QBQ QBf.
Import QNN QMm QNU.
Import QN2 QFN QNc Qli.
Import QLt.
Import QNi QNd QNV QG4 Qt5 QMV QCQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Import Parameters.
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw QnV HandlerFam3 QpI Qrt Qah Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qcw Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qln Qbnc QG7 Qbeq Qd1 Qbe QeL QOL Qbv QaV QQ QbU Qj8 QaD Qbo Qae Q4s Qaf ProtectedGlobal Qqa.
Import Qb9C Qbwp QbXz Qblp Qb9B QbCO Qbwo Qbzk Qadw Qb2X QQm Qc5 QeV.
Import QagW QafN QNA Qv2 Qbpg QaHq.
Local Opaque Yi guestAst evaluate.




Local Opaque arithmetic_reader arithmetic_read_only YeM Ym9.
 


 


Section DestroyStorage4.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>Yrm x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Hypothesis Tx:88<=w2n tx.
Hypothesis Low:88<=w2n log.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YH<=w2n tx.
Hypothesis SkLo:w2n bs+80<=w2n(YE bs).
Hypothesis SkHi:w2n(YE bs)+64<=w2n log.
 




 






End DestroyStorage4.
End Qcsv.

Module QcFx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import Parameters.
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
Import finite_map alist.
Import extra.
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
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QCL QlZ.
Import QN QQ Qa3 QJ Qao QU QaG QrK Qge QyX QaD Qae Qat Qee Qbc Qa0 Qik Qdl QbD Qbe Qag QCQ Qie Qi8 QjK Qd9 Qro QdP Qcw QxD QZ Qkp.
Import alignment.

Import QdL QbY QnW Qff QaL Qee Qan.
Import Qqa QeN QhY Qmt Qla Qav Qak QhF Qbc Qbe.
Import QCL QJL Qbb QzQ.
Import QAK QFB QEK Qy3 Qpg Qcj QbA QaA Qap QkV Qax Qbt QGT QxC QN FirstDirectRows Qgr QaT QaO Qas Qa6 Qby QaD.
Open Scope N_scope.
Import QHK QA6 QD8 QIX QDy QzQ Qav QgW Qsz QrC Qbc QxD QsA.
Import QAK Qpg FirstDirectRows Qtd Qcr QlZ QZ Qas Qgr.
Import QLV QG5 QLn Qj8 QCH Qi8 QxC Qa3 QaC QFG Qdf QIv QIc QIT Qim Qab QGZ Qu7 Qr3.
Import Qac.
Import QdL Qar QaA QbC Qb5 Qbn Qbf.
Import QaR QbW Qcd.
Import QKl.
Import QH4 Qbs Qgt QaG.
Import Qie QD5 QGf QCw Qge QeH Qba Qah QzJ QLc QuG QQ QaB QBY.
Import QLk.
Import QxW QFy QwO Ql2 Qaq.
Import QLJ QEF.

Import QaT Qa9 QaI QeE Qjc QrK.
Import QEb QzN QqH QJl Qjo QaL.
Import QJB QDl QFW Qoi QnS.
Import QkQ QnD.
Import QNl.
Import QLb QMO Qbm.
Import QNh.
Import QNz QJ7 QL3 QHP.
Import QNE QGG Qx2 QF7 QBQ QBf.
Import QNN QMm QNU.
Import QN2 QFN QNc Qli.
Import QLt.
Import QNi QNd QNV QG4 Qt5 QMV QCQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Import Parameters.
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw QnV HandlerFam3 QpI Qrt Qah Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qcw Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qln Qbnc QG7 Qbeq Qd1 Qbe QeL QOL Qbv QaV QQ QbU Qj8 QaD Qbo Qae Q4s Qaf ProtectedGlobal Qqa.
Import Qb9C Qbwp Qblp Qb9B QbCO Qbwo Qbzk Qadw Qb2X QQm Qc5 QeV.
Import QagW QafN QNA Qv2 Qbpg QaHq.
Import Qcsv QbXn QbXz.
Local Opaque Yi guestAst evaluate.


Local Opaque arithmetic_reader arithmetic_read_only YeM Ym9.
Lemma marks_frame {F}(x y:state 64 F)tx:memory y=memory x ->globals y=globals x ->memaddrs y=memaddrs x ->be y=be x ->Ycsm x tx ->Ycsm y tx.
Proof.
intros Mm Gg Dd Bb Mr h H;unfold Yo in H;rewrite Gg in H;destruct(Mr h H)as(r & S & Tr);exists r;split.
- unfold Yj in *;rewrite Mm;exact S.
- exact(Yhs x y h r Mm Dd Bb Tr).
Qed.
 


 


 


Section MarksPaths.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
Let P2:=fun x:state 64 F=>Yrm x bs pl rows n bo arr tx floor log kbuf address builder msg fence first /\Ycsm x tx.
Hypothesis Tx:88<=w2n tx.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YH<=w2n tx.
Hypothesis SkLo:w2n bs+80<=w2n(YE bs).
Hypothesis SkHi:w2n(YE bs)+64<=w2n log.


 




End MarksPaths.
End QcFx.

Module Qa21.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import Parameters.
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
Import finite_map alist.
Import extra.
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
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QCL QlZ.
Import QN QQ Qa3 QJ Qao QU QaG QrK Qge QyX QaD Qae Qat Qee Qbc Qa0 Qik Qdl QbD Qbe Qag QCQ Qie Qi8 QjK Qd9 Qro QdP Qcw QxD QZ Qkp.
Import alignment.

Import QdL QbY QnW Qff QaL Qee Qan.
Import Qqa QeN QhY Qmt Qla Qav Qak QhF Qbc Qbe.
Import QCL QJL Qbb QzQ.
Import QAK QFB QEK Qy3 Qpg Qcj QbA QaA Qap QkV Qax Qbt QGT QxC QN FirstDirectRows Qgr QaT QaO Qas Qa6 Qby QaD.
Open Scope N_scope.
Import QHK QA6 QD8 QIX QDy QzQ Qav QgW Qsz QrC Qbc QxD QsA.
Import QAK Qpg FirstDirectRows Qtd Qcr QlZ QZ Qas Qgr.
Import QLV QG5 QLn Qj8 QCH Qi8 QxC Qa3 QaC QFG Qdf QIv QIc QIT Qim Qab QGZ Qu7 Qr3.
Import Qac.
Import QdL Qar QaA QbC Qb5 Qbn Qbf.
Import QaR QbW Qcd.
Import QKl.
Import QH4 Qbs Qgt QaG.
Import Qie QD5 QGf QCw Qge QeH Qba Qah QzJ QLc QuG QQ QaB QBY.
Import QLk.
Import QxW QFy QwO Ql2 Qaq.
Import QLJ QEF.

Import QaT Qa9 QaI QeE Qjc QrK.
Import QEb QzN QqH QJl Qjo QaL.
Import QJB QDl QFW Qoi QnS.
Import QkQ QnD.
Import QNl.
Import QLb QMO Qbm.
Import QNh.
Import QNz QJ7 QL3 QHP.
Import QNE QGG Qx2 QF7 QBQ QBf.
Import QNN QMm QNU.
Import QN2 QFN QNc Qli.
Import QLt.
Import QNi QNd QNV QG4 Qt5 QMV QCQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Import Parameters.
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw QnV HandlerFam3 QpI Qrt Qah Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qcw Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qln Qbnc QG7 Qbeq Qd1 Qbe QeL Qbv QaV QQ QbU Qj8 QaD Qbo Qae Q4s Qaf ProtectedGlobal Qqa.
Import Qb9C Qbwp Qblp Qb9B QbCO Qbwo Qbzk Qadw Qb2X QQm Qc5 QeV.
Import QagW QafN QNA Qv2 Qbpg QaHq.
Import Qcsv.
Import QcFx QbXn QbXz QOL Qaff QaB QgM Qah QlG.
Local Opaque Yi guestAst evaluate.


Definition YdxT:prog 64:=panLang.Call(Some(None,None))(strlit "htab_set")
[panLang.Load One(Op asm.Add[Var Global(strlit "ts");Const(n2w 24)]);Var Local(strlit "k");Const(n2w 1)].


Definition YaOj:=gallow["node_new_branch";"scratch_alloc";"node_new_leaf";"compact_to_nibbles";"node_new_hashed";"node_new_ext";"_resolve_step";"_decode_step";
"_rlp_validate_items_body";"rlp_validate_items";"rlp_item_header";"_decode_witness_node_body";"rlp_item_total_unchecked";"rlp_list_to_slices";"scratch_release";
"_decode_witness_node_mpt";"scratch_mark";"rlp_item_total";"htab_grow";"rlp_list_count";"rlp_read_length";"keccak_f1600";"_decode_witness_node";"mpt_fail";
"nodedb_lookup";"decode_account_from_leaf";"ws_account_leaf";"ws_get_account_optional";"decode_witness_to_mpt";"trap_with";"keccak_absorb_block";"memzero";
"trie_walk";"key_to_nibbles";"rlp_fail";"rlp_item";"bswap64";"htab_new_node";"memcpy";"htab_new_internal";"htab_first_diff";"htab_new_leaf";"htab_find_leaf";
"htab_get";"u256_from_be";"rlp_decode_fully";"heap_release";"trie_lookup";"keccak256";"alloc";"heap_mark";"ws_storage_trie";"memeq";"ws_storage_root_of";
"ws_get_storage";"record_pre_state_read";"stor_lookup";"htab_set";"sk_make";"get_storage"].
Local Transparent Ym9.


Local Opaque Ym9.


 


Section GetStorage2.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
Let P2:=fun x:state 64 F=>Yrm x bs pl rows n bo arr tx floor log kbuf address builder msg fence first /\Ycsm x tx.
Hypothesis Tx:88<=w2n tx.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YH<=w2n tx.
Hypothesis SkLo:w2n bs+80<=w2n(YE bs).
Hypothesis SkHi:w2n(YE bs)+64<=w2n log.




 


End GetStorage2.
End Qa21.

Module Qcsw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import Parameters.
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
Import finite_map alist.
Import extra.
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
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QCL QlZ.
Import QN QQ Qa3 QJ Qao QU QaG QrK Qge QyX QaD Qae Qat Qee Qbc Qa0 Qik Qdl QbD Qbe Qag QCQ Qie Qi8 QjK Qd9 Qro QdP Qcw QxD QZ Qkp.
Import alignment.

Import QdL QbY QnW Qff QaL Qee Qan.
Import Qqa QeN QhY Qmt Qla Qav Qak QhF Qbc Qbe.
Import QCL QJL Qbb QzQ.
Import QAK QFB QEK Qy3 Qpg Qcj QbA QaA Qap QkV Qax Qbt QGT QxC QN FirstDirectRows Qgr QaT QaO Qas Qa6 Qby QaD.
Open Scope N_scope.
Import QHK QA6 QD8 QIX QDy QzQ Qav QgW Qsz QrC Qbc QxD QsA.
Import QAK Qpg FirstDirectRows Qtd Qcr QlZ QZ Qas Qgr.
Import QLV QG5 QLn Qj8 QCH Qi8 QxC Qa3 QaC QFG Qdf QIv QIc QIT Qim Qab QGZ Qu7 Qr3.
Import Qac.
Import QdL Qar QaA QbC Qb5 Qbn Qbf.
Import QaR QbW Qcd.
Import QKl.
Import QH4 Qbs Qgt QaG.
Import Qie QD5 QGf QCw Qge QeH Qba Qah QzJ QLc QuG QQ QaB QBY.
Import QLk.
Import QxW QFy QwO Ql2 Qaq.
Import QLJ QEF.

Import QaT Qa9 QaI QeE Qjc QrK.
Import QEb QzN QqH QJl Qjo QaL.
Import QJB QDl QFW Qoi QnS.
Import QkQ QnD.
Import QNl.
Import QLb QMO Qbm.
Import QNh.
Import QNz QJ7 QL3 QHP.
Import QNE QGG Qx2 QF7 QBQ QBf.
Import QNN QMm QNU.
Import QN2 QFN QNc Qli.
Import QLt.
Import QNi QNd QNV QG4 Qt5 QMV QCQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Import Parameters.
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw QnV HandlerFam3 QpI Qrt Qah Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qcw Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qln Qbnc QG7 Qbeq Qd1 Qbe QeL Qbv QaV QQ QbU Qj8 QaD Qbo Qae Q4s Qaf ProtectedGlobal Qqa.
Import Qb9C Qbwp Qblp Qb9B QbCO Qbwo Qbzk Qadw Qb2X QQm Qc5 QeV.
Import QagW QafN QNA Qv2 Qbpg QaHq.
Import Qcsv.
Import Qa21 QmD QcFx QbXn QbXz QOL Qaff QaB QgM Qah QlG.
Local Opaque Yi guestAst evaluate.
Local Opaque arithmetic_reader arithmetic_read_only YeM Ym9.




 


Section SkMake3.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
Let P3:=fun x:state 64 F=>Yrm x bs pl rows n bo arr tx floor log kbuf address builder msg fence first /\YeFL x bs tx msg.
Hypothesis After:w2n log+YH<=w2n tx.
Hypothesis SkLo:w2n bs+80<=w2n(YE bs).
Hypothesis SkHi:w2n(YE bs)+64<=w2n log.


End SkMake3.
Section GetStorage3.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
Let P2:=fun x:state 64 F=>Yrm x bs pl rows n bo arr tx floor log kbuf address builder msg fence first /\YeFL x bs tx msg.
Hypothesis Tx:88<=w2n tx.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YH<=w2n tx.
Hypothesis SkLo:w2n bs+80<=w2n(YE bs).
Hypothesis SkHi:w2n(YE bs)+64<=w2n log.




 


End GetStorage3.
End Qcsw.

Module QbN8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import Parameters.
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
Import finite_map alist.
Import extra.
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
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QCL QlZ.
Import QN QQ Qa3 QJ Qao QU QaG QrK Qge QyX QaD Qae Qat Qee Qbc Qa0 Qik Qdl QbD Qbe Qag QCQ Qie Qi8 QjK Qd9 Qro QdP Qcw QxD QZ Qkp.
Import alignment.

Import QdL QbY QnW Qff QaL Qee Qan.
Import Qqa QeN QhY Qmt Qla Qav Qak QhF Qbc Qbe.
Import QCL QJL Qbb QzQ.
Import QAK QFB QEK Qy3 Qpg Qcj QbA QaA Qap QkV Qax Qbt QGT QxC QN FirstDirectRows Qgr QaT QaO Qas Qa6 Qby QaD.
Open Scope N_scope.
Import QHK QA6 QD8 QIX QDy QzQ Qav QgW Qsz QrC Qbc QxD QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd Qcr QlZ QZ Qas Qgr.
Import QLV QG5 QLn Qa3 QaC QFG Qdf QIv QIc QIT Qab QGZ Qu7.
Import QCQ Qac.
Import QaA QbC Qb5 Qbn.
Import QaR QbW.

Import QH4 Qbs Qgt.
Import Qie QD5 QGf QCw QeH Qba Qah QzJ QLc QuG QaB QBY.
Import QLk.
Import QxW QFy QwO.
Import QLJ QEF.
Import QMV.
Import Qa9 QaI Qjc.
Import QEb.
Import QJB QDl QFW Qoi.


Import QLb QMO Qbm.
Import QNh.
Import QNz QJ7 QHP.
Import QGG Qx2 QF7.
Import QMm QNU.
Import QFN QNc Qli.
Import QLt Qge QnS.
Import QNV QG4 QrK Qag.
Import QNl QkQ QnD Qjo QaL.
Import QOB QN2 QNN QNE Qr3.
Import QdR QaO Qco QaT Qsj.
Import QzN QJl QqH.
Import QOQ QBf QCH QBQ QOZ Qi8 QxC QL3.
Import QagW QafN QKl Qaq QdL Qbf Qcd Qim Qqa QaG Qj8 QaD QQ.
Import Qb2H.
Import Qblp QOD QNi QNA Qv2 Qar QazE QeE Qmy.
Import QbXn.
Import QmD Qcsw QaMS QcX Qdp Ql2 QNd.
Local Opaque Yi guestAst evaluate.
 


Lemma Ycrx {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first kbuf hp r b len:
Yo s hp ->live_row s bs pl rows n bo arr tx log builder msg fence first kbuf r ->YV r b len ->
88<=w2n b /\24<=len /\w2n b+len<=w2n hp.
Proof.
intros H Lr Sg.
assert(Rd:Ybb s hp r).
{ destruct Lr as[(hp' & o' & f' & w' & L' & Lay' & Ie & I)|[(hp' & off & H' & Io & Gc & Tr)|(hp' & outer & rws & Dir & Ir)]].
- pose proof Lay' as(H'' & _);pose proof(Yc7 s hp hp' H H'')as Eq;subst hp'.
destruct(Ie hp o' f' w' Lay')as(Gr' & _);exact(proj1(proj1 Gr' r I)).
- pose proof(Yc7 s hp hp' H H')as Eq;subst hp';exact(proj1 Tr).
- pose proof Dir as(_ & _ & _ & _ & H0 & _ & _ & _ & Sd & _).
pose proof(Yc7 s hp hp' H H0)as Eq;subst hp'.
destruct Sd as(TrO & _ & Rows & _).
destruct Ir as[->|I];[exact(proj1 TrO)|exact(proj1(proj1(Rows r I)))]. }
destruct Rd as(Bq & Wq & Wide & Rep);exact(Ycu s hp _ _ _ _ Rep Bq Wide b len Sg).
Qed.
 


 
End QbN8.

Module QaRN.
Import Qbn Q9b QaA Qaq.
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
Import QcP.
Import Qbf QaG Qc8.
Import Q9o QeE Qcd Qjc QaDK.
Import QaRL QaO5 QaQs QXN QaMP Qanc QaRM QasJ QanT Qei QdF Qh3 QQ Qmy Qd8 QcI Qdg QcG QhQ QG Qac QbD QaL Qlf QfO QbK Qs1.
Local Abbreviation body:=Yck.
Local Abbreviation setter:=(Yh guestFn_htab_set).

Import Qamo QiO QhV.
Local Example suffix_keeps_nibble : keeps_key YaD YsQ body=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YatZ input ctxt s0 k sys s t rv nib cap a lower regions:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys body s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yo s cap ->w2n cap<=w2n Yy ->FLOOKUP(globals s)YaD=Some(ValWord nib) ->
w2n YF<=w2n a ->w2n nib+64<=w2n a ->
(exists b n,regions b n /\YA b n a /\88<=w2n b /\24<=n /\w2n b+n<=w2n cap) ->
YDG s regions ->evaluate(body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
memory t a=memory s a.
Proof.
intros D start Sys At U P H Hi Nib Floor Low(b & n & Region & Cell & BL & Size & Top)Sites Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yad _ _ _ D)as Base;pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
pose proof(YN _ _(proj1 M)_ _ Root)as C;pose proof Cell as[Lo End].
refine(Ybo5 body s(Yij a(memory s a))YbfZ 14 body C _ ltac:(vm_compute;reflexivity)s t rv(reached_root _ _)Run eq_refl).
intros f args p ls rt Q Look en z val Here Done Earlier;change(memory z a=memory s a);change(memory en a=memory s a)in Earlier;rewrite <-Earlier.
pose proof(Yn _ _ _ _ _ _ Root Here)as All.
pose proof(YwH _ _ _ _ Here)as Time;rewrite Run in Time;change(clock t<=clock en)in Time.
unfold YbfZ in Q;apply existsb_exists in Q;destruct Q as(fn & In & Same);apply bool_decide_spec in Same;subst fn.
destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
- lookup_merge_table_body Look(Yh guestFn_htab_set).
destruct(Yda0 s en C Here)as(cache & tab & key & value & Origin & Read & T & K & V).
destruct(Sites cache en tab Origin Read Here T)as(hp & row & Ptr & <- & Ready & Sep).
destruct(Yo8 YaLs body s en setter(w2n cap)setter_floor_checked C storage_suffix_tracks_floor
(ex_intro _ cap(conj H(conj(N.le_refl _)Hi)))Here eq_refl)as(h & Bound & Grow & Limit).
rewrite Ptr in Bound;injection Bound as <-.
exact(YjU en z hp row key value val Ready Ptr Limit(path_mapped _ _ _ _ M All)T K V Done b n a BL Size ltac:(lia) (proj1(YeZ _ _)Sep b n Region)Cell).
- lookup_merge_table_body Look(Yh guestFn_decode_account_from_leaf).
exact(YdaU start s en z cap a lower val M Base Root U P(YZB _ _ _ k D)H Hi ltac:(lia)Here Done ltac:(lia)).
- lookup_merge_table_body Look(Yh guestFn_trie_lookup).
assert(K:FLOOKUP(globals en)YaD=Some(ValWord nib)).
{ rewrite(proj2(Yam _ _(proj1 nibble_key_checked)body s _ en C suffix_keeps_nibble Here));exact Nib. }
exact(YcCL en z nib a val(YN _ _ C _ _ Here)K Low Done).
- lookup_merge_table_body Look(Yh guestFn_keccak256).
exact(Ydbo start s en z cap a val M Base Root H Hi ltac:(lia)ltac:(lia)Here Done).
- lookup_merge_table_body Look(Yh guestFn_decode_witness_to_mpt).
exact(Ydbn start s en z cap a lower val M Base Root U P H Hi ltac:(lia)ltac:(lia)Here Done ltac:(lia)).
- lookup_merge_table_body Look(Yh guestFn_rlp_validate_items).
exact(YcCM start en z a lower val M Base All U P ltac:(lia)ltac:(lia)Done).
Qed.
End QaRN.

Module QaLN.
Import QaMV.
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
Import Q9R Qtj Qbzj Qas QcA QT Qah Qau QNA Qar QbN8 QaOF Qan Qp7 QZ Qaj QaD QfE QQ Qcs Qab Qai QXN Qao QJ Qcm Qaa QN Qaq QG Qanc QaRN Qamo QfG Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Definition witness_member f:=existsb(fun k=>bool_decide(f=k))Ya92.
Local Example storage_witness_frame_keys:
forallb(fun k=>forallb(Qah.entry_ok k witness_member)(functions guestAst) &&keeps_key k witness_member Yck)
YaEz=true.
Proof. vm_compute;reflexivity. Qed.
Definition YaEx {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first L b len:=
((b=bs /\len=80) \/(b=tx /\len=72) \/(b=msg /\len=176) \/(b=log /\len=YH) \/
exists r,YdZF s bs pl rows n bo arr tx log builder msg fence first L r /\YV r b len) \/
(b=log /\len=w2n fence-w2n log) \/ (b=pl /\len=64) \/ (b=bo /\len=72).

Theorem Yhc2 input ctxt s0 k sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo L nib lower ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>Ybs x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
let X:=YaEx s bs pl rows n bo arr tx log builder msg fence first L in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Yck s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
G s ->R s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n YF<=w2n pl ->FLOOKUP(globals s)YaD=Some(ValWord nib) ->w2n nib+64<=w2n pl ->
YDG s X ->evaluate(Yck,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
((forall a,YaGP head bs pl bo a ->w2n a+16<=w2n pl ->memory t a=memory s a) ->G t) /\R t.
Proof.
intros Decl start builder G R X Sys At U Pair Gs Rs PL BL After O BA DirLow Sponge Nib Bound Cache Run Time.
pose proof Rs as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
pose proof RM as(hp & old & fresh & warm & H & Al & Limit & BT & TF & FM & MF & FH & _).
assert(LowPl:sourceBase<=w2n pl)by(change(2701132496<=w2n pl)in Sponge;unfold sourceBase;lia).
assert(Low:sourceBase<=w2n hp)by lia.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 Decl)(YQ guestAst _ s0 Decl)).
pose proof(Yad _ _ _ Decl)as Base.
pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(Yhk Yck s t(w2n hp)ret(proj1 Ms)eq_refl eq_refl eq_refl(ex_intro _ hp(conj H(conj(N.le_refl _)Limit)))Run)as(top & P & Span).
assert(Range:Yf4 s)by(exists hp;split;[exact H|exact(conj Low(conj Limit Al))]).
destruct(Yvw QG.entry_call start 0(proj1 M)Base(YuT start M Base)(Yck,s)Root eq_refl _ _ Run Logic.I(N.le_0_l _)Range)as(other & Ptr & _ & _ & Al').
unfold Yo in P;rewrite P in Ptr;injection Ptr as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
assert(Names:forall k,List.In k YaEz ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros name In;pose proof(storage_witness_frame_keys)as All;apply List.forallb_forall with(x:=name)in All;[|exact In].
apply Bool.andb_true_iff in All as(Closed & AtKey);exact(Yao _ _ Closed(Yck,s)(proj1 Ms)AtKey _ _ Run). }
assert(Pl88:88<=w2n pl)by(unfold sourceBase in LowPl;lia).
assert(J:24<=YH)by reflexivity || (vm_compute;discriminate).
assert(W:forall b len a,X b len ->YA b len a ->
88<=w2n b ->24<=len ->w2n b+len<=w2n hp ->w2n pl<=w2n a ->memory t a=memory s a).
{ intros b len a Part C B Sz Max Lw.
apply(YatZ input ctxt s0 k sys s t ret nib hp a lower X Decl Sys At U Pair H Limit Nib ltac:(lia)ltac:(lia));[exists b,len;auto|exact Cache|exact Run|exact Time]. }
refine(YlnO head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo L hp top
Ms Gs Rs After O BA DirLow H P Al' Span Names D Byte _ _ _).
- intros a A E;apply(W log(w2n fence-w2n log)a);[right;left;auto|unfold YA;lia|lia|lia|lia|lia].
- assert(Bo:w2n bo+72<=w2n hp).
{ pose proof(Yds3 s bs pl rows n bo arr tx log buf msg fence first packet stop hp(proj1(proj1 Gs))H(bo+n2w 64)%w ltac:(unfold YgB;cbn[List.In];tauto))as B.
rewrite Yq in B by(pose proof(w2n_lt arr);lia);lia. }
pose proof(w2n_lt hp);intros a[<-|[<-|[<-|[<-|[]]]]].
all: first[apply(W pl 64 _);[right;right;left;auto|unfold YA;rewrite Yq by lia;lia|lia|lia|lia|rewrite Yq by lia;lia]
|apply(W bo 72 _);[right;right;right;auto|unfold YA;rewrite Yq by lia;lia|lia|lia|lia|rewrite Yq by lia;lia]].
- intros a I.
assert(Fp:Yazn s bs pl rows n bo arr tx log builder msg fence first kbuf a).
{ destruct I as[C|[C|[C|[C|(r & b & len & Rw & Sg & C)]]]];[now left|right;now left|right;right;now left|right;right;right;now left|].
right;right;right;right;exists r,b,len;split;[|auto].
destruct Rw as(h & os & fs & ws & Data);left;exists h,os,fs,ws,L;exact Data. }
pose proof(Yb9y s bs pl rows n bo arr tx log builder msg fence first kbuf a RM ltac:(lia)Fp)as B.
destruct I as[C|[C|[C|[C|(r & b & len & Lr & Sg & C)]]]].
+ apply(W bs 80 a);[left;left;auto|exact C|lia|lia|lia|lia].
+ apply(W tx 72 a);[left;right;left;auto|exact C|lia|lia|lia|lia].
+ apply(W msg 176 a);[left;right;right;left;auto|exact C|lia|lia|lia|lia].
+ apply(W log YH a);[left;right;right;right;left;auto|exact C|lia|lia|lia|lia].
+ destruct(Ycrx s bs pl rows n bo arr tx log builder msg fence first kbuf hp r b len H ltac:(destruct Lr as(h & os & fs & ws & Data);left;exists h,os,fs,ws,L;exact Data)Sg)as(Lb & Sz & Hi).
apply(W b len a);[left;right;right;right;right;exists r;auto|exact C|exact Lb|exact Sz|exact Hi|lia].
Qed.

Definition YH5(pl b:word 64) (len:N):=
b=n2w 88 /\len=w2n pl-88.

Theorem YdZ2 input ctxt s0 k sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo L nib lower ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>Ybs x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
let X:=YaEx s bs pl rows n bo arr tx log builder msg fence first L in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Yck s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
G s ->R s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n YF<=w2n pl ->FLOOKUP(globals s)YaD=Some(ValWord nib) ->w2n nib+64<=w2n pl ->
FLOOKUP(globals head)YaD=Some(ValWord nib) ->
YDG s(YH5 pl) ->
YDG s X ->evaluate(Yck,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
G t /\R t.
Proof.
intros Decl start builder G R X Sys At U Pair Gs Rs PL BL After O BA DirLow Sponge Nib Bound HeadNib Prefix Cache Run Time.
destruct(Yhc2 input ctxt s0 k sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo L nib lower ret Decl Sys At U Pair Gs Rs PL BL After O BA DirLow Sponge Nib Bound Cache Run Time)as(Next & Rows).
split;[apply Next|exact Rows].
intros a A Low.
destruct A as[Old|(_ & _ & Sfront & _ & Gap)].
- pose proof(w2n_lt arr);destruct Old as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq in Low by lia;lia.
- pose proof Rs as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
pose proof RM as(hp & old & fresh & warm & H & Al & Limit & BT & TF & FM & MF & FH & _).
apply(YatZ input ctxt s0 k sys s t ret nib hp a lower(YH5 pl)
Decl Sys At U Pair H Limit Nib Sfront(Gap nib HeadNib));[|exact Prefix|exact Run|exact Time].
exists(n2w 88:word 64),(w2n pl-88);split;[split;reflexivity|].
unfold YA;change(w2n(n2w 88:word 64))with 88.
change(2701132496<=w2n a)in Sfront;lia.
Qed.
End QaLN.

Module QaQ5.
Import Base Classical.
Import words.
Import QaLN Qar Qaq.
Open Scope N_scope.

 
Lemma YzO(pl bs msg:word 64)item :
88<=w2n pl ->w2n pl<=w2n msg+176 ->
(forall c k,YV item c k ->
(w2n pl+64<=w2n c /\ w2n c+k<=w2n bs) \/ w2n msg+176<=w2n c) ->
Yat(YH5 pl)item.
Proof.
intros Low High Loc b n c k[-> ->]In.
destruct(Loc c k In)as[[L _]|L];left;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
End QaQ5.

Module Qaqv.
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
Import QA0 Qbn.
Import QbQ QmT Q9M.
Import QfY QaG QPP Qgr QcD.
Import Qar Qbm QxQ Qbf.
Import Qa4 Qsz Qcd QaA.
Import QYO Q39.
Import QrT.
Import Qjc QbW Qmy Ql2 QPs QxW QeE Qa9.
Import Qg6 Qbb.
Import QKh.
Import Qawl.
Theorem YazT {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:
Yak s bs pl rows n bo arr tx log builder msg fence first ->mapped s ->
evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
forall a,w2n Yy<=w2n a ->memory t a=memory s a.
Proof.
intros G M Run.
pose proof G as(hp & old & fresh & warm & H & Al & Lim & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Block & Tx & Warm & Group & ND & Bounds).
set(row:=YaC).
assert(Member:List.In row(block_rows++[YaC]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybg s bs _ old row Block Member)as(pre & item & post & Parts & (Slot & _)).
assert(In:List.In item((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;left;rewrite Parts;apply in_elt).
destruct(Yoj s t bs(Yv item)ret(proj1 M)BG Slot Run)
as(en & fin & rv & key & Entry & Exit & Input & T & K & V & Body).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Ptr:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact H).
assert(Ready:Ybb en hp item).
{ pose proof(Yki s en hp hp _ _ Group(N.le_refl _)
(f_equal(@memaddrs 64 F)Entry) (f_equal(@be 64 F)Entry)
(fun r b n a _ _ _=>f_equal(fun st:state 64 F=>memory st a)Entry))as Eg.
exact(proj1(proj1 Eg item In)). }
pose proof(YJ9 en fin hp item key(n2w 1)rv Ready Ptr Lim Me T K V Body)as High.
intros a Big;change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry;exact(High a Big).
Qed.
End Qaqv.

Module Qn5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QKh QN1 QKg QacX Qcp Qip QaG Qbf Qaqv QfY QdV Qbs Qgh QJ Qao Qaf QaB Qac QaO QU Qae Qaa QaaY QN QT Qat QQ Qab.

Open Scope N_scope.
Local Opaque evaluate Yi.
Local Definition optional_tail:=Ymp(Yh guestFn_get_account_optional).

Definition account_key_phase {F}(initial:bool)(s:state 64 F)tx key:=
(YXW s tx /\w2n Yy<=w2n key /\w2n key+20<=dimword 64) \/
Y7S initial s tx key.

Lemma account_key_phase_frame {F} phase(s t:state 64 F)tx key:
Yl t=Yl s ->account_key_phase phase s tx key ->account_key_phase phase t tx key.
Proof.
intros Eq[(Linked & Lo & Hi)|Heap].
- left;exact(conj(Y0B s t tx Eq Linked)(conj Lo Hi)).
- right;exact(YJd phase s t tx key Eq Heap).
Qed.

Lemma account_mark_step {F} phase(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first key:
let R:=fun u=>Yak u bs pl rows n bo arr tx log builder msg fence first in
R s ->account_key_phase phase s tx key ->mapped s ->Ya s(strlit "addr")key ->
evaluate(YdR 8 "addr",s)=(None,t) ->
R t /\(phase=true ->account_key_phase false t tx key).
Proof.
intros R Tables[(Linked & Lo & Hi)|Heap]Map Key Run.
- destruct(Yarr s t bs pl rows n bo arr tx log builder msg fence first key
Tables Linked Lo Hi Map Key Run)as(Next & Reads).
split;[exact Next|intros _;left;auto].
- destruct(Yang phase s t bs pl rows n bo arr tx log builder msg fence first key
Tables Heap Map Key Run)as(Next & Reads).
split;[exact Next|intros ->;right;exact Reads].
Qed.

Definition YQ3 {F} root(start:state 64 F)a:Prop:=
forall s t value,reached root start after_block_read s ->
evaluate(after_block_read,s)=(Some(panSem.Return value),t) ->
memory t a=memory s a.

Theorem Ye1K {F} root(start s t:state 64 F)target ret a bs pl rows n bo arr tx log builder msg fence first:
mapped start ->reached root start block_lookup_tail s ->
Yak s bs pl rows n bo arr tx log builder msg fence first ->
Ya s(strlit "addr")target ->scratchStart<=w2n a ->
YQ3 root start a ->
evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->
memory t a=memory s a.
Proof.
intros Map Visit Tables Key Above Witness Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(YoL _ _ s t target ret Visit(proj1 Ms)Key Run)
as[Same|(mark & marked & before & done_ & value & AtMark & Entry & K & Mark & Next & _ & AtWitness & Read & Exit)].
- exact(f_equal(fun x=>memory x a)Same).
- pose proof(Ycd s mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)as Rm.
assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Ms).
pose proof(YazT mark marked bs pl rows n bo arr tx log builder msg fence first value Rm Mm Mark a Above)as Keep.
change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry.
change(memory done_ a=memory mark a).
rewrite(Witness before done_ ret AtWitness Read).
change(memory(Yl before)a=memory mark a);rewrite Next;exact Keep.
Qed.

Lemma YCw {F}(s t:state 64 F)key:
Ya s(strlit "addr")key ->evaluate(YdR 8 "addr",s)=(None,t) ->
Ya t(strlit "addr")key.
Proof.
intros Addr Run.
destruct(YcW s t None _ _ Run)as(body & ls & rt & value & last & Entry & Eval & Exit & Bind).
unfold Ya;rewrite Bind;exact Addr.
Qed.

Theorem Yczx {F} root(start s t:state 64 F)key ret a bs pl rows n bo arr tx log builder msg fence first:
mapped start ->reached root start(Yh guestFn_get_account_optional)s ->
Yak s bs pl rows n bo arr tx log builder msg fence first ->
account_key_phase true s tx key ->Ya s(strlit "addr")key ->
scratchStart<=w2n a ->YQ3 root start a ->
evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->
memory t a=memory s a.
Proof.
intros Map Visit Tables Phase Addr Above Witness Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
rewrite(proj1 installed_account_marks)in Run.
destruct(YaB(YdR 8 "addr")optional_tail s t ret
eq_refl Run)as(u & Mark & Tail).
destruct(account_mark_step true s u bs pl rows n bo arr tx log builder msg fence first key
Tables Phase Ms Addr Mark)as(Ru & PhaseU).
pose proof(YalE s u bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 8 20 24 32) "addr" key Tables(or_introl eq_refl)Ms Addr Mark a Above)as FirstMark.
assert(AtTail:reached root start optional_tail u).
{ rewrite(proj1 installed_account_marks)in Visit;exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Mark)). }
pose proof(path_mapped _ _ _ _ Map AtTail)as Mu.
pose proof(YCw s u key Addr Mark)as Au.
destruct(Yxt _ _ u t key ret AtTail(proj1 Mu)Au Tail)
as[Same|(mark & marked & last & value & AddrM & Entry & MarkM & AtBlock & Read & Exit)].
- rewrite <-FirstMark;exact(f_equal(fun x=>memory x a)Same).
- assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Mu).
pose proof(Ycd u mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Ru)as Rm.
destruct(account_mark_step false mark marked bs pl rows n bo arr tx log builder msg fence first key
Rm(account_key_phase_frame false u mark tx key Entry(PhaseU eq_refl))Mm AddrM MarkM)as(Rmark & _).
pose proof(YalE mark marked bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 8 20 24 32)"addr" key Rm(or_introl eq_refl)Mm AddrM MarkM a Above)as SecondMark.
pose proof(Ye1K root start marked last key value a bs pl rows n bo arr tx log builder msg fence first
Map AtBlock Rmark(YCw mark marked key AddrM MarkM)Above Witness Read)as Block.
rewrite <-FirstMark;change(memory(Yl t)a=memory(Yl u)a).
rewrite Exit,<-Entry;change(memory last a=memory mark a).
rewrite Block,SecondMark;reflexivity.
Qed.
End Qn5.

Module QavN.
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
Import Qay QaH QT QN Qpu Qgb Qak Qa0.
Import QU QQ QY Qhz QcZ Qap Qbh Qvf QzR.
Import Qmj Qid QaJ QaF Qa7 QaY QaP.
Import Qn9 Qqs Ql4 QaX Qav QJ Qfb Qv6.
Import Qj3 QnL Qri QaM Qbu Qci Qag Qcv QAe Qkw Qbq Qa8 Qbl Qat QeK QcQ Qe7 QkI Qam.
Import Qsy.
Import alignment.
Import QtN QAX QBi Qaf Qab Qaa Qaw QbA QcK Qgn Qaj QZ QgB QiX QbF QnL QG QbK QJ.
Import SourceSemantics Parameters.
Import QAx Qqi.
Import QsY QCu QBP QAR Qad.
Import Qa2 QcW QoL Qj4 Qcf Qbf Qbg QtZ QAM QBJ QdN QgW Qcj QiP QBD Qah ProtectedGlobal Qcd.
Import QD4 Qeg Qzh QEV Qgg.
Import QFn QeG.
Import Qma QFg Qkl.
Import Qwg.
Import Qac Qag.
Import QFh QjR Qgx.
Import QzG QoB QkZ QaM Qbu Qlo.
Import QCS QbV Qpd QCe Qao Qbv.
Import Qae QBo QOY QPP Qgr QeE QaA QaO QcD Qar Qaq QbC Qb1 QaE.
Import Qbb Qcq Qbm QaG QarE QbW QR4 Qe0 QaT Qa9 Qa4.
Import Qoi Qar2.
Open Scope N_scope.
Import QxW QFy QaR.

 
Theorem Ygx6 {F}(s t:state 64 F)bs tx msg fence first(owns:word 64->N->Prop)o row r hp stop:
YZ s bs tx msg fence first owns ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
List.In row(owner_rows o) ->Yj s(owner_record o bs tx msg)(record_offset row)=Word(Yv r) ->
Yo s hp ->Yo t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->
Ybb s hp r -> Ybb t stop r ->memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
(forall base bytes addr,88<=w2n base /\24<=bytes /\w2n base+bytes<=w2n hp ->
Ynz base bytes(Yv r)(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(YcT(table_arrays_at r))(table_stride r) ->YA base bytes addr ->memory t addr=memory s addr) ->
YZ t bs tx msg fence first owns /\
forall base bytes addr,owns base bytes ->YA base bytes addr ->memory t addr=memory s addr.
Proof.
intros(h & old & fresh & warm & H & Al & Limit & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Group & Unique & Bounds)BsR TxR MsgR Member Slot Hp Ptr Ast(Le & Lim)Ready New Dom Byte Bg Tg Writes.
unfold Yo in H,Hp;rewrite Hp in H;injection H as <-.
assert(Sel:exists pre item post,(old++fresh)++warm=pre++item::post /\YaP s(owner_record o bs tx msg)row item).
{ destruct o;cbn[owner_rows]in Member;cbn[owner_record].
- destruct(Ybg _ _ _ _ _ Block Member)as(pre & item & post & -> & Binding).
exists pre,item,(post++(fresh++warm));split;[repeat rewrite <-app_assoc;reflexivity|exact Binding].
- destruct(Ybg _ _ _ _ _ Tx Member)as(pre & item & post & -> & Binding).
exists(old++pre),item,(post++warm);split;[repeat rewrite <-app_assoc;reflexivity|exact Binding].
- destruct(Ybg _ _ _ _ _ Warm Member)as(pre & item & post & -> & Binding).
exists((old++fresh)++pre),item,post;split;[repeat rewrite <-app_assoc;reflexivity|exact Binding]. }
destruct Sel as(pre & actual & post & ListEq & Bind);pose proof Bind as((_ & Field) & Sz & Str).
rewrite Slot in Field;injection Field as Ident;rewrite ListEq in Unique,Group.
assert(R:List.In actual(pre++actual::post))by(apply in_or_app;right;left;reflexivity).
pose proof(proj1(proj1 Group actual R))as Actual.
assert(Eq:r=actual)by(eapply Ya6;[exact Ready|exact Actual|congruence]);subst actual.
destruct(Ydkx s t hp stop owns pre r post Group Unique Le Bounds Dom Byte Writes(proj2(proj2(proj2 New))))as(Kept & W).
split;[|exact W];rewrite <-ListEq in Kept,Unique.
assert(Bframe:Yne s t bs 80).
{ split;[exact Dom|intros c C;apply(W bs 80 c);[exact BsR|exact C]]. }
assert(Tframe:Yne s t tx 72).
{ split;[exact Dom|intros c C;apply(W tx 72 c);[exact TxR|exact C]]. }
assert(Mframe:Yne s t msg 176).
{ split;[exact Dom|intros c[L E];apply(W fence(w2n first-w2n fence)c);[exact MsgR|split;lia]]. }
exists stop,old,fresh,warm.
split;[exact Ptr|split;[exact Ast|split;[exact Lim|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite Bg;exact Bs|split;[rewrite Tg;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros row0 InR;apply in_app_or in InR as[Old|[<-|[]]];[exact(Yif _ _ block_rows_checked _ Old)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros row0 InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact Mframe|exact Warm].
intros row0[<-|[<-|[]]];vm_compute;discriminate.
* split;[exact Kept|split;[exact Unique|intros b len Ow;specialize(Bounds b len Ow);lia]].
Qed.

Theorem Ygx7 {F}(s t:state 64 F)bs tx msg fence first(owns:word 64->N->Prop)o row r hp stop ns ord:
YZ s bs tx msg fence first owns ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
List.In row(owner_rows o) ->Yj s(owner_record o bs tx msg)(record_offset row)=Word(Yv r) ->
Yo s hp ->Yo t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->
Ybb s hp r -> Ybb t stop(relocated_row r hp ns ord) ->memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
(forall base bytes addr,88<=w2n base /\24<=bytes /\w2n base+bytes<=w2n hp ->
Ynz base bytes(Yv r)(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(YcT(table_arrays_at r))(table_stride r) ->YA base bytes addr ->memory t addr=memory s addr) ->
YZ t bs tx msg fence first owns /\
forall base bytes addr,owns base bytes ->YA base bytes addr ->memory t addr=memory s addr.
Proof.
intros(h & old & fresh & warm & H & Al & Limit & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Group & Unique & Bounds)BsR TxR MsgR Member Slot Hp Ptr Ast(Le & Lim)Ready New Dom Byte Bg Tg Writes.
unfold Yo in H,Hp;rewrite Hp in H;injection H as <-.
assert(Sel:exists pre item post,(old++fresh)++warm=pre++item::post /\YaP s(owner_record o bs tx msg)row item).
{ destruct o;cbn[owner_rows]in Member;cbn[owner_record].
- destruct(Ybg _ _ _ _ _ Block Member)as(pre & item & post & -> & Binding).
exists pre,item,(post++(fresh++warm));split;[repeat rewrite <-app_assoc;reflexivity|exact Binding].
- destruct(Ybg _ _ _ _ _ Tx Member)as(pre & item & post & -> & Binding).
exists(old++pre),item,(post++warm);split;[repeat rewrite <-app_assoc;reflexivity|exact Binding].
- destruct(Ybg _ _ _ _ _ Warm Member)as(pre & item & post & -> & Binding).
exists((old++fresh)++pre),item,post;split;[repeat rewrite <-app_assoc;reflexivity|exact Binding]. }
destruct Sel as(pre & actual & post & ListEq & Bind);pose proof Bind as((_ & Field) & Sz & Str).
rewrite Slot in Field;injection Field as Ident;rewrite ListEq in Unique,Group.
assert(R:List.In actual(pre++actual::post))by(apply in_or_app;right;left;reflexivity).
pose proof(proj1(proj1 Group actual R))as Actual.
assert(Eq:r=actual)by(eapply Ya6;[exact Ready|exact Actual|congruence]);subst actual.
destruct(YdRo s t hp stop owns pre r post ns ord Group Unique Le Bounds Dom Byte Writes New)as(Kept & W).
split;[|exact W].
set(move:=YbjH r hp ns ord).
assert(Fixed:forall l,~List.In(Yv r)(map Yv l) ->map move l=l).
{ intros l;induction l as[|x xs IH];cbn[map];[reflexivity|]. intro No;rewrite IH by(intro I;apply No;right;exact I).
unfold move,YbjH;destruct(classical_dec _)as[E|D];[exfalso;apply No;left;exact E|reflexivity]. }
assert(No:~List.In(Yv r)(map Yv pre++map Yv post)).
{ rewrite map_app in Unique;cbn[map]in Unique;exact(List.NoDup_remove_2 _ _ _ Unique). }
assert(Changed:map move((old++fresh)++warm)=pre++relocated_row r hp ns ord::post).
{ rewrite ListEq,map_app;cbn[map];rewrite(Fixed pre),(Fixed post)by(intro I;apply No;apply in_or_app;auto).
unfold move,YbjH;destruct(classical_dec _)as[_|D];congruence. }
rewrite <-Changed,!map_app in Kept;rewrite <-ListEq in Unique.
assert(Bframe:Yne s t bs 80).
{ split;[exact Dom|intros c C;apply(W bs 80 c);[exact BsR|exact C]]. }
assert(Tframe:Yne s t tx 72).
{ split;[exact Dom|intros c C;apply(W tx 72 c);[exact TxR|exact C]]. }
assert(Mframe:Yne s t msg 176).
{ split;[exact Dom|intros c[L E];apply(W fence(w2n first-w2n fence)c);[exact MsgR|split;lia]]. }
exists stop,(map move old),(map move fresh),(map move warm).
split;[exact Ptr|split;[exact Ast|split;[exact Lim|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite Bg;exact Bs|split;[rewrite Tg;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|apply YcyD;exact Block].
intros row0 InR;apply in_app_or in InR as[Old|[<-|[]]];[exact(Yif _ _ block_rows_checked _ Old)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|apply YcyD;exact Tx].
intros row0 InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact Mframe|apply YcyD;exact Warm].
intros row0[<-|[<-|[]]];vm_compute;discriminate.
* split;[exact Kept|split;[rewrite <-!map_app,map_map;change(List.NoDup(map(fun q=>Yv(move q))((old++fresh)++warm)));replace(map(fun q=>Yv(move q))((old++fresh)++warm))with(map Yv((old++fresh)++warm))by(apply map_ext;intro q;symmetry;apply YgR9);exact Unique|intros b len Ow;specialize(Bounds b len Ow);lia]].
Qed.
End QavN.

Module Qawb.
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
Import Qay QaH QT QN Qpu Qgb Qak Qa0.
Import QU QQ QY Qhz QcZ Qap Qbh Qvf QzR.
Import Qmj Qid QaJ QaF Qa7 QaY QaP.
Import Qn9 Qqs Ql4 QaX Qav QJ Qfb Qv6.
Import Qj3 QnL Qri QaM Qbu Qci Qag Qcv QAe Qkw Qbq Qa8 Qbl Qat QeK QcQ Qe7 QkI Qam.
Import Qsy.
Import alignment.
Import QtN QAX QBi Qaf Qab Qaa Qaw QbA QcK Qgn Qaj QZ QgB QiX QbF QnL QG QbK QJ.
Import SourceSemantics Parameters.
Import QAx Qqi.
Import QsY QCu QBP QAR Qad.
Import Qa2 QcW QoL Qj4 Qcf Qbf Qbg QtZ QAM QBJ QdN QgW Qcj QiP QBD Qah ProtectedGlobal Qcd.
Import QD4 Qeg Qzh QEV Qgg.
Import QFn QeG.
Import Qma QFg Qkl.
Import Qwg.
Import Qac Qag.
Import QFh QjR Qgx.
Import QzG QoB QkZ QaM Qbu Qlo.
Import QCS QbV Qpd QCe Qao Qbv.
Import Qae QBo QOY QPP Qgr QeE QaA QaO QcD Qar Qaq QbC Qb1 QaE.
Import Qbb Qcq Qbm QaG QarE QbW QR4 Qe0 QaT Qa9 Qa4.
Import Qoi Qar2.
Import Qjc QFy QxW Qapa QrC Qaka Ql2 Qfu Qfp.
Import Qsz.
Import Qmy Qar4 QarG Qapo.
Open Scope N_scope.
Import Qau8 QavN QaR.

 
Theorem Yj0m {F}(s t:state 64 F)bs tx msg fence first(owns:word 64->N->Prop)o row r hp key value ret(post:word 64->table_instance->Prop):
YZ s bs tx msg fence first owns ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
List.In row(owner_rows o) ->Yj s(owner_record o bs tx msg)(record_offset row)=Word(Yv r) ->
YaM s hp r ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->
( (YaM t hp r /\forall stop,w2n hp<=w2n stop ->post stop r) \/exists ns ord stop,Yo t stop /\aligned 3 stop /\YaM t stop(relocated_row r hp ns ord) /\post stop(relocated_row r hp ns ord)) ->
mapped s ->Ya s(strlit "t")(Yv r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop target,Yo t stop /\ w2n hp<=w2n stop<=w2n Yy /\
post stop target /\Yv target=Yv r /\Yas target=Yas r /\YaM t stop target /\
YZ t bs tx msg fence first owns /\
forall base bytes addr,owns base bytes ->YA base bytes addr ->memory t addr=memory s addr.
Proof.
intros Tables BsR TxR MsgR Member Field R H Al Limit Cases M T K V Run.
pose proof(proj1 R)as Ready.
pose proof(YjU s t hp r key value ret Ready H Limit M T K V Run)as Keep.
destruct(Yoy s t hp ret M H Al Limit Run)as(Keys & stop & Ptr & Ast & Span).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof(Keys(strlit "bs")ltac:(cbn;auto))as Bg;pose proof(Keys(strlit "ts")ltac:(cbn;auto))as Tg.
destruct Cases as[(Same & SamePost)|(ns & ord & stop2 & Hp2 & _ & Grown & Post)].
- pose proof(YpT t hp stop r(proj1 Span)Same)as New.
exists stop,r;split;[exact Ptr|split;[exact Span|split;[exact(SamePost stop(proj1 Span))|split;[reflexivity|split;[reflexivity|split;[exact New|]]]]]].
exact(Ygx6 s t bs tx msg fence first owns o row r hp stop Tables BsR TxR MsgR Member Field H Ptr Ast Span Ready(proj1 New)Dom Byte Bg Tg(fun b n a Bound=>Keep b n a(proj1 Bound)(proj1(proj2 Bound))(proj2(proj2 Bound)))).
- unfold Yo in Hp2,Ptr;rewrite Ptr in Hp2;injection Hp2 as <-.
exists stop,(relocated_row r hp ns ord);split;[exact Ptr|split;[exact Span|split;[exact Post|split;[reflexivity|split;[reflexivity|split;[exact Grown|]]]]]].
exact(Ygx7 s t bs tx msg fence first owns o row r hp stop ns ord Tables BsR TxR MsgR Member Field H Ptr Ast Span Ready(proj1 Grown)Dom Byte Bg Tg(fun b n a Bound=>Keep b n a(proj1 Bound)(proj1(proj2 Bound))(proj2(proj2 Bound)))).
Qed.
End Qawb.

Module QOR.
Import QlY.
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
Import Qaz Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk.
Import Qa4 Qfp Qhy QbT Qaq.
Import alignment.
Import Qb5 Qfv.
Import QfS Qcq.
Import Qii.

Import Qrx.
Import QcP.
Import Qas8.
Import Qavs QgW QsA QbA Qap.
Import QN QT QJ QG QQ QdV QbI QaO Qco QeQ Qad Qae Qac QaI QU QZ QY.
Import Qda QfJ Qf4 Qhg QiA Qzl Qdk.
Import Qds QfT QcT QaF QpO Qpn Qc9 Qfu.
Import Qbs QaB Qfw Qat Qtc QkX.
Import QlY Qe2 QbT Qah Qtl.
Import Qf0 QaZ Qir Qcp Qx0 Qdy QaT.
Import Qev Qaq QfL.
Import Qbd Qam QWI QKr Qbe Qag Qaf Qab Qdl Qui QcQ QbD Qgh.
Import QLH QjW Qbc.
Import Q5C QPd.
Import QBy Qth.
Import Q1r.
Import QgJ Qf8 Q4A QbX Qaz.
Import QA0 Qbn.
Import QbQ QmT Q9M.
Import QfY QaG QPP Qgr QcD.
Import Qar Qbm QxQ Qbf.
Import Qa4 Qsz QPs Qcd QaA.
Import QeE QYO Q39.
Import QrT.
Import Qwh.
Import asm.
Import Qay QaH QT QN Qpu Qgb Qak Qa0.
Import QU QQ QY Qhz QcZ Qap Qbh Qvf QzR.
Import Qmj Qid QaJ QaF Qa7 QaY QaP.
Import Qn9 Qqs Ql4 QaX Qav Qfb Qv6.
Import Qj3 Qri QaM Qbu Qci Qag Qcv QAe Qkw Qbq Qa8 Qbl Qat QeK QcQ Qe7 QkI Qam.
Import Qsy.
Import QtN QAX QBi Qaf Qab Qaa Qaw QbA QcK Qgn Qaj QZ QgB QiX QbF QnL QG QbK QJ.
Import SourceSemantics Parameters.
Import QAx Qqi.
Import QsY QCu QBP QAR Qad.
Import Qa2 QcW QoL Qj4 Qcf Qbg QAM QBJ QdN QiP QBD Qah ProtectedGlobal Qcd.
Import QD4 Qeg Qzh QEV Qgg.
Import QFn QeG.
Import Qma QFg Qkl.
Import Qwg.
Import Qac Qag.
Import QFh QjR Qgx.
Import QzG QoB QkZ QaM Qbu Qlo.
Import QCS QbV Qpd QCe Qbv.
Import Qae QBo QOY QPP Qgr QeE QaO QcD Qar Qaq QbC Qb1 QaE.
Import Qbb Qcq Qbm QarE QbW QR4 Qe0 QaT Qa9 Qa4.
Import Qoi Qar2.
Import Qjc QFy QxW Qapa QrC Qaka Qfu Qfp.
Import Qsz.
Import Qarm.
Import Qmy Qar4 QarG.
Import QM5 QaA.
Import Qjx QfE Qao Qcu QcA Qdw Qcm QfN QfW Qcs Qcp Qjk.
Import QgJ.
Import QDX Qrx Qip.
Import QUR QLe QzA Qa6 Qwx QBs Qb4 Qxw Qf8.
Import Qbs.
Import QPB QEH Q3A Q1N QfU.
Import QVo QiN Qap QgW Qcj Q4a Q4J QtZ QVu Q2z Q4b QsA.
Import QaG Qbf Qaz QW9 Qwh QrT QfY.
Import QKh QKg.
Import Qg6 QTw.
Import QNr QRr QN1.
Import Q5d QeR Q4c Q5n.
Import Q5t Q5N QUA.
Import Qhk QacX Qach Ql2.
Import Qaf3 Qapo QaqM QAu.
Import Parameters SourceSemantics.
Import QN QT QaR Qk2 QOC Qov Qa9 QaA QaT Qbb QlZ QZ QaI QY QaG Qar Qa4 QaO Qaq Qad Qae Qh6 Qim.
Import QaqM Qar4 Qapo QarG Qau8 Qcd.
Open Scope N_scope.
Import QN1 Qarm QKh QYO Q8H Qaf3 Qau8 QPs QfY QmP QavN Qawb.

 

Lemma YgR {F}(s t:state 64 F)bs tx msg fence first owns:
Yl t=Yl s ->YZ s bs tx msg fence first owns ->YZ t bs tx msg fence first owns.
Proof.
intros E G;apply(Yiz s t bs tx msg fence first owns G).
- exact(f_equal(@memaddrs 64 F)E).
- exact(f_equal(@be 64 F)E).
- intros k _;now rewrite(f_equal(@globals 64 F)E:globals t=globals s).
- intros a _;now rewrite(f_equal(@memory 64 F)E:memory t=memory s).
Qed.


Theorem YeOy {F}(s t:state 64 F)bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first(owns:word 64->N->Prop)o row r hp key value ret(post:word 64->table_instance->Prop):
YZ s bs tx msg fence first owns ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
List.In row(owner_rows o) ->Yj s(owner_record o bs tx msg)(record_offset row)=Word(Yv r) ->
YaM s hp r ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->
(forall stop,w2n hp<=w2n stop ->post stop r) ->
(YaM t hp r \/exists ns ord stop,Yo t stop /\aligned 3 stop /\YaM t stop(relocated_row r hp ns ord) /\post stop(relocated_row r hp ns ord)) ->
mapped s ->Ya s(strlit "t")(Yv r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop target,Yo t stop /\ w2n hp<=w2n stop<=w2n Yy /\
post stop target /\Yv target=Yv r /\Yas target=Yas r /\YaM t stop target /\
YZ t bs tx msg fence first owns /\
forall base bytes addr,owns base bytes ->YA base bytes addr ->memory t addr=memory s addr.
Proof.
intros Tables BsR TxR MsgR Member Field Ready Ptr Align Limit Keep Cases Map T K V Run.
apply(Yj0m s t bs tx msg fence first owns
o row r hp key value ret post Tables BsR TxR MsgR Member Field Ready Ptr Align Limit);try assumption.
destruct Cases as[Same|Grown].
- left;exact(conj Same Keep).
- right;exact Grown.
Qed.

Theorem YdKl {F}(first:bool)(s t:state 64 F)bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence firstmsg(owns:word 64->N->Prop)o row r hp key value ret:
YZ s bs tx msg fence firstmsg owns ->owns bs 80 ->owns tx 72 ->owns fence(w2n firstmsg-w2n fence) ->
List.In row(owner_rows o) ->Yj s(owner_record o bs tx msg)(record_offset row)=Word(Yv r) ->
YaM s hp r ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->
Ya4S first s hp r key ->
mapped s ->Ya s(strlit "t")(Yv r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop target,Yo t stop /\ w2n hp<=w2n stop<=w2n Yy /\
Ycfc first t stop target key /\Yv target=Yv r /\Yas target=Yas r /\YaM t stop target /\
YZ t bs tx msg fence firstmsg owns /\
forall base bytes addr,owns base bytes ->YA base bytes addr ->memory t addr=memory s addr.
Proof.
intros Tables BsR TxR MsgR Member Field R H Al Limit Rel M T K V Run.
apply(YeOy s t bs pl rows n bo arr tx log builder msg fence firstmsg owns o row r hp key value ret(fun stop target=>Ycfc first t stop target key)Tables BsR TxR MsgR Member Field R H Al Limit);try assumption.
- intros stop Grow;destruct first;[left;destruct Rel as[Small|(After & Align & Top)];[now left|right;repeat split;try assumption;lia]|exact Logic.I].
- destruct first.
+ exact(YgRQ s t hp r key(Word value)ret R H Al Limit Rel M T K V Run).
+ assert(Cases:YaM t hp r \/exists ns ord stop,Yo t stop /\aligned 3 stop /\YaM t stop(relocated_row r hp ns ord)).
{ destruct Rel as[Pos|(Fresh & Q)].
- exact(YcwB s t hp r key(Word value)ret R H Al Limit Pos M T K V Run).
- exact(YgHM s t hp r key(Word value)ret(proj1 R)Fresh H Al Limit Q M T K V Run). }
destruct Cases as[Same|(ns & ord & stop & Hp & Ast & Done)];[now left|right;exists ns,ord,stop;exact(conj Hp(conj Ast(conj Done Logic.I)))].
Qed.

Theorem YaCO {F}(s t:state 64 F)bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first(owns:word 64->N->Prop)o row r hp key value ret:
YZ s bs tx msg fence first owns ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
List.In row(owner_rows o) ->Yj s(owner_record o bs tx msg)(record_offset row)=Word(Yv r) ->
YaM s hp r ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->
YIV(Yv r)(array_order(table_arrays_at r))(YcT(table_arrays_at r))key hp(Yas r) ->
mapped s ->Ya s(strlit "t")(Yv r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop target,Yo t stop /\ w2n hp<=w2n stop<=w2n Yy /\
Yv target=Yv r /\Yas target=Yas r /\YaM t stop target /\
YZ t bs tx msg fence first owns /\
forall base bytes addr,owns base bytes ->YA base bytes addr ->memory t addr=memory s addr.
Proof.
intros Tables BsR TxR MsgR Member Field R H Al Limit Rel M T K V Run.
pose proof(proj1 R)as Ready;pose proof Ready as(_ & _ & _ & _ & _ & _ & _ & End & pos & idx & live & slots & Layout & _).
destruct(Yccf s _ hp _ _ _ pos _ key _ _ Layout End Al Limit Rel)as(Sep & Fit).
pose proof(YbiI s t hp r key value ret R H Limit Sep Fit M T K V Run)as Keep.
destruct(Yoy s t hp ret M H Al Limit Run)as(Keys & stop & Ptr & Ast & Span).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof(Keys(strlit "bs")ltac:(cbn;auto))as Bg;pose proof(Keys(strlit "ts")ltac:(cbn;auto))as Tg.
destruct(Yb7g s t hp r key(Word value)ret R H Al Limit Rel M T K V Run)as[Same|(ns & ord & stop2 & Hp2 & _ & Grown)].
- pose proof(YpT t hp stop r(proj1 Span)Same)as New.
exists stop,r;split;[exact Ptr|split;[exact Span|split;[reflexivity|split;[reflexivity|split;[exact New|]]]]].
exact(Ygx6 s t bs tx msg fence first owns o row r hp stop Tables BsR TxR MsgR Member Field H Ptr Ast Span Ready(proj1 New)Dom Byte Bg Tg(fun b n a Bound=>Keep b n a(or_intror Bound))).
- unfold Yo in Hp2,Ptr;rewrite Ptr in Hp2;injection Hp2 as <-.
exists stop,(relocated_row r hp ns ord);split;[exact Ptr|split;[exact Span|split;[reflexivity|split;[reflexivity|split;[exact Grown|]]]]].
exact(Ygx7 s t bs tx msg fence first owns o row r hp stop ns ord Tables BsR TxR MsgR Member Field H Ptr Ast Span Ready(proj1 Grown)Dom Byte Bg Tg(fun b n a Bound=>Keep b n a(or_intror Bound))).
Qed.

Theorem YbLx {F}(s t:state 64 F)bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first(owns:word 64->N->Prop)row name key item hp:
let R:=fun u=>YZ u bs tx msg fence first owns in
R s ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->List.In row tx_rows ->Yaj s tx(record_offset row)(Yv item) ->
Yo s hp ->YaM s hp item ->
YIV(Yv item)(array_order(table_arrays_at item))(YcT(table_arrays_at item))key hp(Yas item) ->
mapped s ->Ya s(strlit name)key ->evaluate(YdR(record_offset row)name,s)=(None,t) ->
R t /\ (exists stop target,Yo t stop /\w2n hp<=w2n stop<=w2n Yy /\Yv target=Yv item /\Yas target=Yas item /\YaM t stop target) /\
forall base bytes addr,owns base bytes ->YA base bytes addr ->memory t addr=memory s addr.
Proof.
intros R Tables BsR TxR MsgR Member Slot Ptr Row Rel M K Run.
pose proof Tables as(h & old & fresh & warm & H & Al & Limit & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Rest).
unfold Yo in H;rewrite Ptr in H;injection H as <-.
destruct(YkP s t _ name tx(Yv item)key(proj1 M)TG Slot K Run)
as(en & fin & ret & T & Key & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Pe:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact Ptr).
assert(Field:Yj en tx(record_offset row)=Word(Yv item))
by(change(Yj(Yl en)tx(record_offset row)=Word(Yv item));rewrite Entry;exact(proj2 Slot)).
destruct(YaCO en fin bs pl rows n bo arr tx log builder msg fence first owns transaction_fields row item hp key(n2w 1)ret
(YgR s en _ _ _ _ _ _ Entry Tables)BsR TxR MsgR Member Field(YhL s en hp item Entry Row)Pe Al Limit Rel Me T Key V Body)
as(stop & target & Hp & Span & Addr & Size & Done & Tables' & Keep).
split;[eapply YgR;[exact Exit|exact Tables']|].
split;[exists stop,target;split;[change(Yo(Yl t)stop);rewrite Exit;exact Hp|exact(conj Span(conj Addr(conj Size(YhL fin t stop target Exit Done))))]|].
intros base bytes addr O C;change(memory(Yl t)addr=memory(Yl s)addr);rewrite Exit,<-Entry;exact(Keep base bytes addr O C).
Qed.

Theorem Yj0j {F}(initial:bool)(s t:state 64 F)bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first(owns:word 64->N->Prop)row name key item hp:
let R:=fun u=>YZ u bs tx msg fence first owns in
R s ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->List.In row tx_rows ->Yaj s tx(record_offset row)(Yv item) ->
Yo s hp ->YaM s hp item ->
Ya4S initial s hp item key ->
mapped s ->Ya s(strlit name)key ->evaluate(YdR(record_offset row)name,s)=(None,t) ->
R t /\ (exists stop target,Yo t stop /\w2n hp<=w2n stop<=w2n Yy /\Ycfc initial t stop target key /\Yv target=Yv item /\Yas target=Yas item /\YaM t stop target) /\
forall base bytes addr,owns base bytes ->YA base bytes addr ->memory t addr=memory s addr.
Proof.
intros R Tables BsR TxR MsgR Member Slot Ptr Row Rel M K Run.
pose proof Tables as(h & old & fresh & warm & H & Al & Limit & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Rest).
unfold Yo in H;rewrite Ptr in H;injection H as <-.
destruct(YkP s t _ name tx(Yv item)key(proj1 M)TG Slot K Run)
as(en & fin & ret & T & Key & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Pe:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact Ptr).
assert(Field:Yj en tx(record_offset row)=Word(Yv item))
by(change(Yj(Yl en)tx(record_offset row)=Word(Yv item));rewrite Entry;exact(proj2 Slot)).
assert(Pos:Ya4S initial en hp item key)by(destruct initial;[exact Rel|exact(Yb8T s en _ _ _ Entry Rel)]).
destruct(YdKl initial en fin bs pl rows n bo arr tx log builder msg fence first owns transaction_fields row item hp key(n2w 1)ret
(YgR s en _ _ _ _ _ _ Entry Tables)BsR TxR MsgR Member Field(YhL s en hp item Entry Row)Pe Al Limit Pos Me T Key V Body)
as(stop & target & Hp & Span & Post & Addr & Size & Done & Tables' & Keep).
split;[eapply YgR;[exact Exit|exact Tables']|].
split;[exists stop,target;split;[change(Yo(Yl t)stop);rewrite Exit;exact Hp|split;[exact Span|split;[destruct initial;[exact(Yb8T fin t _ _ _ Exit Post)|exact Logic.I]|exact(conj Addr(conj Size(YhL fin t stop target Exit Done)))]]]|].
intros base bytes addr O C;change(memory(Yl t)addr=memory(Yl s)addr);rewrite Exit,<-Entry;exact(Keep base bytes addr O C).
Qed.

Theorem Yj0k {F}(s t:state 64 F)bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first(owns:word 64->N->Prop)key:
let R:=fun u=>YZ u bs tx msg fence first owns in
R s ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->YXW s tx ->w2n Yy<=w2n key ->w2n key+20<=dimword 64 ->
mapped s ->Ya s(strlit "addr")key ->evaluate(YdR 8 "addr",s)=(None,t) ->
R t /\YXW t tx.
Proof.
intros R Tables BsR TxR MsgR(hp & item & H & Slot & Row & Width)High Fit M Key Run.
destruct(YbLx s t bs pl rows n bo arr tx log builder msg fence first owns(Build_record_table 8 20 24 32) "addr" key item hp Tables BsR TxR MsgR(or_introl eq_refl)Slot H Row
ltac:(right;rewrite Width;auto)M Key Run)as(Rt & (stop & target & Hp & Span & Addr & Sz & Done) & Keep).
split;[exact Rt|exists stop,target;split;[exact Hp|split;[|exact(conj Done(eq_trans Sz Width))]]].
pose proof Tables as(h & old & fresh & warm & P & Al & Lim & BsFit & TxFit & Fence & Msg & First & _).
destruct Slot as(D & Slot);split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact D|].
rewrite Addr;unfold Yj in *;rewrite(Keep tx 72 _ TxR);[exact Slot|].
unfold YA;rewrite Yq by(pose proof(w2n_lt h);lia);lia.
Qed.

Theorem Yj0i {F}(initial:bool)(s t:state 64 F)bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first(owns:word 64->N->Prop)key:
let R:=fun u=>YZ u bs tx msg fence first owns in
R s ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->Y7S initial s tx key ->
mapped s ->Ya s(strlit "addr")key ->evaluate(YdR 8 "addr",s)=(None,t) ->
R t /\(if initial then Y7S false t tx key else YXW t tx).
Proof.
intros R Tables BsR TxR MsgR(hp & item & H & Slot & Row & Width & Pos)M Key Run.
destruct(Yj0j initial s t bs pl rows n bo arr tx log builder msg fence first owns(Build_record_table 8 20 24 32) "addr" key item hp Tables BsR TxR MsgR(or_introl eq_refl)Slot H Row
Pos M Key Run)as(Rt & (stop & target & Hp & Span & Post & Addr & Sz & Done) & Keep).
split;[exact Rt|].
assert(SlotT:Yaj t tx 8(Yv target)).
{
pose proof Tables as(h & old & fresh & warm & P & Al & Lim & BsFit & TxFit & Fence & Msg & First & _).
destruct Slot as(D & Slot);split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact D|].
rewrite Addr;unfold Yj in *;rewrite(Keep tx 72 _ TxR);[exact Slot|].
unfold YA;rewrite Yq by(pose proof(w2n_lt h);lia);lia.
}
destruct initial;exists stop,target;[exact(conj Hp(conj SlotT(conj Done(conj(eq_trans Sz Width)Post))))|exact(conj Hp(conj SlotT(conj Done(eq_trans Sz Width))))].
Qed.

Theorem YbhW {F} phase(s t:state 64 F)bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first(owns:word 64->N->Prop)key:
let R:=fun u=>YZ u bs tx msg fence first owns in
R s ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->account_key_phase phase s tx key ->mapped s ->Ya s(strlit "addr")key ->
evaluate(YdR 8 "addr",s)=(None,t) ->
R t /\(phase=true ->account_key_phase false t tx key).
Proof.
intros R Tables BsR TxR MsgR[(A & Hi & Fit)|H]M Key Run.
- destruct(Yj0k s t bs pl rows n bo arr tx log builder msg fence first owns key Tables BsR TxR MsgR A Hi Fit M Key Run)as(Rt & At).
split;[exact Rt|intros _;left;auto].
- destruct(Yj0i phase s t bs pl rows n bo arr tx log builder msg fence first owns key Tables BsR TxR MsgR H M Key Run)as(Rt & Post).
split;[exact Rt|intros ->;right;exact Post].
Qed.
End QOR.

Module Qsk.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QdV QaB Qcp QT QU QNr QRr Qg6 QQ Qn5 QKg Qab QfY Qip QJ Qac QaG QN QaO QTw Qae.

Open Scope N_scope.

Definition YeJ {F}(s:state 64 F)bs key:Prop:=
(YcB s bs /\w2n Yy<=w2n key /\w2n key+20<=dimword 64) \/
YV0 s bs key.

Local Lemma Yba1 {F}(s t:state 64 F)bs key:
Yl t=Yl s ->YeJ s bs key ->YeJ t bs key.
Proof.
intros Frame[(Linked & Lo & Hi)|Heap].
- left;exact(conj(YmT s t bs Frame Linked)(conj Lo Hi)).
- right;exact(YCK s t bs key Frame Heap).
Qed.

Local Lemma YbBG {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first key:
Yak s bs pl rows n bo arr tx log builder msg fence first ->
YeJ s bs key ->mapped s ->Ya s(strlit "addr")key ->
evaluate(YdR 8 "addr",s)=(None,t) ->YeJ t bs key.
Proof.
intros Tables[(Linked & Lo & Hi)|Heap]Map Key Run.
- left;split;[|exact(conj Lo Hi)].
exact(Y4G s t bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 8 20 24 32)"addr" key Tables Linked(or_introl eq_refl)Map Key Run).
- right.
exact(Yapz s t bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 8 20 24 32)"addr" key Tables Heap(or_introl eq_refl)Map Key Run).
Qed.

Definition YFA {F} root(start:state 64 F)(R:state 64 F->Prop):Prop:=
forall en t value,reached root start after_block_read en ->R en ->
evaluate(after_block_read,en)=(Some(panSem.Return value),t) ->R t.

Theorem YkPp {F} root(start s t:state 64 F)key ret bs pl rows n bo arr tx log builder msg fence first:
let R:=fun u=>Yak u bs pl rows n bo arr tx log builder msg fence first in
mapped start ->reached root start block_lookup_tail s ->
R s ->YeJ s bs key ->Ya s(strlit "addr")key ->
YFA root start R ->
evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->R t.
Proof.
intros R Map Visit Tables Phase Addr Witness Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(YoL _ _ s t key ret Visit(proj1 Ms)Addr Run)
as[Frame|(mark & marked & before & done_ & value & AtMark & Entry & Key & Write & Next & _ & AtWitness & Read & Exit)].
- exact(Ycd s t _ _ _ _ _ _ _ _ _ _ _ _ Frame Tables).
- assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Ms).
pose proof(Ycd s mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)as Tm.
assert(Tz:R marked).
{ destruct(Yba1 s mark bs key Entry Phase)as[(Linked & Lo & Hi)|Heap].
- exact(proj1(Y5F mark marked bs pl rows n bo arr tx log builder msg fence first
key value Tm Linked Lo Hi Mm Key Write)).
- exact(Yanh mark marked bs pl rows n bo arr tx log builder msg fence first
key value Tm Heap Mm Key Write). }
pose proof(Ycd marked before _ _ _ _ _ _ _ _ _ _ _ _ Next Tz)as Tb.
exact(Ycd done_ t _ _ _ _ _ _ _ _ _ _ _ _ Exit
(Witness before done_ ret AtWitness Tb Read)).
Qed.

Local Definition optional_tail:=Ymp(Yh guestFn_get_account_optional).

Theorem Ye1Y {F} root(start s t:state 64 F)key ret bs pl rows n bo arr tx log builder msg fence first:
let R:=fun u=>Yak u bs pl rows n bo arr tx log builder msg fence first in
mapped start ->reached root start(Yh guestFn_get_account_optional)s ->
R s ->account_key_phase true s tx key ->YeJ s bs key ->Ya s(strlit "addr")key ->
YFA root start R ->
evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->R t.
Proof.
intros R Map Visit Tables Phase Block Addr Witness Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
rewrite(proj1 installed_account_marks)in Run.
destruct(YaB(YdR 8 "addr")optional_tail s t ret eq_refl Run)as(u & Mark & Tail).
destruct(account_mark_step true s u bs pl rows n bo arr tx log builder msg fence first key
Tables Phase Ms Addr Mark)as(Ru & PhaseU).
pose proof(YbBG s u bs pl rows n bo arr tx log builder msg fence first key
Tables Block Ms Addr Mark)as BlockU.
assert(AtTail:reached root start optional_tail u).
{ rewrite(proj1 installed_account_marks)in Visit;exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Mark)). }
pose proof(path_mapped _ _ _ _ Map AtTail)as Mu.
pose proof(YCw s u key Addr Mark)as Au.
destruct(Yxt _ _ u t key ret AtTail(proj1 Mu)Au Tail)
as[Same|(mark & marked & last & value & AddrM & Entry & MarkM & AtBlock & Read & Exit)].
- exact(Ycd u t _ _ _ _ _ _ _ _ _ _ _ _ Same Ru).
- assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Mu).
pose proof(Ycd u mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Ru)as Rm.
destruct(account_mark_step false mark marked bs pl rows n bo arr tx log builder msg fence first key
Rm(account_key_phase_frame false u mark tx key Entry(PhaseU eq_refl))Mm AddrM MarkM)as(Rmark & _).
pose proof(YbBG mark marked bs pl rows n bo arr tx log builder msg fence first key
Rm(Yba1 u mark bs key Entry BlockU)Mm AddrM MarkM)as BlockZ.
exact(Ycd last t _ _ _ _ _ _ _ _ _ _ _ _ Exit
(YkPp root start marked last key value bs pl rows n bo arr tx log
builder msg fence first Map AtBlock Rmark BlockZ
(YCw mark marked key AddrM MarkM)Witness Read)).
Qed.
End Qsk.

Module QOm.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import Qauo QaB QT QU Qau Qan Qaj Qvz QQ Qab QbN QfY Qac Qag QJ Qe4 Qgh Qaa Qbf QaG QN QdY QoD QG Qad Qbo Qae Qam.

Open Scope N_scope.

Local Abbreviation optional_body := (Yh guestFn_get_account_optional).
Local Abbreviation final_account := (panLang.Return(Var Local(strlit "a"))).
Local Abbreviation empty_test := (If YpQ YfY panLang.Skip).

Local Example optional_decl:
FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(optional_body,One)).
Proof. vm_compute;reflexivity. Qed.

Theorem YgWr input ctxt initial k root scope s t ret(R:state 64 HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start root scope ->
reached root scope(Yh guestFn_get_account)s ->
R s ->
(forall u v,Yl v=Yl u ->R u ->R v) ->
(forall u,R u ->exists hp,Yo u hp /\aligned 3 hp /\w2n YF<=w2n hp<=w2n Yy) ->
(forall u v hp next,R u ->table_heap_frame u v hp next ->R v) ->
(forall en last v,reached root scope optional_body en ->R en ->
evaluate(optional_body,en)=(Some(panSem.Return v),last) ->R last) ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->R t.
Proof.
intros D start Root Visit Tables Same Heap Transfer Optional Run.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Root Visit))as Ms.
rewrite Yvf in Visit,Run.
destruct(YeE _ _ _ _ _ _ _ _ _ _ Visit Run)
as(vs & body & ls & rt & value & mid & last & Args & Lookup & Read & Get & Post & Tail & Frame & _).
pose proof(Yai s _ _ _ _ _ _ _ _(proj1 Ms)optional_decl Lookup)as ->.
assert(Tm:R mid).
{ exact(Optional _ _ _ Read(Same s(set_locals ls(dec_clock s))eq_refl Tables)Get). }
set(b:=set_var(strlit "a")value(set_locals(locals s)mid))in *.
assert(Tb:R b)by exact(Same mid b eq_refl Tm).
destruct(YaB empty_test final_account b last ret eq_refl Tail)as(u & Test & End).
apply(Same u t(eq_trans Frame(Yjk _ _ _ _ End))).
destruct(YpI _ _ _ _ Test)as[(bit & Cond & Nonzero & Empty)| ->];[|exact Tb].
assert(At:reached root scope YfY b).
{ refine(reached_child _ _ empty_test b _ _
(reached_child _ _ _ _ _ _ Post(seq_left_run _ _ _))_).
pose proof(branch_run YpQ YfY panLang.Skip b bit Cond)as Edge.
destruct(bool_decide(bit=n2w 0))eqn:Zero;[apply bool_decide_spec in Zero;contradiction|exact Edge]. }
destruct(Heap b Tb)as(hp & Ptr & Align & Low & High).
destruct(returning_empty_account_heap_frame start b u hp Map(Qau.Yad _ _ _ D)
(Yn _ _ _ _ _ _ Root At)Ptr Align High Low Empty)as(next & Alloc & _).
exact(Transfer b u hp next Tb Alloc).
Qed.




Theorem YkPi input ctxt initial k root scope s t ret bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
let R:=fun u=>Ybu u bs pl rows n bo arr tx log builder msg fence first in
reached QG.entry_call start root scope ->
reached root scope(Yh guestFn_get_account)s ->
R s ->w2n YF<=w2n bs ->
(forall en last v,reached root scope optional_body en ->R en ->
evaluate(optional_body,en)=(Some(panSem.Return v),last) ->R last) ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->R t.
Proof.
intros D start R Root Visit Live Sponge Optional Run.
refine(YgWr input ctxt initial k root scope s t ret R D Root Visit Live _ _ _ Optional Run).
- intros u v Frame;exact(Yeb u v bs pl rows n bo arr tx log builder msg fence first
(f_equal(@Yx HostMemory)Frame)(f_equal(@memaddrs 64 HostMemory)Frame)(f_equal(@be 64 HostMemory)Frame)).
- intros u Ready;destruct(proj1 Ready)as(hp & old & fresh & warm & Ptr & Align & Hi & BsFit & TxFit & Fence & Msg & First & _).
exists hp;split;[exact Ptr|split;[exact Align|lia]].
- intros u v hp next(Tables & Indexes & Floor & Links).
exact(YrL u v bs pl rows n bo arr tx log builder msg fence first hp next Tables Indexes Floor Links).
Qed.

Import Qaq.

Theorem YkPj input ctxt initial k root scope s t ret
bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
let R:=fun u=>Ybu u bs pl rows n bo arr tx log builder msg fence first in
reached QG.entry_call start root scope ->
reached root scope(Yh guestFn_get_account)s ->
R s ->w2n YF<=w2n bs ->
(forall en last v,reached root scope optional_body en ->R en ->
evaluate(optional_body,en)=(Some(panSem.Return v),last) ->
R last /\forall a,YA msg 176 a ->memory last a=memory en a) ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->
R t /\forall a,YA msg 176 a ->memory t a=memory s a.
Proof.
intros D start R Root Visit Live Sponge Optional Run.
set(P:=fun u=>R u /\forall a,YA msg 176 a ->memory u a=memory s a).
refine(YgWr input ctxt initial k root scope s t ret P D Root Visit
(conj Live(fun _ _=>eq_refl))_ _ _ _ Run).
- intros u v Frame(Ready & Old);split.
+ exact(Yeb u v bs pl rows n bo arr tx log builder msg fence first
(f_equal(@Yx HostMemory)Frame)(f_equal(@memaddrs 64 HostMemory)Frame)
(f_equal(@be 64 HostMemory)Frame)Ready).
+ intros a Own;exact(eq_trans(f_equal(fun st=>memory st a)Frame)(Old a Own)).
- intros u(Ready & Old).
destruct(proj1 Ready)as(hp & old & fresh & warm & Ptr & Align & Hi & BsFit & TxFit & Fence & Msg & First & _).
exists hp;split;[exact Ptr|split;[exact Align|lia]].
- intros u v hp next((Tables & Indexes & Floor & Links) & Old)Frame;split.
+ exact(YrL u v bs pl rows n bo arr tx log builder msg fence first hp next Tables Indexes Floor Links Frame).
+ intros a Own.
pose proof Tables as(cap & old & fresh & warm & Heap & _ & _ & _ & _ & _ & Msg & First & _).
pose proof(table_heap_before _ _ _ _ Frame)as Ptr.
unfold Yo in Ptr,Heap;rewrite Ptr in Heap;injection Heap as <-.
assert(Fit:w2n a+8<=w2n hp)by(unfold YA in Own;lia).
rewrite(table_older_words _ _ _ _ Frame a Fit);exact(Old a Own).
- intros en last v At(Ready & Old)Read.
destruct(Optional en last v At Ready Read)as(Next & Keep).
split;[exact Next|intros a Own;rewrite(Keep a Own);exact(Old a Own)].
Qed.
End QOm.

Module Q0P.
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
Import Qay QaH QT QN Qpu Qgb Qak Qa0.
Import QU QQ QY Qhz QcZ Qap Qbh Qvf QzR.
Import Qmj Qid QaJ QaF Qa7 QaY QaP.
Import Qn9 Qqs Ql4 QaX Qav QJ Qfb Qv6.
Import Qj3 QnL Qri QaM Qbu Qci Qag Qcv QAe Qkw Qbq Qa8 Qbl Qat QeK QcQ Qe7 QkI Qam.
Import Qsy.
Import alignment.
Import QtN QAX QBi Qaf Qab Qaa Qaw QbA QcK Qgn Qaj QZ QgB QiX QbF QnL QG QbK QJ.
Import SourceSemantics Parameters.
Import QAx Qqi.
Import QsY QCu QBP QAR.
Import Qa2 QcW QoL Qj4 Qcf Qbf Qbg QtZ QAM QBJ QdN QgW Qcj QiP QBD ProtectedGlobal Qcd.
Import QD4 Qeg Qzh QEV Qgg.
Import QFn QeG.
Import Qma QFg Qkl.
Import Qwg.
Import Qag.
Import QFh QjR Qgx.
Import QzG QoB QkZ QaM Qbu Qlo.
Import QCS QbV Qpd QCe Qao Qbv.
Import QBo QOY QPP Qgr QeE QaA Qar QbC Qb1 QaE.
Import Qbb Qcq Qbm QaG QarE QbW QR4 Qe0 QaT Qa9 Qa4.
Import Qoi Qar2.
Import Qjc QFy QxW Qapa QrC Qaka Ql2 Qfp.
Import Qsz.
Import QN QT QJ QG QQ QdV QbI QaO Qco QeQ Qad Qae Qac QaI QU Qaq QZ QY.
Import Qda QfJ Qf4 QfL Qhg QiA Qzl Qdk.
Import Qds QcD QfT QcT QaF QpO Qpn Qc9 Qfu.
Import Qbs QaB Qfw Qat Qtc QkX.
Import QlY Qe2 QbT Qah Qtl.
Import Parameters.
Import Qf0 QaZ Qir Qcp Qx0 Qdy.
Import Qev QfL.
Import Qbd Qam QWI QKr Qbe Qag Qaf Qab Qdl Qui QcQ QbD Qgh.
Import QLH QjW Qbc.
Import Q5C QPd.
Import QBy Qth.
Import Q1r.
Import QgJ Qf8 Q4A QbX Qaz.
Import QA0 Qbn.
Import QbQ QmT Q9M.
Import QPP QcD.
Import QxQ Qbf.
Import Qa4 Qsz.
Import QeE QYO Q39.
Import QrT.
Import Qwh.

Import QdV QaA Qbb QY QT QU QZ QaI QQ Qat QfY Qac QaG QN Qaq Qar QaO Qad Qbm QaT Qcd Qae.
Import QlY QNr Qgr Qaf3 QPs.
Import panSem.
Import QdV QaB Qcp QNr QRr Qg6 Qn5 QKg Qab QfY Qip Qac QaG QaO QTw.
Import QlY.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QG QcT.
Import QdD Qev Qco.
Import Qd4.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qfd.
Import Qe3 Qa9 Qar QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk.
Import Qa4 Qfp Qhy QbT Qaq.
Import Qb5 Qbn Qfv QdV.
Import QbX QfS Qcq.
Import Qii.
Import Qgr Qbm.

Import QcP.
Import Qas8.
Import Qavs QbA.
Import Qarm.
Import Qmy Qar4 QarG.
Import QM5 QaA.
Import Qjx QfE Qao Qcu QcA Qdw Qcm QfN QfW Qcs Qcp Qjk.
Import QgJ.
Import QDX Qrx Qip.
Import QUR QLe QzA Qa6 Qwx QBs Qb4 Qxw Qf8.
Import Qbs.
Import QPB QEH Q3A Q1N QfU.
Import QVo QiN Qap QgW Qcj Q4a Q4J QtZ QVu Q2z Q4b QsA.
Import QaG Qbf Qaz QW9 Qwh QrT QfY.
Import QKh QKg.
Import Qg6 QTw.
Import QNr QRr QN1.
Import Q5d QeR Q4c Q5n.
Import Q5t Q5N QUA.
Import Qhk QacX Qach Ql2.
Import Qaf3 Qapo QaqM QAu.
Import Parameters SourceSemantics.
Import QN QT QaR Qk2 QOC Qov Qa9 QaA QaT Qbb QlZ QZ QaI QY QaG Qar Qa4 QaO Qaq Qad Qae Qh6 Qim.
Import QaqM Qar4 Qapo QarG Qcd.
Import QN1 Qarm QKh QYO Q8H Qaf3 Qau8 QPs QfY QmP QavN Qawb.
Open Scope N_scope.
Import QOR QPs Qg6 QRr Qsk QTw QfY.

 
Theorem Yj0n {F}(s t:state 64 F)bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first(owns:word 64->N->Prop)o row r hp key value ret:
YZ s bs tx msg fence first owns ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
List.In row(owner_rows o) ->Yj s(owner_record o bs tx msg)(record_offset row)=Word(Yv r) ->
YaM s hp r ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->
YaJ5(Yv r)(array_order(table_arrays_at r))(YcT(table_arrays_at r))key hp(Yas r) ->
mapped s ->Ya s(strlit "t")(Yv r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop target,Yo t stop /\ w2n hp<=w2n stop<=w2n Yy /\
Yv target=Yv r /\Yas target=Yas r /\YaM t stop target /\
YZ t bs tx msg fence first owns /\
forall base bytes addr,owns base bytes ->YA base bytes addr ->memory t addr=memory s addr.
Proof.
intros Tables BsR TxR MsgR Member Field R H Al Limit Rel M T K V Run.
exact(YaCO s t bs pl rows n bo arr tx log builder msg fence first owns o row r hp key value ret Tables BsR TxR MsgR Member Field R H Al Limit(or_introl Rel)M T K V Run).
Qed.

Theorem Yc0D {F}(s t:state 64 F)bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first(owns:word 64->N->Prop)key ret:
let R:=fun u=>YZ u bs tx msg fence first owns in
R s ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->YcB s bs ->w2n Yy<=w2n key ->w2n key+20<=dimword 64 ->
mapped s ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
R t /\YcB t bs.
Proof.
intros R Tables BsR TxR MsgR(hp & item & Ptr & Slot & Row & Size)High Fit M K Run.
pose proof Tables as(h & old & fresh & warm & H & Al & Limit & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Rest).
unfold Yo in H;rewrite Ptr in H;injection H as <-.
destruct(Yoj s t bs(Yv item)ret(proj1 M)BG Slot Run)as(en & fin & rv & key' & Entry & Exit & Input & T & Key & V & Body).
unfold Ya in Input,K;rewrite K in Input;injection Input as <-.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Pe:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact Ptr).
assert(Field:Yj en bs 72=Word(Yv item))
by(change(Yj(Yl en)bs 72=Word(Yv item));rewrite Entry;exact(proj2 Slot)).
assert(Member:List.In YaC(block_rows++[YaC]))by(apply in_or_app;right;left;reflexivity).
destruct(YaCO en fin bs pl rows n bo arr tx log builder msg fence first owns block_fields YaC item hp key(n2w 1)rv
(YgR s en _ _ _ _ _ _ Entry Tables)BsR TxR MsgR Member Field(YhL s en hp item Entry Row)Pe Al Limit ltac:(right;rewrite Size;auto)Me T Key V Body)
as(stop & target & Hp & Span & Addr & Sz & Done & Rt & Keep).
split;[eapply YgR;[exact Exit|exact Rt]|].
apply(YmT fin t bs Exit);exists stop,target;split;[exact Hp|split;[|exact(conj Done(eq_trans Sz Size))]].
destruct Slot as(D & Slot);split;[rewrite(proj1(evaluate_invariants _ _ _ _ Body));change(memaddrs(Yl en)(bs+n2w 72)%w);rewrite Entry;exact D|].
rewrite Addr;unfold Yj in *;rewrite(Keep bs 80 _ BsR).
- change(memory(Yl en)(bs+n2w 72)%w=Word(Yv item));rewrite Entry;exact Slot.
- unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.

Theorem Yc0C {F}(s t:state 64 F)bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first(owns:word 64->N->Prop)key ret:
let R:=fun u=>YZ u bs tx msg fence first owns in
R s ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->YV0 s bs key ->
mapped s ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
R t.
Proof.
intros R Tables BsR TxR MsgR(hp & item & Ptr & Slot & Row & Size & Pos)M K Run.
pose proof Tables as(h & old & fresh & warm & H & Al & Limit & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Rest).
unfold Yo in H;rewrite Ptr in H;injection H as <-.
destruct(Yoj s t bs(Yv item)ret(proj1 M)BG Slot Run)as(en & fin & rv & key' & Entry & Exit & Input & T & Key & V & Body).
unfold Ya in Input,K;rewrite K in Input;injection Input as <-.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Pe:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact Ptr).
assert(Field:Yj en bs 72=Word(Yv item))
by(change(Yj(Yl en)bs 72=Word(Yv item));rewrite Entry;exact(proj2 Slot)).
assert(Member:List.In YaC(block_rows++[YaC]))by(apply in_or_app;right;left;reflexivity).
destruct(Yj0n en fin bs pl rows n bo arr tx log builder msg fence first owns block_fields YaC item hp key(n2w 1)rv
(YgR s en _ _ _ _ _ _ Entry Tables)BsR TxR MsgR Member Field(YhL s en hp item Entry Row)Pe Al Limit Pos Me T Key V Body)
as(stop & target & Hp & Span & Addr & Sz & Done & Rt & Keep).
eapply YgR;[exact Exit|exact Rt].
Qed.

Lemma YhW {F}(s t:state 64 F)bs key:
Yl t=Yl s ->YeJ s bs key ->YeJ t bs key.
Proof.
intros Frame[(Linked & Lo & Hi)|Heap].
- left;exact(conj(YmT s t bs Frame Linked)(conj Lo Hi)).
- right;exact(YCK s t bs key Frame Heap).
Qed.

Lemma YX0 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first key:
Yak s bs pl rows n bo arr tx log builder msg fence first ->
YeJ s bs key ->mapped s ->Ya s(strlit "addr")key ->
evaluate(YdR 8 "addr",s)=(None,t) ->YeJ t bs key.
Proof.
intros Tables[(Linked & Lo & Hi)|Heap]Map Key Run.
- left;split;[|exact(conj Lo Hi)].
exact(Y4G s t bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 8 20 24 32)"addr" key Tables Linked(or_introl eq_refl)Map Key Run).
- right.
exact(Yapz s t bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 8 20 24 32)"addr" key Tables Heap(or_introl eq_refl)Map Key Run).
Qed.

 
Theorem YiyG {F} root(start s t:state 64 F)key ret bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first(owns:word 64->N->Prop):
let RM:=fun u=>Yak u bs pl rows n bo arr tx log builder msg fence first in
let RO:=fun u=>YZ u bs tx msg fence first owns in
mapped start ->reached root start block_lookup_tail s ->
RM s ->RO s ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
YeJ s bs key ->Ya s(strlit "addr")key ->
YFA root start(fun u=>RM u /\RO u) ->
evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->RM t /\RO t.
Proof.
intros RM RO Map Visit Tables TablesO BsR TxR MsgR Phase Addr Witness Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(YoL _ _ s t key ret Visit(proj1 Ms)Addr Run)
as[Frame|(mark & marked & before & done_ & value & AtMark & Entry & Key & Write & Next & _ & AtWitness & Read & Exit)].
- exact(conj(Ycd s t _ _ _ _ _ _ _ _ _ _ _ _ Frame Tables)(YgR s t _ _ _ _ _ _ Frame TablesO)).
- assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Ms).
pose proof(Ycd s mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)as Tm.
pose proof(YgR s mark _ _ _ _ _ _ Entry TablesO)as TmO.
assert(Tz:RM marked /\RO marked).
{ destruct(YhW s mark bs key Entry Phase)as[(Linked & Lo & Hi)|Heap].
- split;[exact(proj1(Y5F mark marked bs pl rows n bo arr tx log builder msg fence first
key value Tm Linked Lo Hi Mm Key Write))|].
exact(proj1(Yc0D mark marked bs pl rows n bo arr tx log builder msg fence first owns
key value TmO BsR TxR MsgR Linked Lo Hi Mm Key Write)).
- split;[exact(Yanh mark marked bs pl rows n bo arr tx log builder msg fence first
key value Tm Heap Mm Key Write)|].
exact(Yc0C mark marked bs pl rows n bo arr tx log builder msg fence first owns
key value TmO BsR TxR MsgR Heap Mm Key Write). }
destruct Tz as(Tz & TzO).
pose proof(Ycd marked before _ _ _ _ _ _ _ _ _ _ _ _ Next Tz)as Tb.
pose proof(YgR marked before _ _ _ _ _ _ Next TzO)as TbO.
destruct(Witness before done_ ret AtWitness(conj Tb TbO)Read)as(Wd & WdO).
exact(conj(Ycd done_ t _ _ _ _ _ _ _ _ _ _ _ _ Exit Wd)(YgR done_ t _ _ _ _ _ _ Exit WdO)).
Qed.

Local Definition optional_tail:=Ymp(Yh guestFn_get_account_optional).
 
Theorem YiyH {F} root(start s t:state 64 F)key ret bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first(owns:word 64->N->Prop):
let RM:=fun u=>Yak u bs pl rows n bo arr tx log builder msg fence first in
let RO:=fun u=>YZ u bs tx msg fence first owns in
mapped start ->reached root start(Yh guestFn_get_account_optional)s ->
RM s ->RO s ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
account_key_phase true s tx key ->YeJ s bs key ->Ya s(strlit "addr")key ->
YFA root start(fun u=>RM u /\RO u) ->
evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->RM t /\RO t.
Proof.
intros RM RO Map Visit Tables TablesO BsR TxR MsgR Phase Block Addr Witness Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
rewrite(proj1 installed_account_marks)in Run.
destruct(YaB(YdR 8 "addr")optional_tail s t ret eq_refl Run)as(u & Mark & Tail).
destruct(account_mark_step true s u bs pl rows n bo arr tx log builder msg fence first key
Tables Phase Ms Addr Mark)as(Ru & PhaseU).
destruct(YbhW true s u bs pl rows n bo arr tx log builder msg fence first owns key
TablesO BsR TxR MsgR Phase Ms Addr Mark)as(RuO & _).
pose proof(YX0 s u bs pl rows n bo arr tx log builder msg fence first key
Tables Block Ms Addr Mark)as BlockU.
assert(AtTail:reached root start optional_tail u).
{ rewrite(proj1 installed_account_marks)in Visit;exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Mark)). }
pose proof(path_mapped _ _ _ _ Map AtTail)as Mu.
pose proof(YCw s u key Addr Mark)as Au.
destruct(Yxt _ _ u t key ret AtTail(proj1 Mu)Au Tail)
as[Same|(mark & marked & last & value & AddrM & Entry & MarkM & AtBlock & Read & Exit)].
- exact(conj(Ycd u t _ _ _ _ _ _ _ _ _ _ _ _ Same Ru)(YgR u t _ _ _ _ _ _ Same RuO)).
- assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Mu).
pose proof(Ycd u mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Ru)as Rm.
pose proof(YgR u mark _ _ _ _ _ _ Entry RuO)as RmO.
destruct(account_mark_step false mark marked bs pl rows n bo arr tx log builder msg fence first key
Rm(account_key_phase_frame false u mark tx key Entry(PhaseU eq_refl))Mm AddrM MarkM)as(Rmark & _).
destruct(YbhW false mark marked bs pl rows n bo arr tx log builder msg fence first owns key
RmO BsR TxR MsgR(account_key_phase_frame false u mark tx key Entry(PhaseU eq_refl))Mm AddrM MarkM)as(RmarkO & _).
pose proof(YX0 mark marked bs pl rows n bo arr tx log builder msg fence first key
Rm(YhW u mark bs key Entry BlockU)Mm AddrM MarkM)as BlockZ.
destruct(YiyG root start marked last key value bs pl rows n bo arr tx log
builder msg fence first owns Map AtBlock Rmark RmarkO BsR TxR MsgR BlockZ
(YCw mark marked key AddrM MarkM)Witness Read)as(Lm & Lo).
exact(conj(Ycd last t _ _ _ _ _ _ _ _ _ _ _ _ Exit Lm)(YgR last t _ _ _ _ _ _ Exit Lo)).
Qed.
End Q0P.

Module Qv3.
Import Qcq Qbb.
Import alignment.
Import Qbn QbI Qaz.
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
Import Qaz Qfd.
Import Qe3 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk Qa4.
Import QFq Qb5 Qbm.
Import QCt QbC Qa9 QbX.
Import QaA.
Import QcP.
Import Qaq QaG Qe0 Qk2.
Import Qbo.
Import words alignment.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import Qauo QaB QT QU Qau Qan Qaj Qvz QQ Qab QbN QfY Qac Qag QJ Qe4 Qgh Qaa Qbf QaG QN QdY QoD QG Qad Qbo Qae Qam.
Import Qaq.
Import asm.
Import Qay QaH Qpu Qgb Qak Qa0.
Import Qhz QcZ Qap Qbh Qvf QzR.
Import Qmj Qid QaJ Qa7 QaY QaP.
Import Qn9 Qqs Ql4 QaX Qav Qfb Qv6.
Import Qj3 Qri Qci Qcv QAe Qkw Qbq Qa8 Qbl QeK Qe7 QkI.
Import Qsy.
Import QtN QAX QBi Qaa Qaw QbA QcK Qgn Qaj QgB QiX QbF QnL QbK.
Import QAx Qqi.
Import QsY QCu QBP QAR.
Import Qa2 QcW QoL Qj4 Qcf Qbg QtZ QAM QBJ QdN QgW Qcj QiP QBD ProtectedGlobal.
Import QD4 Qeg Qzh QEV Qgg.
Import QFn QeG.
Import Qma QFg Qkl.
Import Qwg.

Import QFh QjR Qgx.
Import QzG QoB QkZ QaM Qbu Qlo.
Import QCS QbV Qpd QCe Qao Qbv.
Import QBo QOY QbC Qb1 QaE.
Import Qcq QarE QbW QR4 Qe0 Qa9.
Import Qoi Qar2.
Import Qjc QFy QxW Qapa QrC Qaka Ql2 Qfp.

Import QJ QG QbI Qco QeQ.
Import Qda QfJ Qf4 Qhg QiA Qzl Qdk.
Import Qds QfT QcT QaF QpO Qpn Qc9 Qfu.
Import Qbs QaB Qfw Qtc QkX.
Import Qe2 QbT Qah Qtl.
Import Qf0 QaZ Qir Qcp Qx0 Qdy.
Import Qev QfL.
Import Qbd Qam QWI QKr Qbe Qag Qaf Qab Qdl Qui QcQ QbD Qgh.
Import QLH QjW Qbc.
Import Q5C QPd.
Import QBy Qth.
Import Q1r.
Import QgJ Qf8 Q4A QbX Qaz.
Import QA0 Qbn.
Import QbQ QmT Q9M.
Import QPP QcD.
Import QxQ Qbf.
Import Qa4 Qsz.
Import QeE QYO Q39.
Import QrT.
Import Qwh.

Import QdV QaA Qbb QY QT QU QZ QaI QQ Qat QfY Qac QaG QN Qaq Qar QaO Qad Qbm QaT Qcd Qae.
Import QlY QNr Qgr Qaf3 QPs.
Import panSem.
Import QaB QT QU QQ Qn5 Qab QJ Qac QN QaO Qae.
Import QlY.
Import Qa4 Qfp Qhy QbT Qaq.
Import Qb5 Qbn Qfv QdV.
Import QbX QfS Qcq.
Import Qii.
Import Qgr Qbm.

Import Qas8.
Import Qavs QbA.
Import Qarm.
Import Qmy Qar4 QarG.
Import QM5 QaA.
Import Qjx QfE Qao Qcu QcA Qdw Qcm QfN QfW Qcs Qcp Qjk.
Import QgJ.
Import QDX Qrx Qip.
Import QUR QLe QzA Qa6 Qwx QBs Qb4 Qxw Qf8.
Import Qbs.
Import QPB QEH Q3A Q1N QfU.
Import QVo QiN Qap QgW Qcj Q4a Q4J QtZ QVu Q2z Q4b QsA.
Import QaG Qbf Qaz QW9 Qwh QrT QfY.
Import QKh QKg.
Import Qg6 QTw.
Import QNr QRr QN1.
Import Q5d QeR Q4c Q5n.
Import Q5t Q5N QUA.
Import Qhk QacX Qach Ql2.
Import Qaf3 Qapo QaqM QAu.
Import Parameters SourceSemantics.
Import QN QT QaR Qk2 QOC Qov Qa9 QaA QaT Qbb QlZ QZ QaI QY QaG Qar Qa4 QaO Qaq Qad Qae Qh6 Qim.
Import QaqM Qar4 Qapo QarG Qcd.
Import QN1 Qarm QKh QYO Q8H Qaf3 Qau8 QmP QavN Qawb.
Import QOR QPs Qg6 QRr Qsk QTw QfY.
Open Scope N_scope.
Import Qbf Qbo QOm Q0P QOR.

Lemma Yj0l {F}(s t:state 64 F)bs tx msg fence first(owns:word 64->N->Prop)hp stop:
YZ s bs tx msg fence first owns ->Yo s hp ->Yo t stop ->
aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->
YZ t bs tx msg fence first owns.
Proof.
intros(h & old & fresh & warm & H & Ah & Hi & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds)Ptr Stop Al Span BG TG Dom Byte Keep.
unfold Yo in H;rewrite Ptr in H;injection H as <-.
exists stop,old,fresh,warm;split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;lia]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yif _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;lia]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;lia]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
* split;[|split;[exact Unique|intros b len O;specialize(Bounds b len O);lia]].
apply(Yki s t hp stop _ _ Gr(proj1 Span)Dom Byte);intros r b len a I Seg[Low End].
destruct(proj1(proj1 Gr r I))as(Base & Width & Wide & Rep).
destruct(Ycu s hp _ _ _ _ Rep Base Wide b len Seg)as(_ & _ & Limit);apply Keep;lia.
Qed.
Lemma YsX {F}(s t:state 64 F)bs tx msg fence first owns hp stop:
YZ s bs tx msg fence first owns ->table_heap_frame s t hp stop ->YZ t bs tx msg fence first owns.
Proof. intros G[H E A Span B T D By W];exact(Yj0l s t bs tx msg fence first owns hp stop G H E A Span B T D By W). Qed.

 
End Qv3.

Module QavO.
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
Import QA0 Qbn.
Import QbQ QmT Q9M.
Import QfY QaG QPP Qgr QcD.
Import Qar Qbm QxQ Qbf.
Import Qa4 Qsz Qcd.
Import QYO Q39.
Import QrT.
Import Qjc QbW Ql2 QPs QxW QeE Qa9.
Import Qg6 Qbb.
Import QKh.
Import Qawl.
Import Qmy QaA.
Theorem YdjT {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:
Yak s bs pl rows n bo arr tx log builder msg fence first ->mapped s ->
evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
forall b len a,YR bs pl rows n bo arr tx log builder fence first b len ->
YA b len a ->memory t a=memory s a.
Proof.
intros G M Run.
pose proof G as(hp & old & fresh & warm & H & Al & Lim & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Block & Tx & Warm & Group & ND & Bounds).
set(row:=YaC).
assert(Member:List.In row(block_rows++[YaC]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybg s bs _ old row Block Member)as(pre & item & post & Parts & (Slot & _)).
assert(In:List.In item((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;left;rewrite Parts;apply in_elt).
destruct(Yoj s t bs(Yv item)ret(proj1 M)BG Slot Run)
as(en & fin & rv & key & Entry & Exit & Input & T & K & V & Body).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Ptr:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact H).
destruct(proj1 Group item In)as(Ready & Apart).
assert(Re:Ybb en hp item).
{ pose proof(Yki s en hp hp _ _ Group(N.le_refl _)
(f_equal(@memaddrs 64 F)Entry) (f_equal(@be 64 F)Entry)
(fun r b n a _ _ _=>f_equal(fun st:state 64 F=>memory st a)Entry))as Eg.
exact(proj1(proj1 Eg item In)). }
intros b len a Own Cell;destruct(Bounds b len Own)as(Low & Size & End).
change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry.
exact(YjU en fin hp item key(n2w 1)rv Re Ptr Lim Me T K V Body b len a Low Size End(proj1(YeZ _ _)Apart b len Own)Cell).
Qed.
End QavO.

Module QTy.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import QaA Qbb Qcq Qbn Qbf QaG Qaq Qar QaO Qad Qbm QaT Qae.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qcp QcA Qah Qau Qan Qaj Qdw QaN QawK QfE QQ Qcs Qai Qaf Qao QJ Qcm QKX QaG QN QdY QG Qad QfS Qjx QfN Qae QfW.
Import Qaq.
Import words.
Import panLang.
Import SourceSemantics.
Import QPq Qcp QT Qah QaU Qba Qjk Qbk Qcs Qdc Qaf QJ QiO QN QG Qmv QhV.
Import QVq.
Import Qcq Qbb.
Import alignment.
Import Qbn QbI Qaz.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ Qa8 Qad Qae Qao QbO.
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
Import Qaz Qfd.
Import Qe3 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk Qa4.
Import QFq Qb5 Qbm.
Import QCt QbC Qa9 QbX.
Import QaA.
Import QcP.
Import Qaq QaG Qe0 Qk2.
Import Qbo.
Import Ast HostMemory.
Import Qauo QaB QT QU Qau Qan Qaj Qvz QQ Qab QbN QfY Qac Qag QJ Qe4 Qgh Qaa Qbf QaG QN QdY QoD QG Qad Qbo Qae Qam.
Import asm.
Import Qay QaH Qpu Qgb Qak Qa0.
Import Qhz QcZ Qbh Qvf QzR.
Import Qmj Qid QaJ Qa7 QaY QaP.
Import Qn9 Qqs Ql4 QaX Qav Qfb Qv6.
Import Qj3 Qri Qci Qcv QAe Qkw Qbq Qa8 Qbl QeK Qe7 QkI.
Import Qsy.
Import QtN QAX QBi Qaa Qaw QcK Qgn Qaj QgB QiX QbF QnL QbK.
Import QAx Qqi.
Import QsY QCu QBP QAR.
Import Qa2 QcW QoL Qj4 Qcf Qbg QAM QBJ QdN QiP QBD ProtectedGlobal.
Import QD4 Qeg Qzh QEV Qgg.
Import QFn QeG.
Import Qma QFg Qkl.
Import Qwg.

Import QFh QjR Qgx.
Import QzG QoB QkZ QaM Qbu Qlo.
Import QCS QbV Qpd QCe Qbv.
Import QBo QOY QbC Qb1 QaE.
Import QarE QbW QR4 Qe0 Qa9.
Import Qoi Qar2.
Import Qjc QFy QxW Qapa QrC Qaka.

Import QG QbI Qco QeQ.
Import Qda QfJ Qf4 Qhg QiA Qzl Qdk.
Import Qds QfT QcT QaF QpO Qpn Qc9 Qfu.
Import Qfw Qtc QkX.
Import Qe2 Qah Qtl.
Import Qf0 QaZ Qir Qx0 Qdy.
Import Qev QfL.
Import Qbd Qam QWI QKr Qbe Qag Qaf Qdl Qui QcQ QbD Qgh.
Import QLH QjW Qbc.
Import Q5C QPd.
Import QBy Qth.
Import Q1r.
Import Q4A.
Import QA0.
Import QbQ QmT Q9M.
Import QPP QcD.
Import QxQ.
Import Qsz.
Import QeE QYO Q39.



Import Qbb QY QZ QaI Qat Qar Qad QaT Qcd.
Import QPs.
Import QaB QT QU QQ Qn5 Qab QJ Qac QN QaO Qae.
Import QlY.
Import Qa4 Qfp Qhy QbT Qaq.
Import Qb5 Qbn Qfv QdV.
Import QbX QfS Qcq.
Import Qii.
Import Qgr Qbm.

Import Qas8.
Import Qavs QbA.
Import Qarm.
Import Qmy Qar4 QarG.
Import QM5 QaA.
Import Qjx QfE Qao Qcu QcA Qdw Qcm QfN QfW Qcs Qcp Qjk.
Import QgJ.
Import QDX Qrx Qip.
Import QUR QLe QzA Qa6 Qwx QBs Qb4 Qxw Qf8.
Import Qbs.
Import QPB QEH Q3A Q1N QfU.
Import QVo QiN Qap QgW Qcj Q4a Q4J QtZ QVu Q2z Q4b QsA.
Import QaG Qbf Qaz QW9 Qwh QrT QfY.
Import QKh QKg.
Import Qg6 QTw.
Import QNr QRr QN1.
Import Q5d QeR Q4c Q5n.
Import Q5t Q5N QUA.
Import Qhk QacX Qach Ql2.
Import Qaf3 Qapo QaqM QAu.
Import Parameters SourceSemantics.
Import QN QT QaR Qk2 QOC Qov Qa9 QaA QaT Qbb QlZ QZ QaI QY QaG Qar Qa4 QaO Qaq Qad Qae Qh6 Qim.
Import QaqM Qar4 Qapo QarG Qcd.
Import QN1 Qarm QKh QYO Q8H Qaf3 Qau8 QmP QavN Qawb.
Import QPs Qg6 QRr Qsk QTw QfY.
Import Qbf Qbo QOm Q0P QOR.
Import extra.
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ.
Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.
Import Qg7 QfO Qcg.
Import Qaa Qlf QlQ QlR QiA Qdk QcD Qc9 Qds Qad.
Import Qlh Qh3 Qi5 Qac.
Import Qda Qf4 QiE.
Import QhT QfJ Qfu.
Import QlS QdK.
Import Qlx.
Import QlU QeQ Qhg.
Import QjT Qls.
Import QlW QlX.
Import Qlw Qe2 Qaq QfL.
Import Qdp Qd0 QbT.
Import QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qco Qnd Qo0 Qmx QlE.
Import Qud Qbs Qlm QtH QkA.
Import QbI QaI.
Import QaO.
Import QaB Qak QdR Qah QyO Qgt.
Import Qsj Qcq QBI QhU.
Import Qbb Qq8 QY.
Import QBV QBW.
Import QB4 Qbu Qci QBC Qe7 QaM QbY Qaw QbP.
Import QBu Qc8 Qef Qba Qan Qab Qdb QaS.
Import Qdo Qats Qdq.
Import QavJ QpX QpR Qpo.
Import QvF.
Import Qwb QiO Qcs Qawi QhV.
Open Scope N_scope.
Import QbZ.
Import QKX QKO QMX QPq Qv3 Q0P.

Lemma Yaa4 {F}(s t:state 64 F)bs tx msg fence first(owns:word 64->N->Prop)hp stop:
YZ s bs tx msg fence first owns ->owns(n2w 88)(w2n bs+80-88) ->Yo s hp ->Yo t stop ->
aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
YZ t bs tx msg fence first owns.
Proof.
intros(h & old & fresh & warm & H & Ah & Hi & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds)P88 Ptr Stop Al Span BG TG Dom Byte Keep.
unfold Yo in H;rewrite Ptr in H;injection H as <-.
exists stop,old,fresh,warm;split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;lia]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yif _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;lia]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;lia]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
* split;[|split;[exact Unique|intros b len O;specialize(Bounds b len O);lia]].
apply(Yki s t hp stop _ _ Gr(proj1 Span)Dom Byte);intros r b len a I Seg[Low End].
destruct(proj1 Gr r I)as((Base & Width & Wide & Rep) & Sep).
destruct(Ycu s hp _ _ _ _ Rep Base Wide b len Seg)as(FloorB & Size & Limit).
specialize(Sep _ _ b len P88 Seg);unfold YS in Sep;change(w2n(n2w 88:word 64))with 88 in Sep;apply Keep;lia.
Qed.

 
Lemma Yde9 input ctxt initial k s t ret0 lower bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first(owns:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(Yh guestFn_get_account)s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret0),t) ->lower<=clock t ->
w2n YF<=w2n bs ->owns(n2w 88)(w2n bs+80-88) ->
YFA(Yh guestFn_get_account)s
(fun u=>Yak u bs pl rows n bo arr tx log builder msg fence first /\YZ u bs tx msg fence first owns).
Proof.
intros D start Root U P Run Low Sponge P88 en last v AtW(Rm & Ro)Read.
pose proof(Qaa.Yn _ _ _ _ _ _ Root AtW)as Visit.
destruct(indexed_witness_nibble_order input ctxt initial k en D Visit)as(bs' & nib & B & Nib & Before).
pose proof Rm as(hp & old & fresh & warm & H & Al & Hi & BsTx & TxF & Fence & Msg & First & Bs & _).
rewrite Bs in B;injection B as <-.
pose proof(Ya4 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(YwJ input ctxt initial k en last lower bs hp nib v D Visit U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)
as(next & Hn & Aln & Span & BG & TG & Dom & Be & Keep).
split;[exact(Y0k en last bs pl rows n bo arr tx log builder msg fence first hp next Rm H Hn Aln Span BG TG Dom Be Keep)|].
exact(Yaa4 en last bs tx msg fence first owns hp next Ro P88 H Hn Aln Span BG TG Dom Be Keep).
Qed.
End QTy.

Module Qarb.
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
Import QJh QpM.
Import QAV QMk QMC QrW.
Import QN5.
Import Qaop QcT QfT Qtl Qas6 Qa8 Qbl QajP Qs1 Qavr QiN Qau7.
Import Qcs QfW QfN Qcp Qaiz QaL.
Import Qtg QfO QaLa Qad Qai QaI9 QBn QvL Qae.
Local Opaque guestAst Yi evaluate.
Theorem Ya1s input ctxt s0 k en st last rv nib addr base sp lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaF en ->reached YaF en after_block_read st ->
scratchStart<=w2n addr ->Yo st base ->w2n base<=w2n Yy ->
FLOOKUP(globals st)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n addr ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock last ->FLOOKUP(globals st)YaD=Some(ValWord nib) ->w2n nib+64<=w2n addr ->
evaluate(after_block_read,st)=(Some(panSem.Return rv),last) ->memory last addr=memory st addr.
Proof.
intros D start Root Sub Floor Hp Fit Sp Cap U Saved Cut Nib Below Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(Yad _ _ _ D)as Base.
pose proof(YN _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Root Sub))as C.
apply(YjH st last addr rv C);[|exact Run];split.
- intros site f xs Sem Here;unfold YbSN in Sem;apply Bool.orb_true_iff in Sem as[H|H];apply bool_decide_spec in H;subst f;intros u b ls rt r t At Prior Enter E Flow;pose proof(Yn _ _ _ _ _ _ Sub At)as Visit.
+ refine(Yepl start en u t site xs b ls rt r M Base Root Visit Here Enter E Flow(Yij addr(memory st addr))_ Prior);intros a Eq;change(a=addr)in Eq;subst;exact Floor.
+ pose proof(Yn _ _ _ _ _ _ Root Visit)as All;assert(Lane:=Yb1o start u site xs _ ls rt M Base All Here Enter).
assert(Mark:YGl site=true)by(destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];reflexivity).
pose proof(Y5Z _ _ _ _ _ _(proj1 decode_sources)eq_refl(proj1 M)All Mark)as ->.
pose proof(YwH _ _ _ _ At)as Time;rewrite Run in Time;cbn[snd]in Time.
destruct(Yfjz start st u base lower M Base U Saved(Yn _ _ _ _ _ _ Root Sub)Hp Fit At ltac:(lia))as(hp & fp & sc & Ptr & Ord & _).
assert(Arenas:YbdF(set_locals ls(dec_clock u))addr).
{ exists hp,fp,sc;split;[exact Ptr|split;[exact Ord|]].
destruct(proj2 Ptr)as(_ & S);rewrite(YhqA st u C At),Sp in S;injection S as <-;exact Cap. }
assert(Fields:YbXp(set_locals ls(dec_clock u))).
{ split;[|exact Lane];intros i e field_state val In Seen Read.
assert(Cs:code u=Yi)by exact(YN _ _(proj1 M)_ _ All).
pose proof Enter as(vs & Args & Look & Tick);pose proof(Yai _ _ _ _ _ _ _ _ _ Cs decoder_code Look)as Eq;subst b.
exact(YbIn start u field_state Yvd xs _ ls rt i e val(proj1 M)
(YZB input ctxt s0 k D)All Here Enter Seen Read). }
unfold Yl7 in *;rewrite(YckE start u t Yvd xs b ls rt r addr M Base All Here Enter Floor Arenas Fields E Flow);exact Prior.
- intros site u f xs b ls rt At Here Fixed Enter;apply bool_decide_spec in Fixed;subst f.
pose proof(proj2(Yam YaD Yq1(proj1 witness_nibble_key)_ _ _ _ C(proj2 witness_nibble_key)At))as G.
apply(Yd5S st u site xs b ls rt nib addr C At Here Enter);[rewrite G;exact Nib|exact Below].
Qed.
End Qarb.

Module Qaia.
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
Import QA0 Qbn.
Import QbQ QmT Q9M.
Import QfY QaG QPP Qgr QcD.
Import Qar Qbm QxQ Qbf.
Import Qa4 Qsz Qcd QaA.
Import QYO Q39.
Import QrT.
Import Qjc QbW Qmy QPs QxW QeE Qa9.
Import Qg6 Qbb.
Import QKh.
Import Qawl.
Import Ql2.
Theorem YaiP {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:
Yak s bs pl rows n bo arr tx log builder msg fence first ->mapped s ->
evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
(forall k,List.In k Ywm ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
exists stop,Yo t stop /\w2n stop<=w2n Yy.
Proof.
intros G M Run.
pose proof G as(hp & old & fresh & warm & H & Al & Lim & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Block & Tx & Warm & Group & ND & Bounds).
set(row:=YaC).
assert(Member:List.In row(block_rows++[YaC]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybg s bs _ old row Block Member)as(pre & item & post & Parts & (Slot & _)).
destruct(Yoj s t bs(Yv item)ret(proj1 M)BG Slot Run)
as(en & fin & rv & key & Entry & Exit & Input & T & K & V & Body).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Ptr:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact H).
destruct(Yoy en fin hp rv Me Ptr Al Lim Body)as(Gl & stop & Hp & _ & _ & Fit).
split.
- intros k In;change(FLOOKUP(globals(Yl t))k=FLOOKUP(globals(Yl s))k);rewrite Exit,<-Entry;exact(Gl k In).
- exists stop;split;[change(Yo(Yl t)stop);rewrite Exit;exact Hp|exact Fit].
Qed.
End Qaia.

Module Qawq.
Import QEH QM5 QaA.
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
Import QDX Qrx Qip.
Import QcP.
Import QLe QEH QfN QfW QabI QiN QfU Qaq.
Import QKO QaG Qg6 Qwh QrT QfY.
Import QKh QeR QarH QatV.
Import Qarb Qaqv Qaia Ql2.
Local Opaque guestAst Yi evaluate.
Import QV8.
Theorem YksG {scope:prog 64} input ctxt s0 k sys en st last target rv addr sp lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys scope en ->reached scope en block_lookup_tail st ->
Yak st bs pl rows n bo arr tx log builder msg fence first ->Ya st(strlit "addr")target ->
FLOOKUP(globals st)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n addr ->scratchStart<=w2n addr ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->memory last addr=memory st addr.
Proof.
intros D start Sys Active Site Tables Key Sp Cap Floor U P Cut Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(Yn _ _ _ _ _ _ Sys Active)as Root.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root Site))as Ms.
destruct(YoL _ _ st last target rv Site(proj1 Ms)Key Run)
as[Eq|(m & fin & before & done_ & v & AtMark & Entry & K & Mark & Next & _ & AtW & Read & Exit)].
- exact(f_equal(fun s=>memory s addr)Eq).
- pose proof(Ycd st m _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)as Re.
assert(Me:mapped m)by(change(mapped(Yl m));rewrite Entry;exact Ms).
pose proof(YazT m fin bs pl rows n bo arr tx log builder msg fence first v Re Me Mark addr Floor)as MarkHigh.
destruct(YaiP m fin bs pl rows n bo arr tx log builder msg fence first v Re Me Mark)as(Gl & h & H & Fit).
assert(Hb:Yo before h)by(change(Yo(Yl before)h);rewrite Next;exact H).
assert(G:forall k,List.In k Ywm ->FLOOKUP(globals before)k=FLOOKUP(globals st)k).
{ intros key In;change(FLOOKUP(globals(Yl before))key=FLOOKUP(globals(Yl st))key);rewrite Next,<-Entry;exact(Gl key In). }
pose proof(Yn _ _ _ _ _ _ Active AtW)as Wsys.
destruct(Yac9 input ctxt s0 k sys after_block_read before D Sys Wsys)as(owner & nib & B & Nib & Nlo).
pose proof Tables as(hp & old & fresh & warm & Hp & Al & Lim & BsFit & TxFit & F0 & F1 & First & BG & _).
rewrite(G(strlit "bs") (or_introl eq_refl)),BG in B;injection B as <-.
pose proof(YaN _ _ _ _ Wsys)as Time;rewrite Read in Time;cbn[snd]in Time.
assert(S:FLOOKUP(globals before)(strlit "scratch_ptr")=Some(ValWord sp))by(rewrite G;[exact Sp|unfold Ywm;cbn[List.map List.In];tauto]).
pose proof(YadZ input ctxt s0 k before done_ rv nib addr h sp lower D(Yn _ _ _ _ _ _ Root AtW)Floor Hb Fit S Cap U P ltac:(lia)Nib ltac:(change(w2n Yy)with scratchStart in Lim;lia)Read)as W.
change(memory(Yl last)addr=memory(Yl st)addr);rewrite Exit,<-Entry;change(memory done_ addr=memory m addr).
rewrite W;change(memory(Yl before)addr=memory m addr);rewrite Next;exact MarkHigh.
Qed.
End Qawq.

Module Qatj.
Import QEH QM5 QaA.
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
Import QDX Qrx Qip.
Import QUR QLe QzA Qa6 Qwx QBs Qb4 Qxw Qf8.
Import Qbs.
Import QcP.
Import QPB QEH Q3A Q1N QfU.
Import QVo QiN Qap QgW Qcj Q4a Q4J QtZ QVu Q2z Q4b QsA.
Import QaG Qbf Qaz QW9 Qwh QrT QfY.
Import QKh QKg.
Import Qg6 QTw.
Import QNr QRr QN1.
Import Q5d QeR Q4c Q5n.
Import Q5t Q5N QUA.
Import Qhk QacX Qach Ql2.
Local Opaque guestAst Yi evaluate.
Definition account_key_phase {F}(initial:bool)(s:state 64 F)tx key:=
(YXW s tx /\w2n Yy<=w2n key /\w2n key+20<=dimword 64) \/Y7S initial s tx key.
Lemma account_key_phase_frame {F} phase(s t:state 64 F)tx key:Yl t=Yl s ->
account_key_phase phase s tx key ->account_key_phase phase t tx key.
Proof. intros E[(A & Hi & Fit)|H];[left;exact(conj(Y0B s t tx E A)(conj Hi Fit))|right;exact(YJd phase s t tx key E H)]. Qed.
Theorem account_mark_step {F} phase(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first key:
let R:=fun u=>Yak u bs pl rows n bo arr tx log builder msg fence first in
R s ->account_key_phase phase s tx key ->mapped s ->Ya s(strlit "addr")key ->
evaluate(YdR 8 "addr",s)=(None,t) ->
R t /\(phase=true ->account_key_phase false t tx key).
Proof.
intros R Tables[(A & Hi & Fit)|H]M Key Run.
- destruct(Yarr s t bs pl rows n bo arr tx log builder msg fence first key Tables A Hi Fit M Key Run)as(Rt & At).
split;[exact Rt|intros _;left;auto].
- destruct(Yang phase s t bs pl rows n bo arr tx log builder msg fence first key Tables H M Key Run)as(Rt & Post).
split;[exact Rt|intros ->;right;exact Post].
Qed.
Import QV8 Qawq.
Theorem YeWd {scope:prog 64} input ctxt s0 k sys en mark after result target rv addr sp lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys scope en ->
reached scope en(Ymp(Yh guestFn_get_account_optional))after ->
Yak mark bs pl rows n bo arr tx log builder msg fence first ->account_key_phase true mark tx target ->
mapped mark ->Ya mark(strlit "addr")target ->evaluate(YdR 8 "addr",mark)=(None,after) ->
FLOOKUP(globals mark)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n addr ->scratchStart<=w2n addr ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
evaluate(Ymp(Yh guestFn_get_account_optional),after)=(Some(panSem.Return rv),result) ->
memory result addr=memory mark addr.
Proof.
intros D start Sys Active After R Phase M Key Mark Sp Cap Floor U P Time Tail.
pose proof(account_mark_step true mark after bs pl rows n bo arr tx log builder msg fence first target R Phase M Key Mark)as(Ra & Next).
pose proof(YalE mark after bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target R(or_introl eq_refl)M Key Mark addr Floor)as H1.
pose proof(YaeJ mark after bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target R(or_introl eq_refl)M Key Mark)as G1.
assert(Slot:List.In(strlit "scratch_ptr")Ywm)by(unfold Ywm;cbn[List.map List.In];tauto).
assert(Ka:Ya after(strlit "addr")target)by(destruct(YcW mark after None _ _ Mark)as(pc & ls & sh & v & fin & En & Ev & Eq & Names);unfold Ya;rewrite Names;exact Key).
assert(Ms:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(Qaj.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _(path_mapped _ _ _ _ Ms Sys)Active)After)as Ma.
destruct(Yxt _ _ after result target rv After(proj1 Ma)Ka Tail)as[Hit|(m & z & last & v & K2 & Fm & Write & Where & Read & Final)].
- rewrite <-H1;exact(f_equal(fun s=>memory s addr)Hit).
- assert(M2:mapped m)by(change(mapped(Yl m));rewrite Fm;exact Ma).
pose proof(Ycd after m _ _ _ _ _ _ _ _ _ _ _ _ Fm Ra)as Rm.
destruct(account_mark_step false m z bs pl rows n bo arr tx log builder msg fence first target Rm(account_key_phase_frame false after m tx target Fm(Next eq_refl))M2 K2 Write)as(Rz & _).
pose proof(YalE m z bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target Rm(or_introl eq_refl)M2 K2 Write addr Floor)as H2.
pose proof(YaeJ m z bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target Rm(or_introl eq_refl)M2 K2 Write)as G2.
assert(Sz:FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord sp)).
{ rewrite G2 by exact Slot;change(FLOOKUP(globals(Yl m))(strlit "scratch_ptr")=Some(ValWord sp));rewrite Fm;change(FLOOKUP(globals after)(strlit "scratch_ptr")=Some(ValWord sp));rewrite G1 by exact Slot;exact Sp. }
assert(K3:Ya z(strlit "addr")target)by(destruct(YcW m z None _ _ Write)as(pc & ls & sh & w & fin & En & Ev & Eq & Names);unfold Ya;rewrite Names;exact K2).
pose proof(YksG input ctxt s0 k sys en z last target v addr sp lower bs pl rows n bo arr tx log builder msg fence first D Sys Active Where Rz K3 Sz Cap Floor U P Time Read)as Hb.
rewrite <-H1;change(memory(Yl result)addr=memory(Yl after)addr);rewrite Final,<-Fm;change(memory last addr=memory m addr);now rewrite Hb,H2.
Qed.
End Qatj.

Module Q1v.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qc9 QHY QLC.
Import Qa0 Qex.
Import Q7t.
Import QajA QwH.
Import alignment.
Import Qki Q2i QagC Q2w Qjd Qk3.
Import Q0N Qak1 QxH Qdx QnG QnO QHY.
Import QOA Q00.
Lemma YbTS {F} (s t:state 64 F)tab next size stride keys nodes order pos cap value ret :
mapped s -> Ya s(strlit "t")tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Ydj s tab(n2w 0)next cap stride -> w2n next<=cap -> w2n pos<cap ->
Yml s tab keys nodes order pos size stride cap ->
evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
forall a,(w2n a+8<=w2n keys+w2n next*stride \/w2n keys+w2n next*stride+size<=w2n a) ->~YTo nodes next a ->a<>Ye8 order pos ->
a<>(tab+n2w 24)%w ->a<>(tab+n2w 64)%w ->memory t a=memory s a.
Proof.
intros M T V Head Ix P Layout0 Run.
pose proof Layout0 as(Ranges & Dist & Stride & Width & Fit & KeyRoom & Len & Str & K & N & Count & O).
pose proof Ranges as(_ & NodeRoom & _).
assert(Small:cap+2<dimword 64)by lia.
rewrite Y3K in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & id & z & fin & A & L & Node & Tail & ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A;injection A as <-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_node")=Some([(strlit "t",One)],(Yh guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set(entry:=st)in * end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.

assert(H:YC0 entry tab next(n2w cap))by(intros off w Case;apply Head;destruct Case as[Eq|[Eq|Eq]];auto).
assert(Ixw:w2n next<=w2n(n2w cap:word 64))by(rewrite w2n_n2w,N.mod_small by lia;exact Ix).
destruct(YaiE entry z tab next(n2w cap)id eq_refl H Ixw Node)as(-> & Changed & Outside).
assert(Cp:code pre=Yi)by(change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yav;[discriminate|exact T]).
assert(Vp:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
assert(Dz:memaddrs pre=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Node)).
assert(Post:forall off w,off+8<=88 -> off<>64 -> Yaj s tab off w -> Yaj pre tab off w).
{ intros off w B Diff[Dom Old];split;[rewrite Dz;exact Dom|].
change(memory z(tab+n2w off)%w=panSem.Word w);rewrite Outside;[exact Old|].
intro Eq;apply Ydg in Eq;[lia|change(off<18446744073709551616);lia|reflexivity]. }
assert(LayoutP:Yml pre tab keys nodes order pos size stride cap).
{ unfold Yml;repeat first[assumption|solve[eapply Post;[lia|discriminate|assumption]]|split|lia]. }
intros a Above Out Entry CountDist AllocDist;transitivity(memory pre a);[|exact(Outside a AllocDist)].
exact(YhCz pre fin tab next size stride keys nodes order pos cap value ret Cp Tp(YaS _ _ _)Vp Ix ltac:(lia)LayoutP Tail a Above Out Entry CountDist).
Qed.
End Q1v.

Module Q2n.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea.
Import QaI QuM.
Import QnO QwW.
Import Qc9.
Import QMs.
Import QHY QsO Qdl QcD QmM Qac.
Import Qr4.
Import QwX QanN QkX.
Import QwH Qd0 QbD Q1v QOA QaL QcQ.
Definition YcQF(tab keys nodes order idx pos:word 64)(size stride:N):footprint:=fun a=>
(w2n keys+w2n idx*stride<w2n a+8 /\w2n a<w2n keys+w2n idx*stride+size) \/YTo nodes idx a \/a=Ye8 order pos \/
exists i,List.In i[24;56;64] /\a=(tab+n2w i)%w.
Lemma YiMI {F} (s t:state 64 F)tab idx size stride keys nodes order pos cap value ret:
mapped s -> Ya s(strlit "t")tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Ydj s tab(n2w 0)idx cap stride -> w2n idx<=cap -> w2n pos<cap ->
Yml s tab keys nodes order pos size stride cap ->
evaluate(YrW,s)=(Some(panSem.Return ret),t) -> Yva(YcQF tab keys nodes order idx pos size stride)(memory s)(memory t).
Proof.
intros M T V Head Ix Bound Layout Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & val & z & u & A & L & Call & Tail & ->).

pose proof(Yox _ _ _ _ _ _ _ _ _ _ _ _ _ Run A L Call)as Shape.
cbn[extra.OPT_MMAP eval]in A;rewrite T,V in A;destruct(FLOOKUP(locals s)(strlit "key"));[injection A as <-|discriminate].
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L.
rewrite(proj1 M),Fn in L.
destruct(_ && _)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
destruct(Ye4 val Shape)as(w & ->);lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
assert(Tp:Ya pre(strlit "t")tab)by(apply Yav;[discriminate|exact T]).
destruct(YcM _ _ _ _ _ _ Tail)as(post & Put & End).
destruct(YbE pre post _(Var Local(strlit "nl"))_ _(Ybc pre _ _(n2w 56)Tp) (YaS _ _ _)Put)as(_ & _ & Else).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as <- <-|discriminate].
intros cell Apart;change(memory post cell=memory s cell);rewrite Else.
- apply(YbTS entry z tab idx size stride keys nodes order pos cap value _ M eq_refl eq_refl Head Ix Bound Layout Call).
+ destruct(N.le_gt_cases(w2n cell+8)(w2n keys+w2n idx*stride));[now left|right;apply NNPP;intro No;apply Apart;left;lia].
+ intro X;apply Apart;right;now left.
+ intro X;apply Apart;right;right;now left.
+ intro X;apply Apart;right;right;right;exists 24;split;[cbn;auto|exact X].
+ intro X;apply Apart;right;right;right;exists 64;split;[cbn;auto|exact X].
- intro X;apply Apart;right;right;right;exists 56;split;[cbn;auto|exact X].
Qed.
Theorem Ydtx {F} (s t:state 64 F)tab idx size stride keys nodes order pos cap value ret:
mapped s -> Ya s(strlit "t")tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Yd5 s tab -> Ydj s tab(n2w 0)idx cap stride -> w2n idx<=cap -> w2n pos<cap ->
Yml s tab keys nodes order pos size stride cap ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) -> Yva(YcQF tab keys nodes order idx pos size stride)(memory s)(memory t).
Proof.
intros M T V Empty Head Ix Bound Layout Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len & last1 & _ & R1 & ->).
destruct(returned_decl _ _ _ _ _ _ _ R1)as(str & last2 & _ & R2 & ->).
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in * end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ya8 _ _ _ _ _ _ _ _ R2)as(vs & b & ls & rt & val & z & u & A & L & Call & Tail & ->);clear Run R1 R2.
cbn[extra.OPT_MMAP eval]in A;rewrite Tb in A;destruct(FLOOKUP(locals before)(strlit "key"));[injection A as <-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
pose proof(Yavo entry z tab val eq_refl Empty Call)as ->.
pose proof(YzV entry z _(proj1 M)Call)as Frame.
assert(Mem:memory z=memory s)by exact(f_equal(@memory 64 F)Frame).
assert(Gl:globals z=globals s)by exact(f_equal(@globals 64 F)Frame).
pose proof(proj1(evaluate_invariants _ _ _ _ Call))as Dom;change(memaddrs z=memaddrs s)in Dom.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(kptr & fin & _ & Branch & ->).
lazymatch type of Branch with evaluate(_,?st)=_=>set(st0:=st)in * end.
assert(T0:Ya st0(strlit "t")tab)by(unfold st0,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Tb).
assert(V0:FLOOKUP(locals st0)(strlit "value")=Some(Val value))by(unfold st0,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Zero:Ya st0(strlit "leaf") (n2w 0))by(unfold st0,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(G:eval st0 Ym6=Some(ValWord(n2w 1)))by(cbn[Ym6 eval];rewrite Zero;reflexivity).
lazymatch type of Branch with evaluate(Seq _ ?other,_) = _ => change(evaluate(Seq(If Ym6 YrW panLang.Skip)other,st0)=(Some(panSem.Return ret),fin))in Branch end.
rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Branch;cbn[evaluate_body]in Branch;rewrite G in Branch.
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Branch.
destruct(evaluate(YrW,st0))as[[r|]finish]eqn:R;[injection Branch as -> ->|exact(False_ind _(YaA8 st0 finish R))].
assert(Head0:Ydj st0 tab(n2w 0)idx cap stride)by(unfold Ydj,Yj;change(memaddrs st0)with(memaddrs z);change(memory st0)with(memory z);rewrite Dom,Mem;exact Head).
assert(Layout0:Yml st0 tab keys nodes order pos size stride cap)by
(change(Yml z tab keys nodes order pos size stride cap);unfold Yml,Yaj,Yj;rewrite Dom,Mem;exact Layout).
intros cell Apart;change(memory fin cell=memory s cell);rewrite <-Mem.
exact(YiMI st0 fin tab idx size stride keys nodes order pos cap value ret(YP _ entry _ _ Call M)T0 V0 Head0 Ix Bound Layout0 R cell Apart).
Qed.
End Q2n.

Module QwF.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea.
Import QaI QuM.
Import QnO QwW.
Import Qc9.
Import QMs.
Import QHY QsO Qdl QcD QmM Qac.
Import Qr4.
Import QwX QanN QkX.
Import QwH Qd0 QbD Q1v QOA QcQ.
Import Q2n Q00 QaoI Qaq QaL Qat.
Import Parameters.
Definition Yrn(tab keys nodes ord parent:word 64)stride cap:=
scratchStart<=w2n ord /\ w2n ord+(cap+1)*8<=w2n nodes /\w2n nodes+(cap+1)*32<=w2n keys /\
w2n keys+(cap+1)*stride<=w2n tab /\w2n tab+88<=w2n parent.
Lemma YdTg tab keys nodes ord parent stride cap:
Yrn tab keys nodes ord parent stride cap ->
YbqH tab nodes ord cap /\YS tab 88 keys((cap+1)*stride).
Proof. intros(_ & O & N & K & H);pose proof(w2n_lt parent);unfold YbqH,YS;repeat split;lia. Qed.
Lemma Yg2S tab keys nodes ord parent idx pos size stride cap:
Yrn tab keys nodes ord parent stride cap ->w2n idx<=cap ->w2n pos<=cap ->size<=stride ->
forall a,YcQF tab keys nodes ord idx pos size stride a ->
scratchStart<w2n a+8 /\w2n a<w2n parent.
Proof.
intros(Low & O & N & K & H)I J Len a[Copy|[Node|[->|(i & In & ->)]]];pose proof(w2n_lt parent)as Big.
- split;nia.
- destruct Node as(i & In & ->);assert(Small:i<=24)by(destruct In as[<-|[<-|[<-|[<-|[]]]]];lia).
assert(Fit:w2n(n2w i:word 64)=i)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
rewrite(YqO _ _ _ cap),Fit by(try rewrite Fit;lia);lia.
- rewrite YagQ,Yq by lia;lia.
- destruct In as[<-|[<-|[<-|[]]]];rewrite Yq by lia;lia.
Qed.
Theorem Yk3P {F}(s t:state 64 F)tab keys nodes ord parent idx pos key value ret cap:
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
Yrn tab keys nodes ord parent 24 cap ->
Yd5 s tab ->Ydj s tab(n2w 0)idx cap 24 ->w2n idx<=cap ->w2n pos<cap ->
Yaj s tab 0(n2w 20) ->Yaj s tab 8(n2w 24) ->Yaj s tab 32 keys ->
Yaj s tab 40 nodes ->Yaj s tab 24 pos ->Yaj s tab 48 ord ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall P:footprint,(forall a,P a ->w2n a+8<=scratchStart \/w2n parent<=w2n a) ->
exists W,Yh8 P W /\Yva W(memory s)(memory t).
Proof.
intros M T Key V Layout Root Head I J Len Str Keys Nodes Count Ord Run P Band.
exists(YcQF tab keys nodes ord idx pos 20 24);split.
- intros a Read W;destruct(Yg2S tab keys nodes ord parent idx pos 20 24 cap Layout I ltac:(lia)ltac:(lia)a W);destruct(Band a Read);lia.
- apply(Ydtx s t tab idx 20 24 keys nodes ord pos cap(panSem.Word value)ret M T V Root Head I J);[|exact Run].
destruct(YdTg _ _ _ _ _ _ _ Layout)as(Ranges & Apart);pose proof Layout as(_ & _ & _ & K & _).
unfold Yml;split;[exact Ranges|split;[exact Apart|]];repeat first[exact Len|exact Str|exact Keys|exact Nodes|exact Count|exact Ord|split|solve[change(dimword 64)with 18446744073709551616;lia]|solve[pose proof(w2n_lt tab);lia]|lia].
Qed.
End QwF.

Module QbGp.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea.
Import QaI QuM.
Import QnO QwW.
Import Qc9.
Import QMs.
Import QHY QsO Qdl QcD QmM Qac.
Import Qr4.
Import QwX QanN QkX.
Import QwH Qd0 QbD Q1v QOA QaL QcQ.
Import Q00 Qabh QgP QaoI.
Definition YazH {F}(s:state 64 F)tab idx size stride keys nodes order pos cap:=
Yml s tab keys nodes order(pos+n2w 1)%w size stride cap /\
Ydj s tab(n2w 0) (idx+n2w 1)%w cap stride /\Yj s tab 56=panSem.Word idx /\
Ykm s nodes idx 24(n2w size*n2w 8)%w /\ memory s(Ye8 order pos)=panSem.Word idx.
Lemma YiMJ {F} (s t:state 64 F)tab idx size stride keys nodes order pos cap value ret:
mapped s -> Ya s(strlit "t")tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Ydj s tab(n2w 0)idx cap stride -> w2n idx<=cap -> w2n pos<cap ->
Yml s tab keys nodes order pos size stride cap ->
evaluate(YrW,s)=(Some(panSem.Return ret),t) -> YazH t tab idx size stride keys nodes order pos cap.
Proof.
intros M T V Head Ix Bound Layout Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & val & z & u & A & L & Call & Tail & ->).

cbn[extra.OPT_MMAP eval]in A;rewrite T,V in A;destruct(FLOOKUP(locals s)(strlit "key"));[injection A as <-|discriminate].
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L.
rewrite(proj1 M),Fn in L.
destruct(_ && _)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
destruct(Ya43 entry z tab idx size stride keys nodes order pos cap value val M eq_refl eq_refl Head Ix Bound Layout Call)as(Tag & Ord & -> & Gl & Hd & Lay).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
assert(Tp:Ya pre(strlit "t")tab)by(apply Yav;[discriminate|exact T]).
destruct(YcM _ _ _ _ _ _ Tail)as(post & Put & End).
destruct(YbE pre post _(Var Local(strlit "nl"))_ _(Ybc pre _ _(n2w 56)Tp) (YaS _ _ _)Put)as(_ & New & Else).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as <- <-|discriminate End].
pose proof(proj1(evaluate_invariants _ _ _ _ Put))as Dom.
assert(Keep:forall off w,off<88 ->off<>56 ->Yaj z tab off w ->Yaj post tab off w).
{ intros off w B D[Valid Old];split;[rewrite Dom;exact Valid|unfold Yj;rewrite Else;[exact Old|]].
intro Eq;apply Ydg in Eq;[contradiction|change(dimword 64)with 18446744073709551616;lia|reflexivity]. }
change(YazH post tab idx size stride keys nodes order pos cap).
destruct Lay as(Ranges & Apart & Stride & Width & Fit & KeyRoom & Len & Str & K & N & Count & O).
destruct(YaUY tab nodes order cap idx pos Ranges Ix ltac:(lia))as(NH & OH & _).
split;[unfold Yml;repeat first[assumption|solve[eapply Keep;[reflexivity|discriminate|assumption]]|split]|].
split;[intros off w Case;apply Keep;[destruct Case as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];reflexivity|destruct Case as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];discriminate|apply Hd;exact Case]|].
split;[exact New|split].
- destruct Tag as(Link & In);split;[unfold Yfa;rewrite Else;[exact Link|intro Eq;apply(NH 56(n2w 24)ltac:(reflexivity)ltac:(reflexivity));symmetry;exact Eq]|rewrite Dom;exact In].
- rewrite Else;[exact Ord|intro Eq;apply(OH 56 ltac:(reflexivity));symmetry;exact Eq].
Qed.
Theorem YfTh {F} (s t:state 64 F)tab idx size stride keys nodes order pos cap value ret:
mapped s -> Ya s(strlit "t")tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Yd5 s tab -> Ydj s tab(n2w 0)idx cap stride -> w2n idx<=cap -> w2n pos<cap ->
Yml s tab keys nodes order pos size stride cap ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) -> YazH t tab idx size stride keys nodes order pos cap.
Proof.
intros M T V Empty Head Ix Bound Layout Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len & last1 & _ & R1 & ->).
destruct(returned_decl _ _ _ _ _ _ _ R1)as(str & last2 & _ & R2 & ->).
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in * end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ya8 _ _ _ _ _ _ _ _ R2)as(vs & b & ls & rt & val & z & u & A & L & Call & Tail & ->);clear Run R1 R2.
cbn[extra.OPT_MMAP eval]in A;rewrite Tb in A;destruct(FLOOKUP(locals before)(strlit "key"));[injection A as <-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
pose proof(Yavo entry z tab val eq_refl Empty Call)as ->.
pose proof(YzV entry z _(proj1 M)Call)as Frame.
assert(Mem:memory z=memory s)by exact(f_equal(@memory 64 F)Frame).
assert(Gl:globals z=globals s)by exact(f_equal(@globals 64 F)Frame).
pose proof(proj1(evaluate_invariants _ _ _ _ Call))as Dom;change(memaddrs z=memaddrs s)in Dom.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(kptr & fin & _ & Branch & ->).
lazymatch type of Branch with evaluate(_,?st)=_=>set(st0:=st)in * end.
assert(T0:Ya st0(strlit "t")tab)by(unfold st0,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Tb).
assert(V0:FLOOKUP(locals st0)(strlit "value")=Some(Val value))by(unfold st0,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Zero:Ya st0(strlit "leaf") (n2w 0))by(unfold st0,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(G:eval st0 Ym6=Some(ValWord(n2w 1)))by(cbn[Ym6 eval];rewrite Zero;reflexivity).
lazymatch type of Branch with evaluate(Seq _ ?other,_) = _ => change(evaluate(Seq(If Ym6 YrW panLang.Skip)other,st0)=(Some(panSem.Return ret),fin))in Branch end.
rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Branch;cbn[evaluate_body]in Branch;rewrite G in Branch.
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Branch.
destruct(evaluate(YrW,st0))as[[r|]finish]eqn:R;[injection Branch as -> ->|exact(False_ind _(YaA8 st0 finish R))].
assert(Head0:Ydj st0 tab(n2w 0)idx cap stride)by(unfold Ydj,Yj;change(memaddrs st0)with(memaddrs z);change(memory st0)with(memory z);rewrite Dom,Mem;exact Head).
assert(Layout0:Yml st0 tab keys nodes order pos size stride cap)by
(change(Yml z tab keys nodes order pos size stride cap);unfold Yml,Yaj,Yj;rewrite Dom,Mem;exact Layout).
exact(YiMJ st0 fin tab idx size stride keys nodes order pos cap value ret(YP _ entry _ _ Call M)T0 V0 Head0 Ix Bound Layout0 R).
Qed.
End QbGp.

Module Qxo.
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
Import Qk9 Qbji QwH QuL Qea Qd0 QY QZ Qad QQ QU QaL QN QT QaI QOA Q1v Qds.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 
Definition Ysv(a base:word 64)len:=w2n a+8<=w2n base \/w2n base+len<=w2n a.
Definition YEm(a tab keys nodes order:word 64)stride cap:=
Ysv a tab 88 /\Ysv a keys((cap+1)*stride) /\Ysv a nodes((cap+1)*32) /\Ysv a order((cap+1)*8).
Definition Y4z(tab keys nodes order:word 64)stride cap:=
w2n tab+88<=dimword 64 /\w2n keys+(cap+1)*stride<=dimword 64 /\w2n nodes+(cap+1)*32<=dimword 64 /\w2n order+(cap+1)*8<=dimword 64.
Lemma Ybsr(a tab:word 64)off:off+8<=88 ->w2n tab+88<=dimword 64 ->Ysv a tab 88 ->a<>(tab+n2w off)%w.
Proof.
intros O R S E;subst a;unfold Ysv in S;rewrite Yq in S by lia;lia.
Qed.
Lemma node_field_unsigned'(nodes i:word 64)cap off:w2n nodes+(cap+1)*32<=dimword 64 ->w2n i<=cap ->off<32 ->
w2n(YbJ nodes i(n2w off))=w2n nodes+w2n i*32+off.
Proof.
intros R I O;change(dimword 64)with 18446744073709551616 in R.
unfold YbJ,word_add,word_mul;rewrite !w2n_n2w;change(dimword 64)with 18446744073709551616.
rewrite(N.mod_small 32)by lia;rewrite(N.mod_small off)by lia.
rewrite(N.mod_small(w2n i*32))by lia;rewrite(N.mod_small(w2n i*32+off))by lia;rewrite N.mod_small by lia;lia.
Qed.
Lemma order_slot_unsigned'(order pos:word 64)cap:w2n order+(cap+1)*8<=dimword 64 ->w2n pos<=cap ->
w2n(Ye8 order pos)=w2n order+w2n pos*8.
Proof.
intros R I;change(dimword 64)with 18446744073709551616 in R.
unfold Ye8,word_add,word_mul;rewrite !w2n_n2w;change(dimword 64)with 18446744073709551616.
rewrite(N.mod_small 8)by lia;rewrite(N.mod_small(w2n pos*8))by lia;rewrite N.mod_small by lia;lia.
Qed.
Lemma YcYY(a nodes i:word 64)cap off:w2n i<=cap ->off+8<=32 ->w2n nodes+(cap+1)*32<=dimword 64 ->
Ysv a nodes((cap+1)*32) ->a<>YbJ nodes i(n2w off).
Proof. intros I O R S E;subst a;unfold Ysv in S;rewrite(node_field_unsigned' nodes i cap off R I ltac:(lia))in S;lia. Qed.
Lemma Ya5q(a nodes i:word 64)cap:w2n i<=cap ->w2n nodes+(cap+1)*32<=dimword 64 ->
Ysv a nodes((cap+1)*32) ->~YTo nodes i a.
Proof. intros I R S(k & In & E);apply(YcYY a nodes i cap k I ltac:(cbn in In;lia)R S E). Qed.
Lemma YdIW(a order pos:word 64)cap:w2n pos<=cap ->w2n order+(cap+1)*8<=dimword 64 ->
Ysv a order((cap+1)*8) ->a<>Ye8 order pos.
Proof. intros I R S E;subst a;unfold Ysv in S;rewrite(order_slot_unsigned' order pos cap R I)in S;lia. Qed.

 


 



 
Lemma YeK4 {F}(s t:state 64 F)(tab next keys nodes order pos a:word 64)size stride cap value ret:
mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Ydj s tab(n2w 0)next cap stride ->w2n next<=cap ->w2n pos<cap ->
Yml s tab keys nodes order pos size stride cap ->
evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
Y4z tab keys nodes order stride cap ->YEm a tab keys nodes order stride cap ->memory t a=memory s a.
Proof.
intros M T V Head Ix P Layout Run(R & Rk & Rn & Ro)(S & Sk & Sn & So).
pose proof Layout as(_ & _ & _ & Width & _).
assert(Mul:w2n next*stride<=cap*stride)by(apply N.mul_le_mono_r;exact Ix).
apply(YbTS s t tab next size stride keys nodes order pos cap value ret M T V Head Ix P Layout Run).
- unfold Ysv in Sk;destruct Sk as[L|H];[left;lia|right;lia].
- exact(Ya5q a nodes next cap Ix Rn Sn).
- exact(YdIW a order pos cap ltac:(lia)Ro So).
- exact(Ybsr a tab 24 ltac:(lia)R S).
- exact(Ybsr a tab 64 ltac:(lia)R S).
Qed.
End Qxo.

Module QbN9.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea.
Import QaI QuM.
Import QnO QwW.
Import Qc9.
Import QMs.
Import QHY QsO Qdl QcD QmM Qac.
Import Qr4.
Import QwX QanN QkX.
Import QwH Qd0 QbD Q1v QOA QcQ.
Import Q2n Q00 QaoI Qaq QaL Qat.
Import Parameters.
Import QwF QZa Q1g Qbji Qabh QbGp.
Definition Ya6U(parent a:word 64):=w2n a+8<=scratchStart \/w2n parent<=w2n a.
Lemma Yc8r tab keys nodes ord parent idx pos a:
Yrn tab keys nodes ord parent 24 4 ->w2n idx<=4 ->w2n pos<=4 ->Ya6U parent a ->
~YcQF tab keys nodes ord idx pos 20 24 a.
Proof. intros L I J Outside W;destruct(Yg2S tab keys nodes ord parent idx pos 20 24 4 L I J ltac:(change(20<=24);lia)a W);unfold Ya6U in Outside;lia. Qed.
Lemma Yk3Y {F}(s t:state 64 F)tab keys nodes ord parent ni nl n p ret:
Yrn tab keys nodes ord parent 24 4 ->w2n ni<=4 ->w2n nl<=4 ->w2n n<=4 ->w2n p<=4 ->
Ya s(strlit "t")tab ->eval s(YeB 40)=Some(ValWord nodes) ->
Ya s(strlit "ni")ni ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->
evaluate(Yus,s)=(Some(panSem.Return ret),t) ->
forall a,Ya6U parent a ->memory t a=memory s a.
Proof.
intros L BI BL BN BP T Ns I Lf N P Run a Out.
destruct(YaOL s t tab nodes ni nl n p ret T Ns I Lf N P Run a)as[Eq|(w & _ & In)];[exact Eq|exfalso].
assert(Node:forall i off,w2n i<=4 ->List.In off[0;8;16;24] ->a<>YbJ nodes i(n2w off)).
{ intros i off B O Eq;apply(Yc8r _ _ _ _ _ i i a L B B Out);right;left;exists off;auto. }
assert(Header:a<>(tab+n2w 56)%w).
{ intro Eq;apply(Yc8r _ _ _ _ _ p p a L BP BP Out);right;right;right;exists 56;split;[cbn;auto|exact Eq]. }
unfold YOz in In;repeat destruct In as[Eq|In];try contradiction;injection Eq as Eq _;try(symmetry in Eq);first[exact(Header Eq)|match type of Eq with a=YbJ nodes ?i(n2w ?off)=>exact(Node i off ltac:(assumption)ltac:(cbn;auto 6)Eq)end].
Qed.
End QbN9.

Module Qch4.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea.
Import QaI QuM.
Import QnO QwW.
Import Qc9.
Import QMs.
Import QHY QsO Qdl QcD QmM Qac.
Import Qr4.
Import QwX QanN QkX.
Import QwH Qd0 QbD Q1v QOA QcQ.
Import Q2n Q00 QaoI Qaq QaL Qat.
Import Parameters.
Import QwF QZa Q1g Qbji Qabh QbGp.
Import QbN9 Qvx.
Theorem Yk3U {F}(s t:state 64 F)tab keys nodes ord parent ni nl n p bit ret:
Yrn tab keys nodes ord parent 24 4 ->w2n ni<=4 ->w2n nl<=4 ->w2n n<=4 ->w2n p<=4 ->
YC0 s tab ni(n2w 4) ->Yaj s tab 40 nodes ->
code s=Yi ->Ya s(strlit "t")tab ->Ya s(strlit "d")bit ->
Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->
evaluate(Yo7,s)=(Some(panSem.Return ret),t) ->
forall a,Ya6U parent a ->memory t a=memory s a.
Proof.
intros Layout BI BL BN BP Head Ns Code T Bit L N P Run.
change Yo7 with(DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]Yus)in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,Bit in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(Yh guestFn_htab_new_internal,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
destruct(Ya08 entry z tab nodes ni(n2w 4)bit id Code eq_refl eq_refl Head BI Ns Call)as(-> & Words).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
assert(Keep:forall a,a<>(tab+n2w 64)%w ->~YTo nodes ni a ->memory z a=memory s a).
{ intros a D Out;rewrite Words,YUG by exact Out;destruct(decide _)as[Eq|Ne];[contradiction|reflexivity]. }
assert(Tp:Ya pre(strlit "t")tab)by(apply Yav;[discriminate|exact T]).
assert(Read:eval pre(YeB 40)=Some(ValWord nodes)).
{ apply(Ydn _ _ _ _ Tp);[change(memaddrs z(tab+n2w 40)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Call));exact(proj1 Ns)|].
change(memory z(tab+n2w 40)%w=panSem.Word nodes);rewrite Keep;[exact(proj2 Ns)| |].
- intro Eq;apply Ydg in Eq;[discriminate|reflexivity|reflexivity].
- intros(off & In & Eq);destruct(YdTg _ _ _ _ _ _ _ Layout)as(Ranges & _).
apply(proj1(YaUY _ _ _ _ ni ni Ranges BI BI)40(n2w off)ltac:(reflexivity));[destruct In as[<-|[<-|[<-|[<-|[]]]]];reflexivity|exact Eq]. }
intros a Outside;change(memory fin a=memory s a);transitivity(memory pre a).
- apply(Yk3Y pre fin tab keys nodes ord parent ni nl n p ret Layout BI BL BN BP Tp Read(YaS _ _ _));try exact Tail;try exact Outside;try(apply Yav;[discriminate|assumption]).
- change(memory z a=memory s a);apply Keep;intro Bad;apply(Yc8r _ _ _ _ _ ni ni a Layout BI BI Outside).
+ right;right;right;exists 64;split;[cbn;auto|exact Bad].
+ right;now left.
Qed.
End Qch4.

Module Qacj.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea.
Import QaI QuM.
Import QnO QwW.
Import Qc9.
Import QMs.
Import QHY QsO Qdl QcD QmM Qac.
Import Qr4.
Import QwX QanN QkX.
Import QwH Qd0 QbD Q1v QOA QcQ.
Import Q2n Q00 QaoI Qaq QaL Qat.
Import Parameters.
Import QwF QZa Q1g Qbji Qabh QbGp.
Import QbN9 Qch4.
Theorem Yk3z {F}(s t:state 64 F)tab keys nodes ord parent bit value ret:
Yrn tab keys nodes ord parent 24 4 ->
YazH s tab(n2w 1)20 24 keys nodes ord(n2w 0)4 ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")bit ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Ya s(strlit "n")(n2w 1) ->Ya s(strlit "p")(n2w 0) ->
evaluate(Yka,s)=(Some(panSem.Return ret),t) ->
forall a,Ya6U parent a ->memory t a=memory s a.
Proof.
intros Region(Lay & Head & Root & Tag & Ord)M T Bit V N P Run.
change Yka with(DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]Yo7)in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
change(Yml s tab keys nodes ord(n2w 1)20 24 4)in Lay.
change(Ydj s tab(n2w 0)(n2w 2)4 24)in Head.
assert(B:w2n(n2w 2:word 64)<=4)by(change(2<=4);lia).
assert(J:w2n(n2w 1:word 64)<4)by(change(1<4);lia).
destruct(Ya43 entry z tab(n2w 2)20 24 keys nodes ord(n2w 1)4 value id M eq_refl eq_refl Head B J Lay Call)as(_ & _ & -> & _ & Next & Layout).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
assert(Alloc:YC0 pre tab(n2w 3)(n2w 4))by(intros off w Cases;apply Next;destruct Cases as[Eq|[Eq|Eq]];auto).
pose proof Layout as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Ns & _).
intros a Outside;change(memory fin a=memory s a);transitivity(memory pre a).
- apply(Yk3U pre fin tab keys nodes ord parent(n2w 3)(n2w 2)(n2w 1)(n2w 0)bit ret Region);try(change(3<=4);lia);try(change(2<=4);lia);try(change(1<=4);lia);try(change(0<=4);lia);try exact Alloc;try exact Ns;try exact Tail;try exact Outside;try apply YaS;try(apply Yav;[discriminate|assumption]).
exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M)).
- pose proof(Yc8r _ _ _ _ _(n2w 2)(n2w 1)a Region B ltac:(change(1<=4);lia)Outside)as Out.
apply(YbTS entry z tab(n2w 2)20 24 keys nodes ord(n2w 1)4 value _ M eq_refl eq_refl Head B J Lay Call).
+ destruct(N.le_gt_cases(w2n a+8)(w2n keys+w2n(n2w 2:word 64)*24));[now left|right;apply NNPP;intro No;apply Out;left;lia].
+ intro Hit;apply Out;right;now left.
+ intro Hit;apply Out;right;right;now left.
+ intro Hit;apply Out;right;right;right;exists 24;split;[cbn;auto|exact Hit].
+ intro Hit;apply Out;right;right;right;exists 64;split;[cbn;auto|exact Hit].
Qed.
End Qacj.

Module Qb9D.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import asm.
Import panLang.
Import QT QN QU QaX Qat Qmo Qgk.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QNq Qak QaF QaJ QY Qa7 QaC QgV.
Definition YcAI {F}(s:state 64 F)(fp sp:word 64):=
FLOOKUP(globals s)Yzw=Some(ValWord fp) /\ FLOOKUP(globals s)scratch_key=Some(ValWord sp) /\ w2n fp<=w2n sp.
Definition YbRN {F} (need:bool)names p:=forall(s t:state 64 F)tab fp sp ret,
code s=Yi ->YcAI s fp sp ->Ya s(strlit "t")tab ->YBo names s ->
(need=true ->Yj s tab 24=panSem.Word(n2w 0)) ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->Yj t tab 24=panSem.Word(n2w 0).
Lemma Yibv {F} need names off e p:off<>n2w 24 ->scalar_field names e=true ->
@YbRN F need names p -> @YbRN F need names(Seq(Store(increment(strlit "t")off)e)p).
Proof.
intros Ne Sc Tail s t tab fp sp ret C A T V Z Run.
destruct(Yc7S _ _ _ Sc V)as(v & E).
destruct(YdXv _ _ _ _ _ _ _ _(Ybc _ _ _ _ T)E Run)as(u' & L & G & O & R').
 
assert(Cu:code u'=Yi)by(pose proof(evaluate_code_invariant _ _ _ _ Run);pose proof(evaluate_code_invariant _ _ _ _ R');congruence).
apply(Tail u' t tab fp sp ret Cu);try exact R'.
- unfold YcAI in *;rewrite G;exact A.
- unfold Ya;rewrite L;exact T.
- intros k I;rewrite L;exact(V k I).
- intro N;unfold Yj;rewrite O;[apply Z,N|].
intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;congruence.
Qed.
Lemma YibN {F} names p:@YbRN F true names p ->
@YbRN F false names(Seq(Store(increment(strlit "t")(n2w 24))(Const(n2w 0)))p).
Proof.
intros Tail s t tab fp sp ret C A T V _ Run.
destruct(YcM _ _ _ _ _ _ Run)as(u & Put & R).
destruct(YbE s u _(Const(n2w 0))_(n2w 0) (Ybc _ _ _ _ T)eq_refl Put)as(_ & New & _).
destruct(Ybi _ _ _ _ Put)as(L & G).
apply(Tail u t tab fp sp ret(eq_trans(evaluate_code_invariant _ _ _ _ Put)C));try exact R.
- unfold YcAI in *;rewrite G;exact A.
- unfold Ya;rewrite L;exact T.
- intros k I;rewrite L;exact(V k I).
- intros _;exact New.
Qed.
Lemma Yia0 {F} need names k e p:k<>strlit "t" ->YcFY e=true ->
@YbRN F need(k::names)p ->@YbRN F need names(DecCall k One(strlit "scratch_alloc")[e]p).
Proof.
intros Diff Arg Tail s t tab fp sp ret C(Fp & Sp & Ord)T V Z Run.
destruct(YcAK _ _ _ _ _ _ _ _ C Fp Sp Ord Arg Run)as(u & last & ptr & bytes & _ & L & Mem & Cu & Gu & Low & _ & Mt & _ & R).
unfold Yj;rewrite Mt;apply(Tail u last tab fp ptr ret Cu);try exact R.
- unfold YcAI;rewrite Gu,!FLOOKUP_UPDATE;auto.
- unfold Ya;rewrite L,FLOOKUP_UPDATE;destruct(decide _);congruence || exact T.
- intros key In;rewrite L,FLOOKUP_UPDATE;destruct(decide _)as[Eq|Ne];[eexists;reflexivity|].
destruct In as[Eq|I];[congruence|apply V,I].
- intro H;unfold Yj;rewrite Mem;apply Z,H.
Qed.
Lemma YibD {F} names:@YbRN F true names(panLang.Return(Var Local(strlit "t"))).
Proof.
intros s t tab fp sp ret C A T V Z Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite T in Run;destruct(_<=?_)in Run;[injection Run as <- <-;apply Z;reflexivity|discriminate].
Qed.
Theorem Yk3L {F}:@YbRN F false table_names table_fields.
Proof.
repeat first[apply YibN|apply Yibv;[vm_compute;discriminate|reflexivity|]
|apply Yia0;[discriminate|reflexivity|]|apply YibD].
Qed.
End Qb9D.

Module QJm.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import asm.
Import panLang.
Import QT QN QU QaX Qat Qmo Qgk.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QNq Qb9D QY Qak.
Import Parameters.
Import QwF QaF QaJ Qa7 QgV.
Definition Y0Y(keys nodes ord:word 64):list(N*word 64):=
[(0,n2w 20);(8,n2w 24);(16,n2w 4);(24,n2w 0);(32,keys);(40,nodes);(48,ord);(56,n2w 0);(64,n2w 1);(72,n2w 0);(80,n2w 4)].
Local Lemma effect_of_field {F}(s u:state 64 F)tab off rhs val:
Ya s(strlit "t")tab ->eval s rhs=Some(ValWord val) ->
evaluate(Store(increment(strlit "t")(n2w off))rhs,s)=(None,u) ->
forall i,i<88 ->off<88 ->Yj u tab i=if N.eq_dec i off then panSem.Word val else Yj s tab i.
Proof.
intros T V E i Small Off;destruct(YbE _ _ _ _ _ _(Ybc _ _ _ _ T)V E)as(_ & New & Rest).
destruct(N.eq_dec i off)as[->|Ne];[exact New|apply Rest;intro Eq;apply Ydg in Eq;[lia|change(dimword 64)with 18446744073709551616;lia|change(dimword 64)with 18446744073709551616;lia]].
Qed.
Local Ltac resolve_local:=unfold Ya in *;cbn[eval extra.OPT_MMAP];repeat first[progress rewrite FLOOKUP_UPDATE|match goal with H:locals ?a=_ |-context[locals ?a]=>rewrite H end|match goal with H:FLOOKUP _ _=Some _ |-context[FLOOKUP _ _]=>rewrite H end];reflexivity.
Local Ltac resolve_global:=repeat first[progress rewrite FLOOKUP_UPDATE|match goal with H:globals ?a=_ |-context[globals ?a]=>rewrite H end|match goal with H:FLOOKUP _ _=Some _ |-context[FLOOKUP _ _]=>rewrite H end];reflexivity.
Local Ltac record_field tab offset value run previous_code next tail new_code effect:=
let put:=fresh "put" in let loc:=fresh "locals_after_store" in let gl:=fresh "globals_after_store" in
destruct(YcM _ _ _ _ _ _ run)as(next & put & tail);
lazymatch type of put with evaluate(Store _ ?rhs,?st)=_ =>
pose proof(effect_of_field st next tab offset rhs value ltac:(resolve_local)ltac:(resolve_local)put)as effect end;
destruct(Ybi _ _ _ _ put)as(loc & gl);
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ put)previous_code)as new_code.
End QJm.

Module QIe.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import asm.
Import panLang.
Import QT QN QU QaX Qat Qmo Qgk.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QNq Qb9D QY Qak.
Import Parameters.
Import QwF QJm Qds QaI Qat QQ QZ QaJ Qea.
Definition Ybe9 {F}(s:state 64 F)tab parent:=
exists keys nodes ord,Yrn tab keys nodes ord parent 24 4 /\
forall i w,List.In(i,w)(Y0Y keys nodes ord) ->Yj s tab i=panSem.Word w.
End QIe.

Module Q2X.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea.
Import QaI QuM.
Import QnO QwW.
Import Qc9.
Import QMs.
Import QHY QsO Qdl QcD QmM Qac.
Import Qr4.
Import QwX QanN QkX.
Import QwH Qd0 QbD Q1v QOA QcQ.
Import Q2n Q00 QaoI Qaq QaL Qat.
Import Parameters.
Import QIe QJm QwF QbkR Qbq Qap.
Import alignment.
Lemma YgWa {F}(s t:state 64 F)tab ret:
mapped s ->Ya s(strlit "t")tab ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->aligned 3 tab.
Proof.
intros M T Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & last & Read & _).
change(eval s(panLang.Load One(increment(strlit "t")(n2w 0)))=Some v)in Read;cbn[eval]in Read.
rewrite(Ybc s _ _ _ T)in Read;cbn[ValWord mem_load mem_load_f is_wf_shape]in Read.
destruct(classical_dec _)as[D|D];[|discriminate Read].
apply Yb3p;rewrite <-(proj2 M);rewrite(proj1 WORD_ADD_0)in D;exact D.
Qed.
Theorem YiR1 {F}(s t:state 64 F)parent tab key value ret P:
mapped s ->YG parent ->Ybe9 s tab parent ->Ya s(strlit "t")tab ->
Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
(forall a,P a ->w2n a+8<=scratchStart \/w2n parent<=w2n a) ->
exists W,Yh8 P W /\Yva W(memory s)(memory t).
Proof.
intros M Fr(keys & nodes & ord & Layout & Cells)T K V Run Band.
assert(Ftab:YG tab).
{ pose proof(YgWa s t tab ret M T Run)as Al;destruct Fr as(_ & Roof & _);destruct Layout as(Lo & A & B & C & End);split;[lia|split;[lia|exact Al]]. }
assert(Slots:forall i w,i<88 ->i mod 8=0 ->List.In(i,w)(Y0Y keys nodes ord) ->Yaj s tab i w).
{ intros i w Small Div In;exact(conj(Yca s tab i M Ftab ltac:(lia)Div)(Cells i w In)). }
apply(Yk3P s t tab keys nodes ord parent(n2w 1)(n2w 0)key value ret 4 M T K V Layout);try exact Run;try exact Band;try reflexivity.
{ apply Cells;cbn;auto 12. }
{ intros off w[Eq|[Eq|[Eq|Eq]]];injection Eq as -> ->;apply Slots;try reflexivity;cbn;auto 12. }
all:try solve[change(1<=4);lia|change(0<4);lia].
all:apply Slots;try reflexivity;cbn;auto 12.
Qed.
End Q2X.

Module QcXR.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qex.

Import QZa Qvx Q1D.
Import QHa Q1g.
Import Qja QgP QiL.
Import Q27 QIC Q2V.
Import Q4p.
Import QwH Q4q.
Import Q54 Q2i Q6L QwX Qr4 Qc9.
Import QbIS QX4 QvE Qac.
Import Parameters.
Import Qacj QwF QbN9 QbGp QOA Q2X QbkR Qbq.
Lemma Yg2T {F}(s:state 64 F)tab keys nodes ord parent:
mapped s ->YG parent ->Yrn tab keys nodes ord parent 24 4 ->
YazH s tab(n2w 1)20 24 keys nodes ord(n2w 0)4 ->Yaj s tab 56(n2w 1).
Proof.
intros M Fr Region((_ & _ & _ & _ & _ & _ & Len & _) & _ & Root & _).
split;[|exact Root].
assert(Ftab:YG tab).
{ destruct Fr as(_ & Roof & _);destruct Region as(Lo & A & B & C & End);split;[lia|split;[lia|]].
apply Yb3p;rewrite <-(proj2 M);pose proof(proj1 Len)as Al;rewrite(proj1 WORD_ADD_0)in Al;exact Al. }
exact(Yca s tab 56 M Ftab ltac:(lia)eq_refl).
Qed.
Theorem Yk38 {F}(s t:state 64 F)tab keys nodes ord parent d value ret:
Yrn tab keys nodes ord parent 24 4 ->YG parent ->
YazH s tab(n2w 1)20 24 keys nodes ord(n2w 0)4 ->
w2n d<160 ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(YG9 Yka,s)=(Some(panSem.Return ret),t) ->
forall a,Ya6U parent a ->memory t a=memory s a.
Proof.
intros Region Fr State Strict M T D V Run a Out.
pose proof State as((_ & _ & _ & _ & _ & _ & _ & _ & _ & Ns & _) & _ & _ & Tag & _).
pose proof(Yg2T s tab keys nodes ord parent M Fr Region State)as Root.
destruct(Ylxo s t Yka nodes(n2w 1)(n2w 160)d ret Tag D ltac:(change(w2n d<=160);lia)
(Ydn _ _ _ _ T(proj1 Ns)(proj2 Ns))(Ydn _ _ _ _ T(proj1 Root)(proj2 Root))Run)
as(u & fin & N & P & Frame & Keep & Tail & End).
assert(Mu:mapped u)by(change(mapped(Yl u));rewrite Frame;exact M).
assert(Su:YazH u tab(n2w 1)20 24 keys nodes ord(n2w 0)4)by(change(YazH(Yl u)tab(n2w 1)20 24 keys nodes ord(n2w 0)4);rewrite Frame;exact State).
change(memory(Yl t)a=memory(Yl s)a);rewrite <-End,<-Frame.
apply(Yk3z u fin tab keys nodes ord parent d value ret Region Su Mu);try assumption.
all:unfold Ya;match goal with |- FLOOKUP _ ?k=_=>rewrite(Keep k eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));assumption end.
Qed.
End QcXR.

Module QdpZ.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qex.

Import QZa Qvx Q1D.
Import QHa Q1g.
Import Qja QgP QiL.
Import Q27 QIC Q2V.
Import Q4p.
Import QwH Q4q.
Import Q54 Q2i Q6L QwX Qr4 Qc9.
Import QbIS QX4 QvE Qac.
Import QabS QbFs Qb1H QKv QGK.
Import QcXR QbN9 QwF QbGp QOA Q8E.
Theorem Yk35 {F}(s t:state 64 F)tab keys nodes ord parent a b value ret:
Yrn tab keys nodes ord parent 24 4 ->YG parent ->
YazH s tab(n2w 1)20 24 keys nodes ord(n2w 0)4 ->mapped s ->
Ya s(strlit "t")tab ->Ya s(strlit "key")b ->eval s YpW=Some(ValWord a) ->
Ya s(strlit "klen")(n2w 20) ->Ya s(strlit "leaf")(n2w 1) ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(Ysg,s)=(Some(panSem.Return ret),t) ->
forall x,Ya6U parent x ->memory t x=memory s x.
Proof.
intros Region Fr State M T B A Len Leaf V Run x Out.
destruct(YcLR s t a b 20 ret M B A Len(or_introl eq_refl)Run)as[(f & w & fin & Ne & Up & Frame)|(f & g & d & fin & Small & New & Frame)].
all:change(memory(Yl t)x=memory s x);rewrite Frame.
- lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st)in Up end.
pose proof State as((_ & _ & _ & _ & _ & _ & _ & _ & _ & Ns & _) & _).
assert(Tp:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
apply(proj2(Ya09 pre fin nodes(n2w 1)value ret(Ydn _ _ _ _ Tp(proj1 Ns)(proj2 Ns))
ltac:(apply Yav;[discriminate|exact Leaf])ltac:(unfold pre;cbn[eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V)Up)).
intro Eq;apply(Yc8r _ _ _ _ _(n2w 1)(n2w 1)x Region ltac:(change(1<=4);lia)ltac:(change(1<=4);lia)Out);right;left;exists 8;split;[cbn;auto|exact Eq].
- lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st)in New end.
apply(Yk38 pre fin tab keys nodes ord parent d value ret Region Fr State Small M);try exact New;try exact Out.
+ unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T.
+ unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+ unfold pre;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V.
Qed.
End QdpZ.

Module Qack.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qc9.
Import QMs.
Import QHY QsO Qdl QcD QmM Qac.

Import QOt QKv QgP.
Import Qja QiL.
Import Qr4 QGK.
Import QcXR QbN9 QwF QbGp QOA QdpZ.
Theorem Yk33 {F}(s t:state 64 F)tab keys nodes ord parent key value ret:
Yrn tab keys nodes ord parent 24 4 ->YG parent ->
YazH s tab(n2w 1)20 24 keys nodes ord(n2w 0)4 ->mapped s ->
Ya s(strlit "t")tab ->Ya s(strlit "key")key ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall a,Ya6U parent a ->memory t a=memory s a.
Proof.
intros Region Fr State M T K V Run a Out.
pose proof(Yg2T s tab keys nodes ord parent M Fr Region State)as Root.
pose proof State as((_ & _ & _ & _ & _ & _ & Len & Str & Ks & Ns & _) & _ & _ & Tag & _).
assert(Tree:Yqv s nodes(n2w 160)(fun i=>i=n2w 1)(fun _=>n2w 160)).
{ intros i ->;split;[exact Tag|split;[reflexivity|contradiction]]. }
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len & last1 & Read & R1 & ->).
change(eval s(YeB 0)=Some len)in Read;rewrite(Ydn _ _ _ _ T(proj1 Len) (proj2 Len))in Read;injection Read as <-.
destruct(returned_decl _ _ _ _ _ _ _ R1)as(str & last2 & ReadS & R2 & ->).
assert(T1:Ya(set_var(strlit "klen")(ValWord(n2w 20))s)(strlit "t")tab)by(apply Yav;[discriminate|exact T]).
change(eval(set_var(strlit "klen")(ValWord(n2w 20))s)(YeB 8)=Some str)in ReadS.
rewrite(Ydn _ _ _ _ T1(proj1 Str)(proj2 Str))in ReadS;injection ReadS as <-.
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in * end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ya8 _ _ _ _ _ _ _ _ R2)as(vs & b & ls & rt & val & z & u & A & L & Call & Tail & ->);clear Run R1 R2.
cbn[extra.OPT_MMAP eval]in A;rewrite Tb in A;destruct(FLOOKUP(locals before)(strlit "key"));[injection A as <-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Oe:Yqv entry nodes(n2w 20*n2w 8)%w(fun i=>i=n2w 1)(fun _=>n2w(20*8)))by(rewrite word_mul_n2w;exact Tree).
destruct(Yakb entry z tab(n2w 20)nodes(n2w 1)_ _ val eq_refl Len Ns Root Oe eq_refl Call)as(leaf & -> & Valid & Terminal).
change(leaf=n2w 1)in Valid;subst leaf.
pose proof(YzV entry z _(proj1 M)Call)as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(keyptr & last & KR & End & ->).
lazymatch type of KR with eval ?q _=_=>set(lookup_end:=q)in * end.
assert(Tl:Ya lookup_end(strlit "t")tab)by(unfold lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(KSlot:Yaj lookup_end tab 32 keys)by(change(Yaj(Yl z)tab 32 keys);rewrite Frame;exact Ks).
change(eval lookup_end(YeB 32)=Some keyptr)in KR;rewrite(Ydn _ _ _ _ Tl(proj1 KSlot)(proj2 KSlot))in KR;injection KR as <-.
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st)in * end.
assert(F0:Yl st0=Yl s)by exact Frame.
assert(L:Ya st0(strlit "leaf")(n2w 1))by(unfold st0,lookup_end,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq(If Ym6 YrW panLang.Skip)Ysg,st0)=(Some(panSem.Return ret),last))in End.
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in End;cbn[evaluate_body Ym6 eval]in End;rewrite L in End.
change(evaluate(Ysg,st0)=(Some(panSem.Return ret),last))in End.
assert(Adr:eval st0 YpW=Some(ValWord(keys+n2w 1*n2w 24)%w)).
{ unfold YpW,st0,lookup_end,before;cbn[eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some(ValWord(keys+(n2w 1*n2w 24+n2w 0))%w)=Some(ValWord(keys+n2w 1*n2w 24)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(S0:YazH st0 tab(n2w 1)20 24 keys nodes ord(n2w 0)4)by(change(YazH(Yl st0)tab(n2w 1)20 24 keys nodes ord(n2w 0)4);rewrite F0;exact State).
change(memory last a=memory(Yl s)a);rewrite <-F0.
apply(Yk35 st0 last tab keys nodes ord parent(keys+n2w 1*n2w 24)%w key value ret Region Fr S0(YP _ entry _ _ Call M)).
- unfold st0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tl.
- unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K.
- exact Adr.
- unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- exact L.
- unfold st0,lookup_end,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V.
- exact End.
- exact Out.
Qed.
End Qack.

Module Q9A.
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
Import Qa0 QZn Qb3 Qdn QQ QfX Qay QaH QT QU Qrp Qu6 QaC QN QXz QaJ Qdx.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qex QgP QmG QDq Qea Qbd Q2H QFl Qa5 QmE Qb6 QhQ.
Import QaGq QcE.

Import QbRF.
Import Qa0 QZn Qb3 Qdn QQ QfX Qay QaH QT QU Qrp Qu6 QaC QN QXz QaJ Qdx.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qex QgP QmG QDq Qea Qbd Q2H QFl Qa5 QmE Qb6 QhQ.
Import QaGq QcE.

Import QOt QMh Qgn QX4 QcD Qav QaX QaI QvE Qac.

 
Definition Ypf {F} (s:state 64 F)nodes bits(live:word 64->Prop) (tag:word 64->word 64) :=
forall i,live i -> Ykm s nodes i 24(tag i) /\ w2n(tag i)<=w2n bits /\
(tag i<>bits -> exists l h,Ykm s nodes i 8 l /\ Ykm s nodes i 16 h /\ live l /\ live h).



Lemma YjrW {F} (s t:state 64 F)nodes bits live tag i :
Ypf s nodes bits live tag -> Ya s(strlit "nodes")nodes ->
Ya s(strlit "keybits")bits -> Ya s(strlit "n")i -> live i ->
evaluate(Yzz,s)=(None,t) -> exists leaf,Ya t(strlit "n")leaf /\ live leaf /\ (leaf=n2w 0 \/ tag leaf=bits).
Proof.
remember(clock s)as fuel;revert s i Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s i -> O B K I Live Run.
change Yzz with(While(YAG(strlit "n"))leaf_body)in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
cbn[YAG eval]in Run;rewrite I in Run;cbn[ValWord word_cmp]in Run.
destruct(bool_decide(i=n2w 0))eqn:Zero.
{ apply bool_decide_spec in Zero;subst i;injection Run as <-;exists(n2w 0);auto. }
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Run.
destruct(clock s=?0)eqn:Z in Run;try discriminate Run;apply N.eqb_neq in Z.
destruct(evaluate(leaf_body,dec_clock s))as[res u]eqn:E in Run.
assert(Repeat:YmW res=true -> exists child,live child /\ Ya u(strlit "n")child /\
Ypf u nodes bits live tag /\ Ya u(strlit "nodes")nodes /\ Ya u(strlit "keybits")bits).
{ intro Rep;destruct(O _ Live)as(Tag & _ & Edges).
destruct(decide(tag i=bits))as[Eq|Ne].
- destruct(Ya5P(dec_clock s)u nodes i bits(tag i)i i res B I K Tag ltac:(contradiction)E Rep)as(Diff & _);contradiction.
- destruct(Edges Ne)as(l & h & L & H & VL & VH).
destruct(Ya5P(dec_clock s)u nodes i bits(tag i)l h res B I K Tag ltac:(auto)E Rep)as(_ & [->| ->]).
all:lazymatch goal with |-context[set_var _(ValWord ?child)_]=>exists child end;
split;[assumption|split;[apply YaS|split;[exact O|split;apply Yav;[discriminate|assumption|discriminate|assumption]]]].
}
assert(Step:clock u<clock s)by(pose proof(evaluate_clock _ _ _ _ E)as Cl;cbn[dec_clock set_clock clock]in Cl;lia).
destruct res as[r|];[destruct r|];try discriminate Run.
all:try solve[destruct(Repeat eq_refl)as(child & Valid & J & O' & B' & K');exact(IH _ Step u child eq_refl O' B' K' J Valid Run)].
injection Run as <-;exists i;split;[unfold Ya;rewrite(YcVY _ _(strlit "n")ltac:(discriminate)E);exact I|split;[exact Live|right;exact(YdkI(dec_clock s)u nodes i bits(tag i)B I K(proj1(O _ Live))E)]].
Qed.
Theorem Yb26 {F} (s t:state 64 F)tab bytes nodes root live tag ret :
Ya s(strlit "t")tab -> Yaj s tab 0 bytes -> Yaj s tab 40 nodes ->
Yaj s tab 56 root -> Ypf s nodes(bytes*n2w 8)%w live tag -> live root ->
evaluate(Yh guestFn_htab_find_leaf,s)=(Some(panSem.Return ret),t) ->
exists i,ret=ValWord i /\ live i /\ (i=n2w 0 \/ tag i=(bytes*n2w 8)%w).
Proof.
intros T[D0 H0] [D40 H40] [D56 H56]O Live E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(bits & last & Read & Body & ->).
change(eval s YaDs=Some bits)in Read;unfold YaDs in Read;cbn[eval extra.OPT_MMAP]in Read;
rewrite(Ydn s tab 0 bytes T D0 H0)in Read;change(Some(ValWord(bytes*n2w 8)%w)=Some bits)in Read;injection Read as <-.
set(one:=set_var(strlit "keybits")(ValWord(bytes*n2w 8)%w)s)in *.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(ptr & mid & Read & Tail & ->).
change(eval one(YeB 40)=Some ptr)in Read;rewrite(Ydn one tab 40 nodes ltac:(apply Yav;[discriminate|exact T])D40 H40)in Read;injection Read as <-.
set(two:=set_var(strlit "nodes")(ValWord nodes)one)in *.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(i & fin & Read & Run & ->).
change(eval two(YeB 56)=Some i)in Read;rewrite(Ydn two tab 56 root ltac:(repeat(apply Yav;[discriminate|]);exact T)D56 H56)in Read;injection Read as <-.
set(entry:=set_var(strlit "n")(ValWord root)two)in *.
destruct(Ydl Yzz(panLang.Return(Var Local(strlit "n")))entry fin ret
ltac:(intros a b w R;exact(proj2(Y6X(strlit "t")Yzz eq_refl a b _ R)))Run)as(u & Loop & End).
destruct(YjrW entry u nodes(bytes*n2w 8)%w live tag root O
ltac:(apply Yav;[discriminate|apply YaS])ltac:(apply Yav;[discriminate|apply Yav;[discriminate|apply YaS]])
(YaS _ _ _)Live Loop)as(leaf & L & Valid & Terminal).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;rewrite L in End;destruct(_<=?_)in End;[injection End as <- _;exists leaf;auto|discriminate End].
Qed.
Theorem Yjgs {F} (s t:state 64 F)nodes bits live tag d :
Ypf s nodes bits live tag -> Ya s(strlit "nodes")nodes ->
Ya s(strlit "d")d -> w2n d<=w2n bits -> YbaO s live ->
evaluate(YrD,s)=(None,t) -> YbaO t live.
Proof.
remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s -> O B D Cut(i & p & I & Live & P & Parent)Run;rewrite insert_shape,evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s(YAG(strlit "n")))as[[[w]| | ]|]in Run;try discriminate Run.
destruct(negb _)in Run;[|injection Run as <-;exists i,p;auto].
destruct(clock s=?0)eqn:Z in Run;try discriminate Run;apply N.eqb_neq in Z.
destruct(evaluate(YHJ,dec_clock s))as[res u]eqn:E in Run.
assert(Repeat:YmW res=true -> YbaO u live /\ Ypf u nodes bits live tag /\ Ya u(strlit "nodes")nodes /\ Ya u(strlit "d")d).
{ intro Rep;destruct(O _ Live)as(Tag & Width & Edges).
destruct(decide(tag i=bits))as[Eq|Ne].
- exfalso;destruct(YaWf(dec_clock s)u nodes i d(tag i)i i res B I D Tag ltac:(rewrite Eq;lia)E Rep)as(Lt & _);rewrite Eq in Lt;lia.
- destruct(Edges Ne)as(l & h & L & H & VL & VH).
destruct(YaWf(dec_clock s)u nodes i d(tag i)l h res B I D Tag ltac:(auto)E Rep)as(_ & [->| ->]).
all:split;[lazymatch goal with |-YbaO(set_var _(ValWord ?child)_)_ =>exists child,i end;
split;[apply YaS|split;[assumption|split;[apply Yav;[discriminate|apply YaS]|auto]]]|].
all:split;[exact O|split];repeat(apply Yav;[discriminate|]);assumption. }
assert(Step:clock u<clock s)by(pose proof(evaluate_clock _ _ _ _ E)as Cl;cbn[dec_clock set_clock clock]in Cl;lia).
destruct res as[r|];[destruct r|];try discriminate Run.
all:try(destruct(Repeat eq_refl)as(Positions & Ou & Bu & Du);exact(IH _ Step u eq_refl Ou Bu Du Cut Positions Run)).
injection Run as <-;exists i,p;split;[|split;[exact Live|split;[|exact Parent]]].
- unfold Ya;rewrite(Ybs6 _ _(strlit "n")ltac:(discriminate)E);exact I.
- unfold Ya;rewrite(Ybs6 _ _(strlit "p")ltac:(discriminate)E);exact P.
Qed.
Theorem YbIy {F} (s t:state 64 F)tail nodes root bits live tag d ret :
Ypf s nodes bits live tag -> live root -> Ya s(strlit "d")d -> w2n d<=w2n bits ->
eval s(Ywq 40)=Some(ValWord nodes) -> eval s(Ywq 56)=Some(ValWord root) ->
evaluate(YG9 tail,s)=(Some(panSem.Return ret),t) ->
exists u fin,YbaO u live /\ Yl u=Yl s /\
(forall key,walk_preserves key YrD=true -> key<>strlit "nodes" -> key<>strlit "n" -> key<>strlit "p" ->
FLOOKUP(locals u)key=FLOOKUP(locals s)key) /\
evaluate(tail,u)=(Some(panSem.Return ret),fin) /\ Yl fin=Yl t.
Proof.
intros O Live D Cut Nodes Root Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & last & Read & Body & ->).
change(eval s(Ywq 40)=Some v)in Read;rewrite Nodes in Read;injection Read as <-.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(zero & next & [= <-] & More & ->).
destruct(returned_decl _ _ _ _ _ _ _ More)as(i & fin & Read & E & ->).
assert(Eq:eval(set_var(strlit "p") (ValWord(n2w 0)) (set_var(strlit "nodes") (ValWord nodes)s)) (Ywq 56)=eval s(Ywq 56))by
(unfold Ywq;cbn[eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
rewrite Eq,Root in Read;injection Read as <-.
set(entry:=YabW s nodes root)in *.
destruct(Ydl _ _ _ _ _(@YbIv F)E)as(u & Loop & Tail).
assert(Pos:YbaO entry live).
{ exists root,(n2w 0);split;[apply YaS|split;[exact Live|split;[apply Yav;[discriminate|apply YaS]|auto]]]. }
exists u,fin;split.
- exact(Yjgs entry u nodes bits live tag d O ltac:(apply Yav;[discriminate|apply Yav;[discriminate|apply YaS]])
ltac:(repeat(apply Yav;[discriminate|]);exact D)Cut Pos Loop).
- pose proof(proj1(Y6X(strlit "t")YrD eq_refl entry u _ Loop)I)as Obs.
split;[exact(f_equal fst Obs)|split;[|split;[exact Tail|reflexivity]]].
intros key Safe Ns N P;pose proof(proj1(Y6X key YrD Safe entry u _ Loop)I)as Keep.
pose proof(f_equal snd Keep)as K;change(FLOOKUP(locals u)key=FLOOKUP(locals entry)key)in K.
rewrite K;unfold entry,YabW;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
Qed.
End Q9A.

Module Qac5.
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
Import QU Qay QaH QuL Qfi QQ Qb6 QmE Qgn QY.


Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea.
Import QaI QuM.
Import QnO QwW.
Import Qc9.
Import QMs.
Import QHY QsO Qdl QcD QmM Qac.
Import Qr4.
Import QwX QanN QkX.
Import QwH Qd0 QbD Q1v QOA QcQ.
Import Q2n Q00 QaoI Qaq QaL Qat.
Import Parameters.
Import QwF QZa Q1g Qbji QbGp.
Import Qxo Qch4 QbN9 Qacj Qabh Qds QMh QvE QgP Qac QabS Q8E QKv QGK QOt QmM QsO Qd0 Qack Q9A.
Open Scope N_scope.
Local Opaque evaluate Yi.

 
Lemma YeZz {F}(s t:state 64 F)(tab keys nodes ord ni nl n p a:word 64)stride cap ret:
Y4z tab keys nodes ord stride cap ->YEm a tab keys nodes ord stride cap ->
w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->
Ya s(strlit "t")tab ->eval s(YeB 40)=Some(ValWord nodes) ->
Ya s(strlit "ni")ni ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->
evaluate(Yus,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros(R & _ & Rn & _)(S & _ & Sn & _)BI BL BN BP T Ns I Lf N P Run.
destruct(YaOL s t tab nodes ni nl n p ret T Ns I Lf N P Run a)as[Eq|(w & _ & In)];[exact Eq|exfalso].
assert(Node:forall i off,w2n i<=cap ->List.In off[0;8;16;24] ->a<>YbJ nodes i(n2w off)).
{ intros i off B O;apply(YcYY a nodes i cap off B ltac:(cbn in O;lia)Rn Sn). }
assert(Header:a<>(tab+n2w 56)%w)by exact(Ybsr a tab 56 ltac:(lia)R S).
unfold YOz in In;repeat destruct In as[Eq|In];try contradiction;injection Eq as Eq _;try(symmetry in Eq);first[exact(Header Eq)|match type of Eq with a=YbJ nodes ?i(n2w ?off)=>exact(Node i off ltac:(assumption)ltac:(cbn;auto 6)Eq)end].
Qed.
Lemma YjhY {F}(s t:state 64 F)(tab keys nodes ord ni nl n p bit a cw:word 64)stride cap ret:
Y4z tab keys nodes ord stride cap ->YEm a tab keys nodes ord stride cap ->YbqH tab nodes ord cap ->
w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->w2n ni<=w2n cw ->
YC0 s tab ni cw ->Yaj s tab 40 nodes ->
code s=Yi ->Ya s(strlit "t")tab ->Ya s(strlit "d")bit ->
Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->
evaluate(Yo7,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros Room Ap Dist BI BL BN BP Bw Head Ns Code T Bit L N P Run.
change Yo7 with(DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]Yus)in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,Bit in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(Yh guestFn_htab_new_internal,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
destruct(Ya08 entry z tab nodes ni cw bit id Code eq_refl eq_refl Head Bw Ns Call)as(-> & Words).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
assert(Keep:forall c,c<>(tab+n2w 64)%w ->~YTo nodes ni c ->memory z c=memory s c).
{ intros c D Out;rewrite Words,YUG by exact Out;destruct(decide _)as[Eq|Ne];[contradiction|reflexivity]. }
assert(Tp:Ya pre(strlit "t")tab)by(apply Yav;[discriminate|exact T]).
assert(Read:eval pre(YeB 40)=Some(ValWord nodes)).
{ apply(Ydn _ _ _ _ Tp);[change(memaddrs z(tab+n2w 40)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Call));exact(proj1 Ns)|].
change(memory z(tab+n2w 40)%w=panSem.Word nodes);rewrite Keep;[exact(proj2 Ns)| |].
- intro Eq;apply Ydg in Eq;[discriminate|reflexivity|reflexivity].
- intros(off & In & Eq);apply(proj1(YaUY _ _ _ _ ni ni Dist BI BI)40(n2w off)ltac:(lia));[destruct In as[<-|[<-|[<-|[<-|[]]]]];reflexivity|exact Eq]. }
change(memory fin a=memory s a);transitivity(memory pre a).
- apply(YeZz pre fin tab keys nodes ord ni nl n p a stride cap ret Room Ap BI BL BN BP Tp Read(YaS _ _ _));try exact Tail;try(apply Yav;[discriminate|assumption]).
- change(memory z a=memory s a);destruct Room as(R & _ & Rn & _);destruct Ap as(S & _ & Sn & _).
apply Keep;[exact(Ybsr a tab 64 ltac:(lia)R S)|exact(Ya5q a nodes ni cap BI Rn Sn)].
Qed.

 
Lemma YhBF {F}(s t:state 64 F)(tab keys nodes ord pos next n p bit a:word 64)size stride cap value ret:
Y4z tab keys nodes ord stride cap ->YEm a tab keys nodes ord stride cap ->
Yml s tab keys nodes ord pos size stride cap ->Ydj s tab(n2w 0)next cap stride ->
w2n next+1<=cap ->w2n pos<cap ->w2n n<=cap ->w2n p<=cap ->cap<dimword 64 ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")bit ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Ya s(strlit "n")n ->Ya s(strlit "p")p ->
evaluate(Yka,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros Room Ap Lay Head Nx Ps Bn Bp Small M T Bit V N P Run.
change Yka with(DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]Yo7)in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(B:w2n next<=cap)by lia.
destruct(Ya43 entry z tab next size stride keys nodes ord pos cap value id M eq_refl eq_refl Head B Ps Lay Call)as(_ & _ & -> & _ & Next & Layout).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
assert(Ni:w2n(next+n2w 1)%w=w2n next+1).
{ rewrite<-(n2w_w2n next)at 1;rewrite word_add_n2w,w2n_n2w,N.mod_small;[reflexivity|lia]. }
assert(Alloc:YC0 pre tab(next+n2w 1)%w(n2w cap))by(intros off w Cases;apply Next;destruct Cases as[Eq|[Eq|Eq]];auto).
pose proof Layout as(Dist & _ & _ & _ & _ & _ & _ & _ & _ & Ns & _).
change(memory fin a=memory s a);transitivity(memory pre a).
- apply(YjhY pre fin tab keys nodes ord(next+n2w 1)%w next n p bit a(n2w cap)stride cap ret Room Ap Dist);
try(rewrite Ni;lia);try lia;try exact Alloc;try exact Ns;try exact Tail;try apply YaS;try(apply Yav;[discriminate|assumption]).
+ rewrite Ni,w2n_n2w,N.mod_small by exact Small;lia.
+ exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M)).
- exact(YeK4 entry z tab next keys nodes ord pos a size stride cap value _ M eq_refl eq_refl Head B Ps Lay Call Room Ap).
Qed.

 
Lemma Yjf0 {F}(s t:state 64 F)(tab keys nodes ord pos next root bits d bit a:word 64)live tag size stride cap value ret:
Y4z tab keys nodes ord stride cap ->YEm a tab keys nodes ord stride cap ->
Yml s tab keys nodes ord pos size stride cap ->Ydj s tab(n2w 0)next cap stride ->
w2n next+1<=cap ->w2n pos<cap ->cap<dimword 64 ->
Ypf s nodes bits live tag ->live root ->(forall i,live i ->w2n i<=cap) ->w2n d<=w2n bits ->
eval s(Ywq 40)=Some(ValWord nodes) ->eval s(Ywq 56)=Some(ValWord root) ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(YG9 Yka,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros Room Ap Lay Head Nx Ps Small O Live B Cut Nodes Root M T D V Run.
destruct(YbIy s t Yka nodes root bits live tag d ret O Live D Cut Nodes Root Run)
as(u & fin & (i & p & I & Li & P & Lp) & Fr & Keep & Tail & End).
change(memory(Yl t)a=memory(Yl s)a);rewrite<-End,<-Fr.
assert(Mu:mapped u)by(change(mapped(Yl u));rewrite Fr;exact M).
assert(Layu:Yml u tab keys nodes ord pos size stride cap)
by(change(Yml(Yl u)tab keys nodes ord pos size stride cap);rewrite Fr;exact Lay).
assert(Headu:Ydj u tab(n2w 0)next cap stride)
by(change(Ydj(Yl u)tab(n2w 0)next cap stride);rewrite Fr;exact Head).
assert(Bp:w2n p<=cap)by(destruct Lp as[->|L];[change(0<=cap);lia|exact(B p L)]).
refine(YhBF u fin tab keys nodes ord pos next i p d a size stride cap value ret Room Ap Layu Headu Nx Ps(B i Li)Bp Small Mu _ _ _ I P Tail).
- unfold Ya;rewrite Keep;[exact T|vm_compute;reflexivity|discriminate|discriminate|discriminate].
- unfold Ya;rewrite Keep;[exact D|vm_compute;reflexivity|discriminate|discriminate|discriminate].
- rewrite Keep;[exact V|vm_compute;reflexivity|discriminate|discriminate|discriminate].
Qed.



 





 





Lemma Yei4 {F}(s t:state 64 F)(tab keys nodes ord pos next root leaf b ka a:word 64)live tag size stride cap value ret:
Y4z tab keys nodes ord stride cap ->YEm a tab keys nodes ord stride cap ->
Yml s tab keys nodes ord pos size stride cap ->Ydj s tab(n2w 0)next cap stride ->
cap<dimword 64 ->size*8<dimword 64 ->
Ypf s nodes(n2w size*n2w 8)%w live tag ->live root ->(forall i,live i ->w2n i<=cap) ->
Yaj s tab 40 nodes ->Yaj s tab 56 root ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")b ->eval s YpW=Some(ValWord ka) ->
Ya s(strlit "klen")(n2w size) ->(size=20 \/size=52) ->Ya s(strlit "leaf")leaf ->w2n leaf<=cap ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(Ysg,s)=(Some(panSem.Return ret),t) ->
memory t a=memory s a \/(~(w2n next+1<=cap /\w2n pos<cap) /\exists f g d fin,w2n d<size*8 /\evaluate(YG9 Yka,
set_clock g(set_var(strlit "d")(ValWord d)(set_clock f(set_var(strlit "eq")(ValWord(n2w 0))s))))=(Some(panSem.Return ret),fin) /\Yl t=Yl fin).
Proof.
intros Room Ap Lay Head Small Bsz O Live B Ns Rs M T K A Len Width L Bl V Run.
destruct(YcLR s t ka b size ret M K A Len Width Run)as[(f & w & fin & Ne & Up & Frame)|(f & g & d & fin & Dsm & New & Frame)];
[left;change(memory(Yl t)a=memory s a);rewrite Frame;change(memory fin a=memory s a)|].
- lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st)in Up end.
assert(Tp:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
destruct(Ya09 pre fin nodes leaf value ret(Ydn _ _ _ _ Tp(proj1 Ns)(proj2 Ns))
ltac:(apply Yav;[discriminate|exact L])ltac:(unfold pre;cbn[eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V)Up)as(_ & Keep).
destruct Room as(_ & _ & Rn & _);destruct Ap as(_ & _ & Sn & _).
exact(Keep a(YcYY a nodes leaf cap 8 Bl ltac:(lia)Rn Sn)).
- destruct(classic(w2n next+1<=cap /\w2n pos<cap))as[(Nx & Ps)|No];[left|right;split;[exact No|exists f,g,d,fin;split;[exact Dsm|split;[exact New|exact Frame]]]].
change(memory(Yl t)a=memory s a);rewrite Frame;change(memory fin a=memory s a).
lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st)in New end.
assert(Fp:Yl pre=Yl s)by reflexivity.
assert(Tp:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Mp:mapped pre)by exact M.
assert(Lay':Yml pre tab keys nodes ord pos size stride cap)by(change(Yml(Yl pre)tab keys nodes ord pos size stride cap);rewrite Fp;exact Lay).
assert(Head':Ydj pre tab(n2w 0)next cap stride)by(change(Ydj(Yl pre)tab(n2w 0)next cap stride);rewrite Fp;exact Head).
assert(O':Ypf pre nodes(n2w size*n2w 8)%w live tag)by(change(Ypf(Yl pre)nodes(n2w size*n2w 8)%w live tag);rewrite Fp;exact O).
assert(Bits:w2n(n2w size*n2w 8:word 64)=size*8)by(rewrite word_mul_n2w,w2n_n2w,N.mod_small;[reflexivity|exact Bsz]).
change(memory fin a=memory pre a).
refine(Yjf0 pre fin tab keys nodes ord pos next root(n2w size*n2w 8)%w d d a live tag size stride cap value ret
Room Ap Lay' Head' Nx Ps Small O' Live B ltac:(rewrite Bits;lia)(Ydn _ _ _ _ Tp(proj1 Ns)(proj2 Ns))
(Ydn _ _ _ _ Tp(proj1 Rs)(proj2 Rs))Mp Tp _ _ New).
+ unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+ unfold pre;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V.
Qed.



Theorem YkbP {F}(s t:state 64 F)(tab keys nodes ord pos next root b a:word 64)live tag size stride cap value ret:
Y4z tab keys nodes ord stride cap ->YEm a tab keys nodes ord stride cap ->
Yml s tab keys nodes ord pos size stride cap ->Ydj s tab(n2w 0)next cap stride ->
cap<dimword 64 ->size*8<dimword 64 ->(size=20 \/size=52) ->
Ypf s nodes(n2w size*n2w 8)%w live tag ->live root ->(forall i,live i ->w2n i<=cap) ->(forall i,live i ->i<>n2w 0) ->
Yaj s tab 56 root ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")b ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
memory t a=memory s a \/~(w2n next+1<=cap /\w2n pos<cap).
Proof.
intros Room Ap Lay Head Small Bsz Width O Live B NZ Rs M T K V Run.
pose proof Lay as(_ & _ & _ & _ & _ & _ & Len & Str & Ks & Ns & _).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len & last1 & Read & R1 & ->).
change(eval s(YeB 0)=Some len)in Read;rewrite(Ydn _ _ _ _ T(proj1 Len) (proj2 Len))in Read;injection Read as <-.
destruct(returned_decl _ _ _ _ _ _ _ R1)as(str & last2 & ReadS & R2 & ->).
assert(T1:Ya(set_var(strlit "klen")(ValWord(n2w size))s)(strlit "t")tab)by(apply Yav;[discriminate|exact T]).
change(eval(set_var(strlit "klen")(ValWord(n2w size))s)(YeB 8)=Some str)in ReadS.
rewrite(Ydn _ _ _ _ T1(proj1 Str)(proj2 Str))in ReadS;injection ReadS as <-.
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in * end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ya8 _ _ _ _ _ _ _ _ R2)as(vs & bd & ls & rt & val & z & u & A & L & Call & Tail & ->);clear Run R1 R2.
cbn[extra.OPT_MMAP eval]in A;rewrite Tb in A;destruct(FLOOKUP(locals before)(strlit "key"))eqn:Kb;[injection A as <-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[|discriminate L].
injection L as Bd LS RT;subst bd ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
destruct(Yb26 entry z tab(n2w size)nodes root live tag val eq_refl Len Ns Rs O Live Call)as(leaf & -> & Valid & _).
pose proof(YzV entry z _(proj1 M)Call)as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(keyptr & last & KR & End & ->).
lazymatch type of KR with eval ?q _=_=>set(lookup_end:=q)in * end.
assert(Tl:Ya lookup_end(strlit "t")tab)by(unfold lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(KSlot:Yaj lookup_end tab 32 keys)by(change(Yaj(Yl z)tab 32 keys);rewrite Frame;exact Ks).
change(eval lookup_end(YeB 32)=Some keyptr)in KR;rewrite(Ydn _ _ _ _ Tl(proj1 KSlot)(proj2 KSlot))in KR;injection KR as <-.
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st)in * end.
assert(F0:Yl st0=Yl s)by exact Frame.
assert(Lf:Ya st0(strlit "leaf")leaf)by(unfold st0,lookup_end,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq(If Ym6 YrW panLang.Skip)Ysg,st0)=(Some(panSem.Return ret),last))in End.
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in End;cbn[evaluate_body Ym6 eval]in End;rewrite Lf in End.
cbn[ValWord asm.word_cmp]in End.
destruct(bool_decide(leaf=n2w 0))eqn:Z in End.
{ apply bool_decide_spec in Z;exfalso;exact(NZ leaf Valid Z). }
cbn in End;rewrite evaluate_eqn in End;cbn[evaluate_body]in End.
change(evaluate(Ysg,st0)=(Some(panSem.Return ret),last))in End.
assert(Same:memory st0 a=memory s a)by(change(memory(Yl st0)a=memory(Yl s)a);rewrite F0;reflexivity).
change(memory last a=memory s a \/~(w2n next+1<=cap /\w2n pos<cap));rewrite<-Same.
assert(Adr:eval st0 YpW=Some(ValWord(keys+leaf*n2w stride)%w)).
{ unfold YpW,st0,lookup_end,before;cbn[eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some(ValWord(keys+(leaf*n2w stride+n2w 0))%w)=Some(ValWord(keys+leaf*n2w stride)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(Mst:mapped st0)by(change(mapped(Yl st0));rewrite F0;exact M).
refine(match Yei4 st0 last tab keys nodes ord pos next root leaf b(keys+leaf*n2w stride)%w a live tag size stride cap value ret Room Ap
ltac:(change(Yml(Yl st0)tab keys nodes ord pos size stride cap);rewrite F0;exact Lay)
ltac:(change(Ydj(Yl st0)tab(n2w 0)next cap stride);rewrite F0;exact Head)
Small Bsz ltac:(change(Ypf(Yl st0)nodes(n2w size*n2w 8)%w live tag);rewrite F0;exact O)Live B
ltac:(change(Yaj(Yl st0)tab 40 nodes);rewrite F0;exact Ns)
ltac:(change(Yaj(Yl st0)tab 56 root);rewrite F0;exact Rs)Mst _ _ Adr _ Width Lf(B leaf Valid)_ End with
|or_introl Kept=>or_introl Kept|or_intror(conj No _)=>or_intror No end).
- unfold st0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tl.
- unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K.
- unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- unfold st0,lookup_end,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V.
Qed.
End Qac5.

Module Q2o.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG QaY Qap Qdl Qik Qbc.
Import Qac5 Qch4 QbN9 QsR QuM Qabh Qacj QOA QMh QvE QgP Qac QabS Q8E QKv QGK QOt QmM QsO Qd0 Qack Q9A.
Import QLC QabF QwH QlN Qadf QaI Qk9 Qacg Qds Qbd Qa7 QZ.

Import Qabf QkN Qxo QfZ Qbc QaF Qa0.
Open Scope N_scope.
Local Opaque evaluate Yi.

 
Definition Yam7 {F}(s:state 64 F)tab heap cap stride:=
code s=Yi /\Ya s(strlit "t")tab /\YwB s cap stride /\
Ya s(strlit "ncap")(n2w(2*cap)) /\Yo s heap /\w2n heap<=w2n Yy.
Lemma YbZ2 {F} key off width q cap stride d(s t:state 64 F)(tab heap:word 64)ret:
key<>strlit "t" ->key<>strlit "stride" ->key<>strlit "ncap" ->key<>strlit "nodecap" ->
off+8<=88 ->(forall s:state 64 F,YwB s cap stride ->eval s width=Some(ValWord(n2w d))) ->
(2*cap+1)*d<dimword 64 ->(cap+1)*d+32<dimword 64 ->w2n tab+88<=dimword 64 ->
Yam7 s tab heap cap stride ->
evaluate(YacV key off width q,s)=(Some(panSem.Return ret),t) ->
exists next(w fin:state 64 F),Yam7 w tab next cap stride /\
(forall a,w2n Yy<=w2n a ->a<>(tab+n2w off)%w ->memory w a=memory s a) /\
memory w(tab+n2w off)%w=panSem.Word heap /\w2n heap+(2*cap+1)*d<=w2n next /\
evaluate(q,w)=(Some(panSem.Return ret),fin) /\memory fin=memory t.
Proof.
intros Kt Ks Kn Kc Off Width Large Small Rt(Code & T & Loc & N & Hp & Limit)E.
destruct(Yb0t key _ _ s t heap _ ret Code Hp Limit(Ya4G _ _ _ _ _ N(Width _ Loc))E)
as(u & fin & next & Lu & Mu & Cu & Hu & Space & Lim & Run & Result).
assert(U:Ya u(strlit "t")tab /\YwB u cap stride /\Ya u(strlit "ncap")(n2w(2*cap)) /\Ya u key heap).
{ destruct Loc as(Old & Str);unfold YwB,Ya in *;rewrite Lu,!FLOOKUP_UPDATE;repeat split;repeat match goal with |-context[if decide ?P then _ else _]=>destruct(decide P)end;congruence. }
destruct U as(Tu & Locu & Nu & Dest).
destruct(Ydl _ _ _ _ _(YlT(copy_call _ _ _)eq_refl)Run)as(v & Copy & Tail).
rewrite w2n_n2w,(N.mod_small _ _ Large)in Space.
assert(Room:w2n heap+(cap+1)*d<=dimword 64)by(pose proof(w2n_lt next);nia).
destruct(copy_call_range u v(Var Local key)(YeB off)_ heap((cap+1)*d)Cu Dest(YaVN _ _ _ _(proj1 Locu)(Width _ Locu))Small Room Copy)as(Lv & Outside).
assert(Gv:globals v=globals u)by exact(globals_check_sound _ YzT(copy_call _ _ _)eq_refl u v _ Cu Copy).
assert(Tv:Ya v(strlit "t")tab)by(unfold Ya;rewrite Lv;exact Tu).
assert(Dv:Ya v key heap)by(unfold Ya;rewrite Lv;exact Dest).
destruct(YcM _ _ _ _ _ _ Tail)as(w & Put & End).
destruct(YbE _ _ _(Var Local key)_ _(Ybc v _ _(n2w off)Tv)Dv Put)as(_ & Slot & Other).
destruct(Ybi _ _ _ _ Put)as(Lw & Gw).
assert(Tw:Ya w(strlit "t")tab)by(unfold Ya;rewrite Lw;exact Tv).
assert(Locw:YwB w cap stride)by(unfold YwB,Ya in *;rewrite Lw,Lv;exact Locu).
assert(Nw:Ya w(strlit "ncap")(n2w(2*cap)))by(unfold Ya;rewrite Lw,Lv;exact Nu).
assert(Hw:Yo w next)by(unfold Yo;rewrite Gw,Gv;exact Hu).
assert(Cw:code w=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Put),(evaluate_code_invariant _ _ _ _ Copy);exact Cu).
exists next,w,fin;split;[exact(conj Cw(conj Tw(conj Locw(conj Nw(conj Hw Lim)))))|split;[|split;[exact Slot|split;[exact Space|split;[exact End|exact Result]]]]].
intros a High Apart;rewrite Other,Outside,Mu;[reflexivity|right;lia|exact Apart].
Qed.

Definition YdxO {F} cap stride(q:prog 64):=forall(s t:state 64 F)tab heap ret,w2n tab+88<=dimword 64 ->
Yam7 s tab heap cap stride ->evaluate(q,s)=(Some(panSem.Return ret),t) ->
forall a,w2n Yy<=w2n a ->(forall off,YFK off ->a<>(tab+n2w off)%w) ->memory t a=memory s a.
Lemma YewB {F} key off width q cap stride d:
key<>strlit "t" ->key<>strlit "stride" ->key<>strlit "ncap" ->key<>strlit "nodecap" ->
off+8<=88 ->YFK off ->(forall s:state 64 F,YwB s cap stride ->eval s width=Some(ValWord(n2w d))) ->
(2*cap+1)*d<dimword 64 ->(cap+1)*d+32<dimword 64 ->
@YdxO F cap stride q ->@YdxO F cap stride(YacV key off width q).
Proof.
intros Kt Ks Kn Kc Off Ho Width Large Small Rest s t tab heap ret Rt Entry E a High Apart.
destruct(YbZ2 key off width q cap stride d s t tab heap ret Kt Ks Kn Kc Off Width Large Small Rt Entry E)
as(next & w & fin & Ew & Keep & _ & _ & End & Result).
rewrite<-Result,(Rest w fin tab next ret Rt Ew End a High Apart);exact(Keep a High(Apart off Ho)).
Qed.
Lemma YcR1 {F}(s t:state 64 F)tab heap cap stride ret:Yam7 s tab heap cap stride ->
evaluate(Yarj,s)=(Some(panSem.Return ret),t) ->forall a,a<>(tab+n2w 16)%w ->a<>(tab+n2w 80)%w ->memory t a=memory s a.
Proof.
intros(_ & T & _ & N & _)E a A16 A80.
destruct(YcM _ _ _ _ _ _ E)as(u & First & Tail).
destruct(Yuk _ _ _ _ First)as(v & V).
assert(Word:exists w,v=ValWord w).
{ cbn[eval extra.OPT_MMAP]in V;destruct(eval s(YeB 16))as[[[w]| | ]|];try discriminate V;injection V as <-;eauto. }
destruct Word as(w & ->).
destruct(YbE _ _ _ _ _ _(Ybc _ _ _(n2w 16)T)V First)as(_ & _ & Other1).
destruct(Ybi _ _ _ _ First)as(Lu & _).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite Lu;exact T).
assert(Nu:Ya u(strlit "ncap") (n2w(2*cap)))by(unfold Ya;rewrite Lu;exact N).
destruct(YcM _ _ _ _ _ _ Tail)as(z & Put & Ret).
destruct(YbE _ _ _(Var Local(strlit "ncap"))_ _(Ybc _ _ _(n2w 80)Tu)Nu Put)as(_ & _ & Other2).
rewrite(YoG _ _ _ Ret);cbn[memory empty_locals set_locals].
rewrite Other2,Other1;[reflexivity|exact A16|exact A80].
Qed.
Lemma YiW7 {F}(s t:state 64 F)tab heap cap stride ret:Yam7 s tab heap cap stride ->
evaluate(Yarj,s)=(Some(panSem.Return ret),t) ->memory t(tab+n2w 80)%w=panSem.Word(n2w(2*cap)).
Proof.
intros(_ & T & _ & N & _)E.
destruct(YcM _ _ _ _ _ _ E)as(u & First & Tail).
destruct(Yuk _ _ _ _ First)as(v & V).
assert(Word:exists w,v=ValWord w).
{ cbn[eval extra.OPT_MMAP]in V;destruct(eval s(YeB 16))as[[[w]| | ]|];try discriminate V;injection V as <-;eauto. }
destruct Word as(w & ->).
destruct(YbE _ _ _ _ _ _(Ybc _ _ _(n2w 16)T)V First)as(_ & _ & Other1).
destruct(Ybi _ _ _ _ First)as(Lu & _).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite Lu;exact T).
assert(Nu:Ya u(strlit "ncap") (n2w(2*cap)))by(unfold Ya;rewrite Lu;exact N).
destruct(YcM _ _ _ _ _ _ Tail)as(z & Put & Ret).
destruct(YbE _ _ _(Var Local(strlit "ncap"))_ _(Ybc _ _ _(n2w 80)Tu)Nu Put)as(_ & Stored & _).
rewrite(YoG _ _ _ Ret);cbn[memory empty_locals set_locals].
exact Stored.
Qed.
Lemma YiXa {F} cap stride:@YdxO F cap stride Yarj.
Proof.
intros s t tab heap ret Rt Entry E a _ Apart.
apply(YcR1 s t tab heap cap stride ret Entry E a);apply Apart;unfold YFK;lia.
Qed.

 
Theorem Yewy {F}(s t:state 64 F)tab heap cap stride ret:
code s=Yi ->Ya s(strlit "t")tab ->Yo s heap ->w2n heap<=w2n Yy ->w2n tab+88<=dimword 64 ->
memaddrs s(tab+n2w 80)%w ->Yj s tab 80=panSem.Word(n2w cap) ->
memaddrs s(tab+n2w 8)%w ->Yj s tab 8=panSem.Word(n2w stride) ->
YjO cap stride ->YjW cap stride ->
evaluate(Yh guestFn_htab_grow,s)=(Some(panSem.Return ret),t) ->
forall a,w2n Yy<=w2n a ->(forall off,YFK off ->a<>(tab+n2w off)%w) ->memory t a=memory s a.
Proof.
intros Code T Hp Lim Rt D C Ds S Fits Large E.
assert(Post:@YdxO F cap stride YN9).
{ unfold YN9;apply(YewB _ _ _ _ _ _ stride);[discriminate|discriminate|discriminate|discriminate|lia|unfold YFK;lia|intros st H;exact(proj2 H)|apply Large;auto|apply Fits;auto|].
apply(YewB _ _ _ _ _ _ 32);[discriminate|discriminate|discriminate|discriminate|lia|unfold YFK;lia|intros;reflexivity|apply Large;auto|apply Fits;auto|].
apply(YewB _ _ _ _ _ _ 8);[discriminate|discriminate|discriminate|discriminate|lia|unfold YFK;lia|intros;reflexivity|apply Large;auto|apply Fits;auto|].
apply YiXa. }
rewrite grow_shape in E;destruct(returned_decl _ _ _ _ _ _ _ E)as(old & z & R & Body & ->).
rewrite(Ydn _ _ _ _ T D C)in R;injection R as <-.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(v & u & V & Tail & ->).
cbn[Yaf6 eval extra.OPT_MMAP set_var set_locals locals]in V;rewrite FLOOKUP_UPDATE in V.
change(Some(ValWord((n2w cap:word 64)*n2w 2)%w)=Some v)in V;rewrite word_mul_n2w,N.mul_comm in V;injection V as <-.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
assert(Tp:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v & last & R & End & ->).
rewrite(Ydn pre tab 8 _ Tp Ds S)in R;injection R as <-.
intros a High Apart.
lazymatch type of End with evaluate(_,?st)=_=>refine(Post st last tab heap ret Rt _ End a High Apart)end.
unfold Yam7,YwB,Ya,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto.
Qed.




 
Lemma YiWW {F}(s t:state 64 F)tab heap cap stride idx:
code s=Yi ->Ya s(strlit "t")tab ->Yo s heap ->w2n heap<=w2n Yy ->
w2n Yy<=w2n tab ->w2n tab+88<=dimword 64 ->
Yaj s tab 80(n2w cap) ->Yaj s tab 8(n2w stride) ->Yaj s tab 64 idx ->
YjO cap stride ->YjW cap stride ->evaluate(Yt0,s)=(None,t) ->
Yaj t tab 64 idx /\(forall cell,w2n Yy<=w2n cell ->
(forall off,YFK off ->cell<>(tab+n2w off)%w) ->memory t cell=memory s cell).
Proof.
intros Code T Hp Lim Hi Rt(Dc & Cap) (Ds & Str) (Dn & Idx)Fit Large E.
destruct(YbI _ _ _ _ _ E Logic.I)as(vs & pc & ls & rt & ret & mid & Args & Look & Body & _ & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "htab_grow")=Some([(strlit "t",One)],(Yh guestFn_htab_grow,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code in Look;rewrite Fn in Look.
destruct(_ && _)%bool in Look;[|discriminate Look].
injection Look as BP LS RT;subst pc ls rt.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in Body end.
pose proof(Yewy en mid tab heap cap stride ret Code eq_refl Hp Lim Rt Dc Cap Ds Str Fit Large Body)as Keep.
split;[split|exact Keep].
- change(memaddrs mid(tab+n2w 64)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Body));exact Dn.
- change(memory mid(tab+n2w 64)%w=panSem.Word idx);rewrite Keep;[exact Idx|rewrite Yq by lia;lia|].
intros off O Eq;apply Ydg in Eq;unfold YFK in O;try lia;change(dimword 64)with 18446744073709551616;lia.
Qed.
Theorem YjNa {F}(s t:state 64 F)tab heap cap stride next ret:
code s=Yi ->Ya s(strlit "t")tab ->Ydj s tab(n2w 0)next cap stride ->
Yo s heap ->w2n heap<=w2n Yy ->w2n Yy<=w2n tab ->w2n tab+88<=dimword 64 ->cap<dimword 64 ->
YjO cap stride ->YjW cap stride ->
evaluate(Yh guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->
forall cell,w2n Yy<=w2n cell ->
(forall off,(YFK off \/ off=64) ->cell<>(tab+n2w off)%w) ->memory t cell=memory s cell.
Proof.
intros Code T Head Hp Lim Hi Rt Small Fit Large Run cell Above Apart.
assert(Dist:cell<>(tab+n2w 64)%w)by(apply Apart;right;reflexivity).
destruct(Head _ _(or_introl eq_refl))as(Df & F0).
destruct(Head _ _(or_intror(or_introl eq_refl)))as(Dn & Nv).
rewrite YagK in Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(f & last & Read & Body & ->).
rewrite(Ydn _ _ _ _ T Df F0)in Read;injection Read as <-.
set(one:=set_var(strlit "f") (ValWord(n2w 0))s)in *.
assert(T1:Ya one(strlit "t")tab)by(apply Yav;[discriminate|exact T]).
assert(G:eval one YG8=Some(ValWord(n2w 0)))by(unfold one;cbn[YG8 eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
apply(YabB _ _ _ _ _ _ G)in Body.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(n & finish & Read & Tail & ->).
change(eval one(YeB 64)=Some n)in Read;rewrite(Ydn _ _ _ _ T1 Dn Nv)in Read;injection Read as <-.
set(two:=set_var(strlit "next") (ValWord next)one)in *.
assert(T2:Ya two(strlit "t")tab)by(apply Yav;[discriminate|exact T1]).
destruct(Ydl _ _ _ _ _(fun a b r R=>QcE.Yih(If Yza Yt0 panLang.Skip)eq_refl a b _ R)Tail)as(u & Guard & End).
destruct(Head 80 _(or_intror(or_intror(or_introl eq_refl))))as(Dc & C).
destruct(Head 8 _(or_intror(or_intror(or_intror eq_refl))))as(Ds & S).
assert(Test:eval two Yza=Some(ValWord(if cap<?w2n next then n2w 1 else n2w 0))).
{ unfold Yza;cbn[eval];rewrite(Ydn two tab 80 _ T2 Dc C).
assert(I:Ya two(strlit "next")next)by apply YaS;rewrite I;cbn[ValWord word_cmp];rewrite word_lo_w2n,w2n_n2w,N.mod_small by exact Small.
destruct(cap<?w2n next);reflexivity. }
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;rewrite Test in Guard.
destruct(N.ltb_spec cap(w2n next))as[Grow|No].
- change(evaluate(Yt0,two)=(None,u))in Guard.
destruct(YiWW two u tab heap cap stride next Code T2 Hp Lim Hi Rt(conj Dc C) (conj Ds S) (conj Dn Nv)Fit Large Guard)as(Slot & Frame).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite(proj1(YxW _ _ _ _ Guard));exact T2).
exact(eq_trans(YaNU u finish tab next ret Tu Slot End cell Dist)(Frame cell Above(fun off H=>Apart off(or_introl H)))).
- change(evaluate(panLang.Skip,two)=(None,u))in Guard;rewrite evaluate_eqn in Guard;injection Guard as <-.
exact(YaNU two finish tab next ret T2(conj Dn Nv)End cell Dist).
Qed.

 
Theorem Yf4g {F}(s t:state 64 F)tab heap cap stride ret:
code s=Yi ->Ya s(strlit "t")tab ->Yo s heap ->w2n heap<=w2n Yy ->
w2n Yy<=w2n tab ->w2n tab+88<=dimword 64 ->
memaddrs s(tab+n2w 80)%w ->Yj s tab 80=panSem.Word(n2w cap) ->
memaddrs s(tab+n2w 8)%w ->Yj s tab 8=panSem.Word(n2w stride) ->
YjO cap stride ->YjW cap stride ->
evaluate(Yh guestFn_htab_grow,s)=(Some(panSem.Return ret),t) ->
exists ns,memory t(tab+n2w 40)%w=panSem.Word ns /\w2n heap<=w2n ns /\w2n ns+(2*cap+1)*32<=w2n Yy.
Proof.
intros Code T Hp Lim Hi Rt D C Ds S Fits Large E.
rewrite grow_shape in E;destruct(returned_decl _ _ _ _ _ _ _ E)as(old & z & R & Body & ->).
rewrite(Ydn _ _ _ _ T D C)in R;injection R as <-.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(v & u & V & Tail & ->).
cbn[Yaf6 eval extra.OPT_MMAP set_var set_locals locals]in V;rewrite FLOOKUP_UPDATE in V.
change(Some(ValWord((n2w cap:word 64)*n2w 2)%w)=Some v)in V;rewrite word_mul_n2w,N.mul_comm in V;injection V as <-.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
assert(Tp:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v & last & R & End & ->).
rewrite(Ydn pre tab 8 _ Tp Ds S)in R;injection R as <-.
lazymatch type of End with evaluate(_,?st)=_=>set(e0:=st)in End end.
assert(E0:Yam7 e0 tab heap cap stride).
{ unfold Yam7,YwB,Ya,e0,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto. }
unfold YN9 in End.
destruct(YbZ2(strlit "keys")32(Var Local(strlit "stride"))_ cap stride stride e0 _ tab heap ret ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)
ltac:(lia)(fun st H=>proj2 H)(Large stride(or_introl eq_refl))(Fits stride(or_introl eq_refl))Rt E0 End)as(n1 & w1 & f1 & E1 & _ & _ & S1 & End1 & R1).
destruct(YbZ2(strlit "nodes")40(Const(n2w 32))_ cap stride 32 w1 _ tab n1 ret ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)
ltac:(lia)(fun st H=>eq_refl)(Large 32(or_intror(or_introl eq_refl)))(Fits 32(or_intror(or_introl eq_refl)))Rt E1 End1)as(n2 & w2 & f2 & E2 & _ & Slot & S2 & End2 & R2).
exists n1;split;[|split;[lia|]].
- change(memory last(tab+n2w 40)%w=panSem.Word n1);rewrite<-R1,<-R2.
assert(Hi40:w2n Yy<=w2n(tab+n2w 40)%w)by(rewrite Yq by lia;lia).
assert(Off:forall off,YFK off ->off<>40 ->(tab+n2w 40)%w<>(tab+n2w off)%w).
{ intros off O Ne Eq;apply Ydg in Eq;[lia|reflexivity|unfold YFK in O;change(dimword 64)with 18446744073709551616;lia]. }
destruct(YbZ2(strlit "order")48(Const(n2w 8))Yarj cap stride 8 w2 f2 tab n2 ret ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)
ltac:(lia)(fun st H=>eq_refl)(Large 8(or_intror(or_intror eq_refl)))(Fits 8(or_intror(or_intror eq_refl)))Rt E2 End2)as(n3 & w3 & f3 & E3 & K3 & _ & _ & End3 & R3).
rewrite<-R3,(YcR1 w3 f3 tab n3 cap stride ret E3 End3);[rewrite K3;[exact Slot|exact Hi40|apply Off;unfold YFK;lia]|apply Off;unfold YFK;lia|apply Off;unfold YFK;lia].
- destruct E2 as(_ & _ & _ & _ & _ & L2);lia.
Qed.

 
Theorem Yf4f {F}(s t:state 64 F)tab heap cap stride ret:
code s=Yi ->Ya s(strlit "t")tab ->Yo s heap ->w2n heap<=w2n Yy ->
w2n Yy<=w2n tab ->w2n tab+88<=dimword 64 ->
memaddrs s(tab+n2w 80)%w ->Yj s tab 80=panSem.Word(n2w cap) ->
memaddrs s(tab+n2w 8)%w ->Yj s tab 8=panSem.Word(n2w stride) ->
YjO cap stride ->YjW cap stride ->
evaluate(Yh guestFn_htab_grow,s)=(Some(panSem.Return ret),t) ->
Yj t tab 80=panSem.Word(n2w(2*cap)) /\
(forall off,(off=0 \/off=8 \/off=24 \/off=56 \/off=64 \/off=72) ->Yj t tab off=Yj s tab off).
Proof.
intros Code T Hp Lim Hi Rt D C Ds S Fits Large E.
split.
2:{ intros off O;unfold Yj;apply(Yewy s t tab heap cap stride ret Code T Hp Lim Rt D C Ds S Fits Large E).
- rewrite Yq by lia;lia.
- intros o G Eq;apply Ydg in Eq;unfold YFK in G;[lia|change(dimword 64)with 18446744073709551616;lia|change(dimword 64)with 18446744073709551616;lia]. }
rewrite grow_shape in E;destruct(returned_decl _ _ _ _ _ _ _ E)as(old & z & R & Body & ->).
rewrite(Ydn _ _ _ _ T D C)in R;injection R as <-.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(v & u & V & Tail & ->).
cbn[Yaf6 eval extra.OPT_MMAP set_var set_locals locals]in V;rewrite FLOOKUP_UPDATE in V.
change(Some(ValWord((n2w cap:word 64)*n2w 2)%w)=Some v)in V;rewrite word_mul_n2w,N.mul_comm in V;injection V as <-.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
assert(Tp:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v & last & R & End & ->).
rewrite(Ydn pre tab 8 _ Tp Ds S)in R;injection R as <-.
lazymatch type of End with evaluate(_,?st)=_=>set(e0:=st)in End end.
assert(E0:Yam7 e0 tab heap cap stride).
{ unfold Yam7,YwB,Ya,e0,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto. }
unfold YN9 in End.
destruct(YbZ2(strlit "keys")32(Var Local(strlit "stride"))_ cap stride stride e0 _ tab heap ret ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)
ltac:(lia)(fun st H=>proj2 H)(Large stride(or_introl eq_refl))(Fits stride(or_introl eq_refl))Rt E0 End)as(n1 & w1 & f1 & E1 & _ & _ & _ & End1 & R1).
destruct(YbZ2(strlit "nodes")40(Const(n2w 32))_ cap stride 32 w1 _ tab n1 ret ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)
ltac:(lia)(fun st H=>eq_refl)(Large 32(or_intror(or_introl eq_refl)))(Fits 32(or_intror(or_introl eq_refl)))Rt E1 End1)as(n2 & w2 & f2 & E2 & _ & _ & _ & End2 & R2).
destruct(YbZ2(strlit "order")48(Const(n2w 8))Yarj cap stride 8 w2 f2 tab n2 ret ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)
ltac:(lia)(fun st H=>eq_refl)(Large 8(or_intror(or_intror eq_refl)))(Fits 8(or_intror(or_intror eq_refl)))Rt E2 End2)as(n3 & w3 & f3 & E3 & _ & _ & _ & End3 & R3).
unfold Yj;change(memory last(tab+n2w 80)%w=panSem.Word(n2w(2*cap)));rewrite<-R1,<-R2,<-R3.
exact(YiW7 w3 f3 tab n3 cap stride ret E3 End3).
Qed.

Lemma Yewu {F}(s t:state 64 F)tab heap cap stride next:
code s=Yi ->Ya s(strlit "t")tab ->Yo s heap ->w2n heap<=w2n Yy ->
w2n Yy<=w2n tab ->w2n tab+88<=dimword 64 ->Ydj s tab(n2w 0)next cap stride ->memaddrs s(tab+n2w 40)%w ->
YjO cap stride ->YjW cap stride ->evaluate(Yt0,s)=(None,t) ->
Ya t(strlit "t")tab /\Ydj t tab(n2w 0)next(2*cap)stride /\
(exists ns,Yaj t tab 40 ns /\w2n heap<=w2n ns /\w2n ns+(2*cap+1)*32<=w2n Yy) /\
(forall cell,w2n Yy<=w2n cell ->(forall off,YFK off ->cell<>(tab+n2w off)%w) ->memory t cell=memory s cell).
Proof.
intros Code T Hp Lim Hi Rt Head D40 Fit Large E.
destruct(Head 80 _(or_intror(or_intror(or_introl eq_refl))))as(Dc & C).
destruct(Head 8 _(or_intror(or_intror(or_intror eq_refl))))as(Ds & S).
destruct(YbI _ _ _ _ _ E Logic.I)as(vs & pc & ls & rt & ret & mid & Args & Look & Body & _ & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "htab_grow")=Some([(strlit "t",One)],(Yh guestFn_htab_grow,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code in Look;rewrite Fn in Look.
destruct(_ && _)%bool in Look;[|discriminate Look].
injection Look as BP LS RT;subst pc ls rt.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in Body end.
pose proof(proj1(evaluate_invariants _ _ _ _ Body))as Dom.
destruct(Yf4f en mid tab heap cap stride ret Code eq_refl Hp Lim Hi Rt Dc C Ds S Fit Large Body)as(Cap & Keep).
destruct(Yf4g en mid tab heap cap stride ret Code eq_refl Hp Lim Hi Rt Dc C Ds S Fit Large Body)as(ns & Ns & Lo & Up).
split;[unfold Ya;exact T|split;[|split;[exists ns;split;[split;[change(memaddrs mid(tab+n2w 40)%w);rewrite Dom;exact D40|exact Ns]|split;[exact Lo|exact Up]]|exact(Yewy en mid tab heap cap stride ret Code eq_refl Hp Lim Rt Dc C Ds S Fit Large Body)]]].
- intros off w Case;change(memaddrs mid(tab+n2w off)%w /\Yj mid tab off=panSem.Word w);rewrite Dom.
destruct Case as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]].
+ rewrite(Keep 72 ltac:(lia));exact(Head 72 _(or_introl eq_refl)).
+ rewrite(Keep 64 ltac:(lia));exact(Head 64 _(or_intror(or_introl eq_refl))).
+ exact(conj Dc Cap).
+ rewrite(Keep 8 ltac:(lia));exact(conj Ds S).
Qed.

 
Theorem YjL7 {F}(s t:state 64 F)tab heap cap stride next ret:
code s=Yi ->Ya s(strlit "t")tab ->Ydj s tab(n2w 0)next cap stride ->memaddrs s(tab+n2w 40)%w ->
Yo s heap ->w2n heap<=w2n Yy ->w2n Yy<=w2n tab ->w2n tab+88<=dimword 64 ->cap<dimword 64 ->cap<w2n next ->
YjO cap stride ->YjW cap stride ->
evaluate(Yh guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->
ret=ValWord next /\Ydj t tab(n2w 0)(next+n2w 1)%w(2*cap)stride /\
(exists ns,Yaj t tab 40 ns /\w2n heap<=w2n ns /\w2n ns+(2*cap+1)*32<=w2n Yy) /\
(forall cell,w2n Yy<=w2n cell ->(forall off,(YFK off \/off=64) ->cell<>(tab+n2w off)%w) ->memory t cell=memory s cell).
Proof.
intros Code T Head D40 Hp Lim Hi Rt Small Grow Fit Large Run.
destruct(Head _ _(or_introl eq_refl))as(Df & F0).
destruct(Head _ _(or_intror(or_introl eq_refl)))as(Dn & Nv).
rewrite YagK in Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(f & last & Read & Body & ->).
rewrite(Ydn _ _ _ _ T Df F0)in Read;injection Read as <-.
set(one:=set_var(strlit "f") (ValWord(n2w 0))s)in *.
assert(T1:Ya one(strlit "t")tab)by(apply Yav;[discriminate|exact T]).
assert(G:eval one YG8=Some(ValWord(n2w 0)))by(unfold one;cbn[YG8 eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
apply(YabB _ _ _ _ _ _ G)in Body.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(n & finish & Read & Tail & ->).
change(eval one(YeB 64)=Some n)in Read;rewrite(Ydn _ _ _ _ T1 Dn Nv)in Read;injection Read as <-.
set(two:=set_var(strlit "next") (ValWord next)one)in *.
assert(T2:Ya two(strlit "t")tab)by(apply Yav;[discriminate|exact T1]).
destruct(Ydl _ _ _ _ _(fun a b r R=>QcE.Yih(If Yza Yt0 panLang.Skip)eq_refl a b _ R)Tail)as(u & Guard & End).
destruct(Head 80 _(or_intror(or_intror(or_introl eq_refl))))as(Dc & C).
assert(Test:eval two Yza=Some(ValWord(n2w 1))).
{ unfold Yza;cbn[eval];rewrite(Ydn two tab 80 _ T2 Dc C).
assert(I:Ya two(strlit "next")next)by apply YaS;rewrite I;cbn[ValWord word_cmp];rewrite word_lo_w2n,w2n_n2w,N.mod_small by exact Small.
destruct(N.ltb_spec cap(w2n next));[reflexivity|lia]. }
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;rewrite Test in Guard.
change(evaluate(Yt0,two)=(None,u))in Guard.
destruct(Yewu two u tab heap cap stride next Code T2 Hp Lim Hi Rt Head D40 Fit Large Guard)
as(Tu & Hu & (ns & (Du & Su) & Lo & Up) & Frame).
destruct(Ydvu u finish tab next(2*cap)stride ret Tu Hu End)as(Ret & Hf).
pose proof(YaNU u finish tab next ret Tu(Hu 64 _(or_intror(or_introl eq_refl)))End)as Fin.
split;[exact Ret|split;[exact Hf|split]].
- exists ns;split;[split|split;[exact Lo|exact Up]].
+ change(memaddrs finish(tab+n2w 40)%w);rewrite(proj1(evaluate_invariants _ _ _ _ End));exact Du.
+ change(memory finish(tab+n2w 40)%w=panSem.Word ns);rewrite Fin;[exact Su|].
intro Eq;apply Ydg in Eq;[discriminate|reflexivity|reflexivity].
- intros cell Above Apart.
change(memory finish cell=memory s cell);rewrite Fin by(apply Apart;right;reflexivity).
exact(Frame cell Above(fun off H=>Apart off(or_introl H))).
Qed.

 
Theorem YjL0 {F}(s t:state 64 F)tab heap cap stride next bit ret:
code s=Yi ->Ya s(strlit "t")tab ->Ya s(strlit "bit")bit ->
Ydj s tab(n2w 0)next cap stride ->memaddrs s(tab+n2w 40)%w ->
Yo s heap ->w2n heap<=w2n Yy ->w2n Yy<=w2n tab ->w2n tab+88<=dimword 64 ->cap<dimword 64 ->
cap<w2n next ->w2n next<=2*cap ->YjO cap stride ->YjW cap stride ->
evaluate(Yh guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->
ret=ValWord next /\(exists ns,Yaj t tab 40 ns /\w2n ns+(2*cap+1)*32<=w2n Yy) /\
(forall cell,w2n Yy<=w2n cell ->Ysv cell tab 88 ->memory t cell=memory s cell).
Proof.
intros Code T Bit Head D40 Hp Lim Hi Rt Small Grow Bound Fit Large Run.
change(evaluate(DecCall(strlit "n")One(strlit "htab_new_node")[Var Local(strlit "t")]Y71,s)=(Some(panSem.Return ret),t))in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & id & z & fin & A & L & Node & Tail & ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A;injection A as <-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_node")=Some([(strlit "t",One)],(Yh guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Code,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set(entry:=st)in * end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
destruct(YjL7 entry z tab heap cap stride next id Code eq_refl Head D40 Hp Lim Hi Rt Small Grow Fit Large Node)
as(-> & _ & (ns & Ns & _ & Up) & Keep).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yav;[discriminate|exact T]).
assert(Bp:Ya pre(strlit "bit")bit)by(apply Yav;[discriminate|exact Bit]).
assert(Nsp:Yaj pre tab 40 ns)by exact Ns.
destruct(YbsV pre fin tab ns next bit ret Tp(YaS _ _ _)Bp Nsp Tail)as(Id & _ & Writes).
assert(Rn:w2n ns+(2*cap+1)*32<=dimword 64)by(pose proof(w2n_lt Yy);lia).
assert(Out:forall cell,w2n Yy<=w2n cell ->~YTo ns next cell).
{ intros cell High;apply(Ya5q cell ns next(2*cap)Bound Rn);right;lia. }
assert(Hi40:w2n Yy<=w2n(tab+n2w 40)%w)by(rewrite Yq by lia;lia).
split;[exact Id|split].
- exists ns;split;[split|exact Up].
+ change(memaddrs fin(tab+n2w 40)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Tail));exact(proj1 Ns).
+ change(memory fin(tab+n2w 40)%w=panSem.Word ns);rewrite Writes,YUG by exact(Out _ Hi40);exact(proj2 Ns).
- intros cell High Apart;change(memory fin cell=memory s cell).
rewrite Writes,YUG by exact(Out _ High).
change(memory z cell=memory s cell);apply Keep;[exact High|].
intros off O;apply Ybsr;[unfold YFK in O;lia|exact Rt|exact Apart].
Qed.

 
Theorem YiXF {F}(s t:state 64 F)(tab heap ni nl n p bit a:word 64)cap stride ret:
code s=Yi ->Ya s(strlit "t")tab ->Ya s(strlit "d")bit ->
Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->
Ydj s tab(n2w 0)ni cap stride ->memaddrs s(tab+n2w 40)%w ->
Yo s heap ->w2n heap<=w2n Yy ->w2n Yy<=w2n tab ->w2n tab+88<=dimword 64 ->cap<dimword 64 ->
cap<w2n ni ->w2n ni<=2*cap ->w2n nl<=2*cap ->w2n n<=2*cap ->w2n p<=2*cap ->
YjO cap stride ->YjW cap stride ->
evaluate(Yo7,s)=(Some(panSem.Return ret),t) ->
w2n Yy<=w2n a ->Ysv a tab 88 ->memory t a=memory s a.
Proof.
intros Code T Bit L N P Head D40 Hp Lim Hi Rt Small Grow BI BL BN BP Fit Large Run High Apart.
change Yo7 with(DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]Yus)in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,Bit in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(Yh guestFn_htab_new_internal,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
destruct(YjL0 entry z tab heap cap stride ni bit id Code eq_refl eq_refl Head D40 Hp Lim Hi Rt Small Grow BI Fit Large Call)
as(-> & (ns & Ns & Up) & Keep).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
assert(Tp:Ya pre(strlit "t")tab)by(apply Yav;[discriminate|exact T]).
assert(Read:eval pre(YeB 40)=Some(ValWord ns))by exact(Ydn _ _ _ _ Tp(proj1 Ns)(proj2 Ns)).
assert(Rn:w2n ns+(2*cap+1)*32<=dimword 64)by(pose proof(w2n_lt Yy);lia).
assert(Room:Y4z tab ns ns ns 32(2*cap))by(unfold Y4z;repeat split;lia).
assert(Ap:YEm a tab ns ns ns 32(2*cap))by(unfold YEm,Ysv;repeat split;[exact Apart|right;lia..]).
change(memory fin a=memory s a);transitivity(memory pre a).
- apply(YeZz pre fin tab ns ns ns ni nl n p a 32(2*cap)ret Room Ap BI BL BN BP Tp Read(YaS _ _ _));try exact Tail;try(apply Yav;[discriminate|assumption]).
- exact(Keep a High Apart).
Qed.

 
Theorem Yikw {F}(s t:state 64 F)(tab keys nodes ord pos next n p bit heap a:word 64)size stride cap value ret:
Y4z tab keys nodes ord stride cap ->YEm a tab keys nodes ord stride cap ->
Yml s tab keys nodes ord pos size stride cap ->Ydj s tab(n2w 0)next cap stride ->
w2n next=cap ->w2n pos<cap ->1<=cap ->w2n n<=cap ->w2n p<=cap ->2*cap<dimword 64 ->
Yo s heap ->w2n heap<=w2n Yy ->w2n Yy<=w2n tab ->
YjO cap stride ->YjW cap stride ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")bit ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Ya s(strlit "n")n ->Ya s(strlit "p")p ->
evaluate(Yka,s)=(Some(panSem.Return ret),t) ->w2n Yy<=w2n a ->memory t a=memory s a.
Proof.
intros Room Ap Lay Head Nx Ps Pos1 Bn Bp Small Hp Lim Hi Fit Large M T Bit V N P Run High.
change Yka with(DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]Yo7)in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(B:w2n next<=cap)by lia.
destruct(Ya43 entry z tab next size stride keys nodes ord pos cap value id M eq_refl eq_refl Head B Ps Lay Call)as(_ & _ & -> & Gz & Next & Layout).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
assert(Ni:w2n(next+n2w 1)%w=w2n next+1).
{ rewrite<-(n2w_w2n next)at 1;rewrite word_add_n2w,w2n_n2w,N.mod_small;[reflexivity|lia]. }
pose proof Layout as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Ns & _).
destruct Room as(Rt & Rk & Rn & Ro);destruct Ap as(St & Sk & Sn & So).
change(memory fin a=memory s a);transitivity(memory pre a).
- apply(YiXF pre fin tab heap(next+n2w 1)%w next n p bit a cap stride ret);try exact Tail;try exact High;try exact St;try exact Rt;try exact Fit;try exact Large;try exact Hi;try exact Lim;
try(rewrite Ni;lia);try lia;try apply YaS;try(apply Yav;[discriminate|assumption]).
+ exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M)).
+ exact Next.
+ exact(proj1 Ns).
+ unfold Yo;change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord heap));rewrite Gz;exact Hp.
- exact(YeK4 entry z tab next keys nodes ord pos a size stride cap value _ M eq_refl eq_refl Head B Ps Lay Call(conj Rt(conj Rk(conj Rn Ro)))(conj St(conj Sk(conj Sn So)))).
Qed.

Lemma Yjf1 {F}(s t:state 64 F)(tab keys nodes ord pos next root bits d bit heap a:word 64)live tag size stride cap value ret:
Y4z tab keys nodes ord stride cap ->YEm a tab keys nodes ord stride cap ->
Yml s tab keys nodes ord pos size stride cap ->Ydj s tab(n2w 0)next cap stride ->
w2n next=cap ->w2n pos<cap ->1<=cap ->2*cap<dimword 64 ->
Yo s heap ->w2n heap<=w2n Yy ->w2n Yy<=w2n tab ->YjO cap stride ->YjW cap stride ->
Ypf s nodes bits live tag ->live root ->(forall i,live i ->w2n i<=cap) ->w2n d<=w2n bits ->
eval s(Ywq 40)=Some(ValWord nodes) ->eval s(Ywq 56)=Some(ValWord root) ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(YG9 Yka,s)=(Some(panSem.Return ret),t) ->w2n Yy<=w2n a ->memory t a=memory s a.
Proof.
intros Room Ap Lay Head Nx Ps Pos1 Small Hp Lim Hi Fit Large O Live B Cut Nodes Root M T D V Run High.
destruct(YbIy s t Yka nodes root bits live tag d ret O Live D Cut Nodes Root Run)
as(u & fin & (i & p & I & Li & P & Lp) & Fr & Keep & Tail & End).
change(memory(Yl t)a=memory(Yl s)a);rewrite<-End,<-Fr.
assert(Mu:mapped u)by(change(mapped(Yl u));rewrite Fr;exact M).
assert(Layu:Yml u tab keys nodes ord pos size stride cap)
by(change(Yml(Yl u)tab keys nodes ord pos size stride cap);rewrite Fr;exact Lay).
assert(Headu:Ydj u tab(n2w 0)next cap stride)
by(change(Ydj(Yl u)tab(n2w 0)next cap stride);rewrite Fr;exact Head).
assert(Bp:w2n p<=cap)by(destruct Lp as[->|L];[change(0<=cap);lia|exact(B p L)]).
assert(Hpu:Yo u heap)by(unfold Yo;change(FLOOKUP(globals(Yl u))(strlit "heap_ptr")=Some(ValWord heap));rewrite Fr;exact Hp).
refine(Yikw u fin tab keys nodes ord pos next i p d heap a size stride cap value ret Room Ap Layu Headu Nx Ps Pos1(B i Li)Bp Small Hpu Lim Hi Fit Large Mu _ _ _ I P Tail High).
- unfold Ya;rewrite Keep;[exact T|vm_compute;reflexivity|discriminate|discriminate|discriminate].
- unfold Ya;rewrite Keep;[exact D|vm_compute;reflexivity|discriminate|discriminate|discriminate].
- rewrite Keep;[exact V|vm_compute;reflexivity|discriminate|discriminate|discriminate].
Qed.



Theorem Yh7f {F}(s t:state 64 F)(tab keys nodes ord pos next root leaf b ka heap a:word 64)live tag size stride cap value ret:
Y4z tab keys nodes ord stride cap ->YEm a tab keys nodes ord stride cap ->
Yml s tab keys nodes ord pos size stride cap ->Ydj s tab(n2w 0)next cap stride ->
w2n next<=cap ->w2n pos<cap ->1<=cap ->2*cap<dimword 64 ->size*8<dimword 64 ->
Yo s heap ->w2n heap<=w2n Yy ->w2n Yy<=w2n tab ->YjO cap stride ->YjW cap stride ->w2n Yy<=w2n a ->
Ypf s nodes(n2w size*n2w 8)%w live tag ->live root ->(forall i,live i ->w2n i<=cap) ->
Yaj s tab 40 nodes ->Yaj s tab 56 root ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")b ->eval s YpW=Some(ValWord ka) ->
Ya s(strlit "klen")(n2w size) ->(size=20 \/size=52) ->Ya s(strlit "leaf")leaf ->w2n leaf<=cap ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(Ysg,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros Room Ap Lay Head Nx Ps Pos1 Small Bsz Hp Lim Hi Fit Large High O Live B Ns Rs M T K A Len Width L Bl V Run.
destruct(Yei4 s t tab keys nodes ord pos next root leaf b ka a live tag size stride cap value ret Room Ap Lay Head ltac:(lia)Bsz O Live B Ns Rs M T K A Len Width L Bl V Run)
as[Kept|(No & f & g & d & fin & Dsm & New & Frame)];[exact Kept|].
assert(Eqc:w2n next=cap)by lia.
change(memory(Yl t)a=memory s a);rewrite Frame;change(memory fin a=memory s a).
lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st)in New end.
assert(Fp:Yl pre=Yl s)by reflexivity.
assert(Tp:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Mp:mapped pre)by exact M.
assert(Lay':Yml pre tab keys nodes ord pos size stride cap)by(change(Yml(Yl pre)tab keys nodes ord pos size stride cap);rewrite Fp;exact Lay).
assert(Head':Ydj pre tab(n2w 0)next cap stride)by(change(Ydj(Yl pre)tab(n2w 0)next cap stride);rewrite Fp;exact Head).
assert(O':Ypf pre nodes(n2w size*n2w 8)%w live tag)by(change(Ypf(Yl pre)nodes(n2w size*n2w 8)%w live tag);rewrite Fp;exact O).
assert(Hpp:Yo pre heap)by exact Hp.
assert(Bits:w2n(n2w size*n2w 8:word 64)=size*8)by(rewrite word_mul_n2w,w2n_n2w,N.mod_small;[reflexivity|exact Bsz]).
change(memory fin a=memory pre a).
refine(Yjf1 pre fin tab keys nodes ord pos next root(n2w size*n2w 8)%w d d heap a live tag size stride cap value ret
Room Ap Lay' Head' Eqc Ps Pos1 Small Hpp Lim Hi Fit Large O' Live B ltac:(rewrite Bits;lia)(Ydn _ _ _ _ Tp(proj1 Ns)(proj2 Ns))
(Ydn _ _ _ _ Tp(proj1 Rs)(proj2 Rs))Mp Tp _ _ New High).
+ unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+ unfold pre;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V.
Qed.



Theorem YkbO {F}(s t:state 64 F)(tab keys nodes ord pos next root b heap a:word 64)live tag size stride cap value ret:
Y4z tab keys nodes ord stride cap ->YEm a tab keys nodes ord stride cap ->
Yml s tab keys nodes ord pos size stride cap ->Ydj s tab(n2w 0)next cap stride ->
w2n next<=cap ->w2n pos<cap ->1<=cap ->2*cap<dimword 64 ->size*8<dimword 64 ->(size=20 \/size=52) ->
Yo s heap ->w2n heap<=w2n Yy ->w2n Yy<=w2n tab ->YjO cap stride ->YjW cap stride ->w2n Yy<=w2n a ->
Ypf s nodes(n2w size*n2w 8)%w live tag ->live root ->(forall i,live i ->w2n i<=cap) ->(forall i,live i ->i<>n2w 0) ->
Yaj s tab 56 root ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")b ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros Room Ap Lay Head Nx Ps Pos1 Small Bsz Width Hp Lim Hi Fit Large High O Live B NZ Rs M T K V Run.
pose proof Lay as(_ & _ & _ & _ & _ & _ & Len & Str & Ks & Ns & _).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len & last1 & Read & R1 & ->).
change(eval s(YeB 0)=Some len)in Read;rewrite(Ydn _ _ _ _ T(proj1 Len) (proj2 Len))in Read;injection Read as <-.
destruct(returned_decl _ _ _ _ _ _ _ R1)as(str & last2 & ReadS & R2 & ->).
assert(T1:Ya(set_var(strlit "klen")(ValWord(n2w size))s)(strlit "t")tab)by(apply Yav;[discriminate|exact T]).
change(eval(set_var(strlit "klen")(ValWord(n2w size))s)(YeB 8)=Some str)in ReadS.
rewrite(Ydn _ _ _ _ T1(proj1 Str)(proj2 Str))in ReadS;injection ReadS as <-.
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in * end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ya8 _ _ _ _ _ _ _ _ R2)as(vs & bd & ls & rt & val & z & u & A & L & Call & Tail & ->);clear Run R1 R2.
cbn[extra.OPT_MMAP eval]in A;rewrite Tb in A;destruct(FLOOKUP(locals before)(strlit "key"))eqn:Kb;[injection A as <-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[|discriminate L].
injection L as Bd LS RT;subst bd ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
destruct(Yb26 entry z tab(n2w size)nodes root live tag val eq_refl Len Ns Rs O Live Call)as(leaf & -> & Valid & _).
pose proof(YzV entry z _(proj1 M)Call)as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(keyptr & last & KR & End & ->).
lazymatch type of KR with eval ?q _=_=>set(lookup_end:=q)in * end.
assert(Tl:Ya lookup_end(strlit "t")tab)by(unfold lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(KSlot:Yaj lookup_end tab 32 keys)by(change(Yaj(Yl z)tab 32 keys);rewrite Frame;exact Ks).
change(eval lookup_end(YeB 32)=Some keyptr)in KR;rewrite(Ydn _ _ _ _ Tl(proj1 KSlot)(proj2 KSlot))in KR;injection KR as <-.
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st)in * end.
assert(F0:Yl st0=Yl s)by exact Frame.
assert(Lf:Ya st0(strlit "leaf")leaf)by(unfold st0,lookup_end,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq(If Ym6 YrW panLang.Skip)Ysg,st0)=(Some(panSem.Return ret),last))in End.
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in End;cbn[evaluate_body Ym6 eval]in End;rewrite Lf in End.
cbn[ValWord asm.word_cmp]in End.
destruct(bool_decide(leaf=n2w 0))eqn:Z in End.
{ apply bool_decide_spec in Z;exfalso;exact(NZ leaf Valid Z). }
cbn in End;rewrite evaluate_eqn in End;cbn[evaluate_body]in End.
change(evaluate(Ysg,st0)=(Some(panSem.Return ret),last))in End.
assert(Same:memory st0 a=memory s a)by(change(memory(Yl st0)a=memory(Yl s)a);rewrite F0;reflexivity).
change(memory last a=memory s a);rewrite<-Same.
assert(Hpst:Yo st0 heap)by(unfold Yo;change(FLOOKUP(globals(Yl st0))(strlit "heap_ptr")=Some(ValWord heap));rewrite F0;exact Hp).
assert(Adr:eval st0 YpW=Some(ValWord(keys+leaf*n2w stride)%w)).
{ unfold YpW,st0,lookup_end,before;cbn[eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some(ValWord(keys+(leaf*n2w stride+n2w 0))%w)=Some(ValWord(keys+leaf*n2w stride)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(Mst:mapped st0)by(change(mapped(Yl st0));rewrite F0;exact M).
refine(Yh7f st0 last tab keys nodes ord pos next root leaf b(keys+leaf*n2w stride)%w heap a live tag size stride cap value ret Room Ap
ltac:(change(Yml(Yl st0)tab keys nodes ord pos size stride cap);rewrite F0;exact Lay)
ltac:(change(Ydj(Yl st0)tab(n2w 0)next cap stride);rewrite F0;exact Head)
Nx Ps Pos1 Small Bsz Hpst Lim Hi Fit Large High ltac:(change(Ypf(Yl st0)nodes(n2w size*n2w 8)%w live tag);rewrite F0;exact O)Live B
ltac:(change(Yaj(Yl st0)tab 40 nodes);rewrite F0;exact Ns)
ltac:(change(Yaj(Yl st0)tab 56 root);rewrite F0;exact Rs)Mst _ _ Adr _ Width Lf(B leaf Valid)_ End).
- unfold st0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tl.
- unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K.
- unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- unfold st0,lookup_end,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V.
Qed.
End Q2o.

Module QTg.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import finite_map.
Import words.
Import lemmas.
Import string.
Import Base Classical.
Import Ast.
Import Qat Qay QaH Qme Qfi QQ Qb6 QmE Qgn QY.
Import Qad QgV Qae QaJ QaX QaC QfZ QmG QaY Qap Qdl Qik Qbc.
Import QT QN Qa0 Qea Qbd QgP Qb1F QbIP Qb8a QJ1 Q9A QsR QZ Qa7 Q1v Q00 QOA Qaq Qd0 QwH Qds Qbji Qaar QLC QuL Qvx QaI Qabh QuM Qacj Qxo Q8E QKv QabS QGK QvE QMh Qac Qac5 QOt QmM QsO Qack Q2n QcD QaF Qak QU Qav.
Open Scope N_scope.
Local Opaque evaluate Yi.

 
Lemma Yb4k(nodes i j:word 64)cap x y:
w2n nodes+(cap+1)*32<=dimword 64 ->w2n i<=cap ->w2n j<=cap ->x<32 ->y<32 ->
YbJ nodes i(n2w x)=YbJ nodes j(n2w y) ->i=j /\x=y.
Proof.
intros Room I J X Y E;apply(f_equal w2n)in E.
assert(Small:forall off,off<32 ->w2n(n2w off:word 64)=off)by
(intros off Bound;rewrite w2n_n2w,N.mod_small;[reflexivity|change(off<18446744073709551616);lia]).
rewrite(YqO nodes i(n2w x)cap),(YqO nodes j(n2w y)cap)in E;
try rewrite Small by assumption;try lia.
rewrite !Small in E by assumption;assert(A:w2n i=w2n j)by lia;split;[rewrite <-(n2w_w2n i),<-(n2w_w2n j),A;reflexivity|lia].
Qed.
Lemma YgSF path(m:word 64->word_lab 64)c:
replay_links path m c=m c \/exists w,replay_links path m c=panSem.Word w /\List.In(c,w)path.
Proof.
revert m;induction path as[|(dst,w)tl IH];intros m;cbn[replay_links];[left;reflexivity|].
destruct(IH(YaFn dst w m))as[E|(v & E & In)];[|right;exists v;split;[exact E|right;exact In]].
rewrite E;unfold YaFn;destruct(decide(c=dst))as[->|_];[right;exists w;split;[reflexivity|left;reflexivity]|left;reflexivity].
Qed.

Ltac refute_field NoAlias Hdr :=
match goal with
| E:YbJ ?nodes ?a(n2w ?x)=YbJ ?nodes ?b(n2w ?y) |- _ =>
exact(NoAlias a b x y ltac:(assumption)ltac:(assumption)ltac:(lia)ltac:(lia)
ltac:(first[right;lia|left;congruence|left;let Q:=fresh in intro Q;rewrite Q in *;contradiction])E)
| E:(?tab+n2w 56)%w=YbJ ?nodes ?b(n2w ?y) |- _ =>exact(Hdr b y ltac:(assumption)ltac:(lia)E)
end.

Theorem YgR6 {F}(s t:state 64 F)tab nodes cap ni nl n p d bits live tag ret:
YuJ tab nodes cap ->w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->
ni<>nl ->ni<>n ->nl<>n ->ni<>p ->~live ni ->~live nl ->live n ->(forall i,live i ->w2n i<=cap) ->
d<>bits ->w2n d<=w2n bits ->
Ypf s nodes bits live tag ->Ykm s nodes ni 24 d ->Ykm s nodes nl 24 bits ->
memaddrs s(YbJ nodes ni(n2w 8)) ->memaddrs s(YbJ nodes ni(n2w 16)) ->
Ya s(strlit "t")tab ->eval s(YeB 40)=Some(ValWord nodes) ->
Ya s(strlit "ni")ni ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->
evaluate(Yus,s)=(Some(panSem.Return ret),t) ->
Ypf t nodes bits(YkM live ni nl)(Ymu tag ni nl d bits).
Proof.
intros Sep BI BL BN BP D1 D2 D3 D4 Fi Fl Ln Bound Dn Dw O Vi Vl Mi8 Mi16 T R I L S P Run.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
destruct(YeZB _ _ _ _ _ _ _ _ _ T R I L S P Run)as(lo & hi & dst & Pair & Target & Mem).
pose proof Sep as(Rt & Rn & HS).
assert(NoAlias:forall i j x y,w2n i<=cap ->w2n j<=cap ->x<32 ->y<32 ->(i<>j \/x<>y) ->
YbJ nodes i(n2w x)<>YbJ nodes j(n2w y)).
{ intros i j x y Bi Bj Bx By Diff Eq;destruct(Yb4k nodes i j cap x y Rn Bi Bj Bx By Eq);tauto. }
assert(Hdr:forall i x,w2n i<=cap ->x<32 ->(tab+n2w 56)%w<>YbJ nodes i(n2w x)).
{ intros i x B X;apply(Yyl tab nodes cap i(n2w x)56 Sep B);[rewrite w2n_n2w,N.mod_small;[exact X|change(x<18446744073709551616);lia]|lia]. }
assert(Cell:forall c,memory t c=memory s c \/exists w,memory t c=panSem.Word w /\List.In(c,w)
[(YbJ nodes ni(n2w 0),p);(YbJ nodes nl(n2w 0),ni);(YbJ nodes n(n2w 0),ni);
(YbJ nodes ni(n2w 8),lo);(YbJ nodes ni(n2w 16),hi);(dst,ni)])
by(intros c;rewrite Mem;apply YgSF).
assert(LoHi:(lo=nl \/lo=n) /\(hi=nl \/hi=n))by(destruct Pair as[(-> & ->)|(-> & ->)];auto).
assert(Keep24:forall j,w2n j<=cap ->j<>p \/True ->memory t(YbJ nodes j(n2w 24))=memory s(YbJ nodes j(n2w 24))).
{ intros j Bj _;destruct(Cell(YbJ nodes j(n2w 24)))as[E|(w & _ & In)];[exact E|exfalso].
cbn[List.In]in In;repeat destruct In as[E|In];try contradiction;apply(f_equal fst)in E;cbn[fst]in E;
destruct Target as[->|[->| ->]];refute_field NoAlias Hdr. }
assert(Ni8:memory t(YbJ nodes ni(n2w 8))=panSem.Word lo /\memory t(YbJ nodes ni(n2w 16))=panSem.Word hi).
{ rewrite Mem;cbn[replay_links];unfold YaFn.
destruct Target as[->|[->| ->]];split;
repeat match goal with |-context[if decide(?a = ?b)then _ else _]=>
first[constr_eq a b;destruct(decide(a=b));[|contradiction]
|let D:=fresh in assert(D:a<>b)by(intro;refute_field NoAlias Hdr||(symmetry in H;refute_field NoAlias Hdr));destruct(decide(a=b));[contradiction|clear D]]end;reflexivity. }
intros i Live;unfold Ymu.
destruct(decide(i=ni))as[->|Nni];[|destruct(decide(i=nl))as[->|Nnl]].
- split;[split;[unfold Yfa;rewrite Keep24 by auto;exact(proj1 Vi)|rewrite Dom;exact(proj2 Vi)]|split;[exact Dw|intros _]].
exists lo,hi;split;[split;[exact(proj1 Ni8)|rewrite Dom;exact Mi8]|split;[split;[exact(proj2 Ni8)|rewrite Dom;exact Mi16]|]].
unfold YkM;destruct LoHi as[[-> | ->][-> | ->]];split;auto.
- split;[split;[unfold Yfa;rewrite Keep24 by auto;exact(proj1 Vl)|rewrite Dom;exact(proj2 Vl)]|split;[lia|intros Ne;contradiction]].
- destruct Live as[Lv|[E|E]];[|contradiction|contradiction].
assert(Bi:w2n i<=cap)by exact(Bound i Lv).
destruct(O i Lv)as(Vt & W & Edges).
split;[split;[unfold Yfa;rewrite Keep24 by auto;exact(proj1 Vt)|rewrite Dom;exact(proj2 Vt)]|split;[exact W|intros Ne]].
destruct(Edges Ne)as(l & h & Vl8 & Vh16 & Ll & Lh).
assert(Child:forall k c,(k=8 \/k=16) ->Yfa s nodes i k c ->
Yfa t nodes i k c \/Yfa t nodes i k ni).
{ intros k c K Old;unfold Yfa in *;destruct(Cell(YbJ nodes i(n2w k)))as[E|(w & E & In)];[left;rewrite E;exact Old|right;rewrite E].
cbn[List.In]in In;repeat destruct In as[Eq|In];try contradiction;pose proof(f_equal snd Eq)as Ev;apply(f_equal fst)in Eq;cbn[fst snd]in Eq,Ev;subst w;try reflexivity;exfalso;
destruct K as[->| ->];destruct Target as[->|[->| ->]];try refute_field NoAlias Hdr. }
destruct(Child 8 l(or_introl eq_refl)(proj1 Vl8))as[C8|C8];destruct(Child 16 h(or_intror eq_refl)(proj1 Vh16))as[C16|C16];
[exists l,h|exists l,ni|exists ni,h|exists ni,ni];
(split;[split;[assumption|rewrite Dom;exact(proj2 Vl8)]|split;[split;[assumption|rewrite Dom;exact(proj2 Vh16)]|]]);
unfold YkM;auto.
Qed.

Lemma YeFG {F}(s t:state 64 F)nodes bits live tag:
memaddrs t=memaddrs s ->
(forall j k,live j ->(k=8 \/k=16 \/k=24) ->memory t(YbJ nodes j(n2w k))=memory s(YbJ nodes j(n2w k))) ->
Ypf s nodes bits live tag ->Ypf t nodes bits live tag.
Proof.
intros Dom Keep O i L;destruct(O i L)as((V & M) & W & E).
split;[split;[unfold Yfa;rewrite Keep by auto;exact V|rewrite Dom;exact M]|split;[exact W|intros Ne]].
destruct(E Ne)as(l & h & (Vl & Ml) & (Vh & Mh) & Ll & Lh);exists l,h.
split;[split;[unfold Yfa;rewrite Keep by auto;exact Vl|rewrite Dom;exact Ml]|split;[split;[unfold Yfa;rewrite Keep by auto;exact Vh|rewrite Dom;exact Mh]|auto]].
Qed.

 
Lemma Yghv {F}(s t:state 64 F)tab next size stride keys nodes order pos cap value ret bits live tag:
mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Ydj s tab(n2w 0)next cap stride ->w2n next<=cap ->w2n pos<cap ->
Yml s tab keys nodes order pos size stride cap ->
YS keys((cap+1)*stride)nodes((cap+1)*32) ->
(forall i,live i ->w2n i<=cap /\i<>next) ->Ypf s nodes bits live tag ->
evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->Ypf t nodes bits live tag.
Proof.
intros M T V Head B P Lay KN Live O Run.
pose proof Lay as(Dist & _ & Pos & Width & _ & Rk & _).
pose proof Dist as(Rt & Rn & Ro & _).
apply(YeFG s t);[exact(proj1(evaluate_invariants _ _ _ _ Run))| |exact O].
intros j k Lj K;destruct(Live j Lj)as(Bj & Nj).
assert(Kb:k<32)by lia.
assert(Fw:w2n(YbJ nodes j(n2w k))=w2n nodes+w2n j*32+k).
{ rewrite(YqO nodes j(n2w k)cap Rn Bj);[rewrite w2n_n2w,N.mod_small;[reflexivity|change(k<18446744073709551616);lia]|rewrite w2n_n2w,N.mod_small;[exact Kb|change(k<18446744073709551616);lia]]. }
destruct(YaUY tab nodes order cap j pos Dist Bj ltac:(lia))as(Hd & _ & Od).
assert(Kw:w2n(n2w k:word 64)<32)by(rewrite w2n_n2w,N.mod_small;[exact Kb|change(k<18446744073709551616);lia]).
apply(YbTS s t tab next size stride keys nodes order pos cap value ret M T V Head B P Lay Run).
- assert(Nm:w2n next*stride<=cap*stride)by(apply N.mul_le_mono_r;exact B).
unfold YS in KN;destruct KN as[KN|KN];[right|left];nia.
- intros(off & In & Eq);destruct(Yb4k nodes j next cap k off Rn Bj B Kb ltac:(cbn in In;lia)Eq)as(Ej & _);exact(Nj Ej).
- exact(Od _ Kw).
- intro Eq;exact(Hd 24 _ ltac:(lia)Kw(eq_sym Eq)).
- intro Eq;exact(Hd 64 _ ltac:(lia)Kw(eq_sym Eq)).
Qed.

 
Lemma YjhS {F}(s t:state 64 F)(tab nodes next cw bit:word 64)cap ret bits live tag:
code s=Yi ->Ya s(strlit "t")tab ->Ya s(strlit "bit")bit ->
YC0 s tab next cw ->w2n next<=w2n cw ->Yaj s tab 40 nodes ->
YuJ tab nodes cap ->w2n next<=cap ->(forall i,live i ->w2n i<=cap /\i<>next) ->
memaddrs s(YbJ nodes next(n2w 24)) ->Ypf s nodes bits live tag ->
evaluate(Yh guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->
ret=ValWord next /\Ypf t nodes bits live tag /\Ykm t nodes next 24 bit.
Proof.
intros C T Bit Head B Ns Sep Bn Live M24 O Run.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
destruct(Ya08 s t tab nodes next cw bit ret C T Bit Head B Ns Run)as(Ret & Words).
pose proof Sep as(Rt & Rn & _).
split;[exact Ret|split].
- apply(YeFG s t);[exact Dom| |exact O].
intros j k Lj K;destruct(Live j Lj)as(Bj & Nj).
assert(Kb:k<32)by lia.
rewrite Words,YUG.
+ destruct(decide _)as[E|_];[exfalso|reflexivity].
apply(Yyl tab nodes cap j(n2w k)64 Sep Bj);[rewrite w2n_n2w,N.mod_small;[exact Kb|change(k<18446744073709551616);lia]|lia|symmetry;exact E].
+ intros(off & In & Eq);destruct(Yb4k nodes j next cap k off Rn Bj Bn Kb ltac:(cbn in In;lia)Eq)as(Ej & _);exact(Nj Ej).
- split;[unfold Yfa;rewrite Words;unfold initialized_word,Yade|rewrite Dom;exact M24].
destruct(decide(_=YbJ nodes next(n2w 24)))as[_|Ne];[reflexivity|contradiction].
Qed.

Lemma YgR3 {F}(s t:state 64 F)tab nodes cap ni nl n p ret:
YuJ tab nodes cap ->w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->
Ya s(strlit "t")tab ->eval s(YeB 40)=Some(ValWord nodes) ->
Ya s(strlit "ni")ni ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->
evaluate(Yus,s)=(Some(panSem.Return ret),t) ->
memaddrs t=memaddrs s /\(forall off,off<88 ->off<>56 ->memory t(tab+n2w off)%w=memory s(tab+n2w off)%w) /\
(memory t(tab+n2w 56)%w=memory s(tab+n2w 56)%w \/memory t(tab+n2w 56)%w=panSem.Word ni).
Proof.
intros Sep BI BL BN BP T R I L S P Run.
split;[exact(proj1(evaluate_invariants _ _ _ _ Run))|].
destruct(YeZB _ _ _ _ _ _ _ _ _ T R I L S P Run)as(lo & hi & dst & Pair & Target & Mem).
assert(Node:forall i x off,w2n i<=cap ->x<32 ->off<88 ->(tab+n2w off)%w<>YbJ nodes i(n2w x)).
{ intros i x off B X O;apply(Yyl tab nodes cap i(n2w x)off Sep B);[rewrite w2n_n2w,N.mod_small;[exact X|change(x<18446744073709551616);lia]|exact O]. }
pose proof Sep as(Rt & _).
assert(Off:forall a b,a<88 ->b<88 ->a<>b ->(tab+n2w a)%w<>(tab+n2w b)%w).
{ intros a b A B D E;apply Ydg in E;[contradiction|change(dimword 64)with 18446744073709551616;lia..]. }
split.
- intros off O N56;rewrite Mem;match goal with |-replay_links ?path _ _=_ =>destruct(YgSF path(memory s)(tab+n2w off)%w)as[E|(w & _ & In)];[exact E|exfalso]end.
cbn[List.In]in In;repeat destruct In as[E|In];try contradiction;apply(f_equal fst)in E;cbn[fst]in E;
destruct Target as[->|[->| ->]];
lazymatch type of E with
|YbJ nodes ?i(n2w ?x)=_ =>exact(Node i x off ltac:(assumption)ltac:(lia)O(eq_sym E))
|(tab+n2w 56)%w=_ =>exact(Off 56 off ltac:(lia)O ltac:(lia)E)
end.
- destruct Target as[->|[->| ->]];[right|left|left];rewrite Mem;cbn[replay_links];unfold YaFn.
+ destruct(decide((tab+n2w 56)%w=(tab+n2w 56)%w));[reflexivity|contradiction].
+ repeat match goal with |-context[if decide(?a = ?b)then _ else _]=>
let D:=fresh in assert(D:a<>b)by(lazymatch b with YbJ nodes ?i(n2w ?x)=>intro E;exact(Node i x 56 ltac:(assumption)ltac:(lia)ltac:(lia)E)end);destruct(decide(a=b));[contradiction|clear D]end;reflexivity.
+ repeat match goal with |-context[if decide(?a = ?b)then _ else _]=>
let D:=fresh in assert(D:a<>b)by(lazymatch b with YbJ nodes ?i(n2w ?x)=>intro E;exact(Node i x 56 ltac:(assumption)ltac:(lia)ltac:(lia)E)end);destruct(decide(a=b));[contradiction|clear D]end;reflexivity.
Qed.


Lemma YcVX {F}(s t:state 64 F)tab keys nodes ord pos size stride cap:memaddrs t=memaddrs s ->
(forall off,List.In off[0;8;24;32;40;48] ->memory t(tab+n2w off)%w=memory s(tab+n2w off)%w) ->
Yml s tab keys nodes ord pos size stride cap ->Yml t tab keys nodes ord pos size stride cap.
Proof.
intros D K(A & B & C & E & G & H & L0 & L8 & L32 & L40 & L24 & L48).
assert(Tr:forall off w,List.In off[0;8;24;32;40;48] ->Yaj s tab off w ->Yaj t tab off w).
{ intros off w In(Dm & V);split;[rewrite D;exact Dm|unfold Yj;rewrite K by exact In;exact V]. }
refine(conj A(conj B(conj C(conj E(conj G(conj H(conj(Tr 0 _ _ L0) (conj(Tr 8 _ _ L8) (conj(Tr 32 _ _ L32) (conj(Tr 40 _ _ L40) (conj(Tr 24 _ _ L24) (Tr 48 _ _ L48))))))))))));cbn;auto 7.
Qed.
Lemma header_transfer {F}(s t:state 64 F)tab free next cap stride:memaddrs t=memaddrs s ->
(forall off,List.In off[72;64;80;8] ->memory t(tab+n2w off)%w=memory s(tab+n2w off)%w) ->
Ydj s tab free next cap stride ->Ydj t tab free next cap stride.
Proof.
intros D K H off w Cases;destruct(H off w Cases)as(Dm & V);split;[rewrite D;exact Dm|unfold Yj;rewrite K;[exact V|]].
destruct Cases as[E|[E|[E|E]]];injection E as -> _;cbn;auto 5.
Qed.

 
Theorem Yfp0 {F}(s t:state 64 F)(tab keys nodes ord pos next n p bit root:word 64)size stride cap value ret live tag:
Yml s tab keys nodes ord pos size stride cap ->Ydj s tab(n2w 0)next cap stride ->
YS keys((cap+1)*stride)nodes((cap+1)*32) ->
(forall i k,w2n i<=cap ->List.In k[0;8;16;24] ->memaddrs s(YbJ nodes i(n2w k))) ->
w2n next+1<=cap ->w2n pos<cap ->cap<dimword 64 ->
(forall i,live i ->0<w2n i<w2n next) ->Ypf s nodes(n2w size*n2w 8)%w live tag ->
live n ->(p=n2w 0 \/live p) ->w2n bit<w2n(n2w size*n2w 8:word 64) ->Yaj s tab 56 root ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")bit ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Ya s(strlit "n")n ->Ya s(strlit "p")p ->
evaluate(Yka,s)=(Some(panSem.Return ret),t) ->
Ypf t nodes(n2w size*n2w 8)%w(YkM live(next+n2w 1)%w next)(Ymu tag(next+n2w 1)%w next bit(n2w size*n2w 8)%w) /\
Ydj t tab(n2w 0)(next+n2w 1+n2w 1)%w cap stride /\Yml t tab keys nodes ord(pos+n2w 1)%w size stride cap /\
(Yaj t tab 56 root \/Yaj t tab 56(next+n2w 1)%w) /\memaddrs t=memaddrs s.
Proof.
intros Lay Head KN Mapped Nx Ps Small Live O Ln Lp Bb Root M T Bit V N P Run.
pose proof Lay as(Dist & KH & _ & Width & _ & Rk & _ & _ & _ & Ns & _).
pose proof Dist as(Rt & Rn & Ro & NH & OH & NO).
assert(Sep:YuJ tab nodes cap)by(unfold YuJ;unfold YS in NH;lia).
assert(Off:forall a b,a<88 ->b<88 ->a<>b ->(tab+n2w a)%w<>(tab+n2w b)%w).
{ intros a b A B D E;apply Ydg in E;[contradiction|change(dimword 64)with 18446744073709551616;lia..]. }
assert(Ni:w2n(next+n2w 1)%w=w2n next+1).
{ rewrite<-(n2w_w2n next)at 1;rewrite word_add_n2w,w2n_n2w,N.mod_small;[reflexivity|lia]. }
assert(Bits:w2n bit<=w2n(n2w size*n2w 8:word 64))by lia.
change Yka with(DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]Yo7)in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(B:w2n next<=cap)by lia.
assert(LiveB:forall i,live i ->w2n i<=cap /\i<>next)by(intros i L;destruct(Live i L);split;[lia|intro E;subst;lia]).
pose proof(Yghv entry z tab next size stride keys nodes ord pos cap value id _ live tag M eq_refl eq_refl Head B Ps Lay KN LiveB O Call)as Lz.
destruct(Ya43 entry z tab next size stride keys nodes ord pos cap value id M eq_refl eq_refl Head B Ps Lay Call)as(V24 & _ & -> & Gz & Next & Layout).
pose proof(proj1(evaluate_invariants _ _ _ _ Call))as Dz.
destruct(YaUY tab nodes ord cap next pos Dist B ltac:(lia))as(Hd & Ho & _).
assert(R56:Yaj z tab 56 root).
{ split;[change(memaddrs z(tab+n2w 56)%w);rewrite Dz;exact(proj1 Root)|].
unfold Yj;rewrite(YbTS entry z tab next size stride keys nodes ord pos cap value(ValWord next)M eq_refl eq_refl Head B Ps Lay Call);[exact(proj2 Root)| | | | |].
- assert(Nm:w2n next*stride<=cap*stride)by(apply N.mul_le_mono_r;exact B).
rewrite Yq by lia;unfold YS in KH;destruct KH as[KH|KH];[left;lia|right;nia].
- intros(off & In & Eq);refine(Hd 56(n2w off)ltac:(lia)_ Eq);rewrite w2n_n2w,N.mod_small;[cbn in In;lia|change(off<18446744073709551616);cbn in In;lia].
- exact(Ho 56 ltac:(lia)).
- exact(Off 56 24 ltac:(lia)ltac:(lia)ltac:(lia)).
- exact(Off 56 64 ltac:(lia)ltac:(lia)ltac:(lia)). }
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
change Yo7 with(DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]Yus)in Tail.
destruct(Ya8 _ _ _ _ _ _ _ _ Tail)as(vs2 & pc2 & ls2 & sh2 & id2 & z2 & fin2 & Args2 & Look2 & Call2 & Tail2 & ->).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yav;[discriminate|exact T]).
assert(Dp:Ya pre(strlit "d")bit)by(apply Yav;[discriminate|exact Bit]).
cbn[extra.OPT_MMAP eval]in Args2;rewrite Tp,Dp in Args2;injection Args2 as <-.
assert(Fn2:FLOOKUP Yi(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(Yh guestFn_htab_new_internal,One)))by(vm_compute;reflexivity).
assert(Cp:code pre=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M)).
unfold lookup_code in Look2;rewrite Cp,Fn2 in Look2;destruct(_ && _)%bool in Look2;[injection Look2 as <- <- <-|discriminate Look2].
lazymatch type of Call2 with evaluate(_,?st)=_=>set(entry2:=st)in * end.
assert(Head2:YC0 entry2 tab(next+n2w 1)%w(n2w cap))by(intros off w Cases;apply Next;destruct Cases as[Eq|[Eq|Eq]];auto).
pose proof Layout as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Nsz & _).
assert(Ns2:Yaj entry2 tab 40 nodes)by exact Nsz.
assert(Bw:w2n(next+n2w 1)%w<=w2n(n2w cap:word 64))by(rewrite Ni,w2n_n2w,N.mod_small by exact Small;lia).
destruct(Ya08 entry2 z2 tab nodes(next+n2w 1)%w(n2w cap)bit id2 Cp eq_refl eq_refl Head2 Bw Ns2 Call2)as(-> & Words).
pose proof(proj1(evaluate_invariants _ _ _ _ Call2))as Dz2.
assert(LiveB2:forall i,live i ->w2n i<=cap /\i<>(next+n2w 1)%w)by(intros i L;destruct(Live i L);split;[lia|intro E;subst;lia]).
destruct(YjhS entry2 z2 tab nodes(next+n2w 1)%w(n2w cap)bit cap _ _ live tag Cp eq_refl eq_refl Head2 Bw Ns2 Sep ltac:(lia)LiveB2
ltac:(change(memaddrs z(YbJ nodes(next+n2w 1)%w(n2w 24)));rewrite Dz;exact(Mapped(next+n2w 1)%w 24 ltac:(lia)ltac:(cbn;auto 6)))Lz Call2)as(_ & Lz2 & Vni).
assert(HdrKeep:forall off,off<88 ->off<>64 ->memory z2(tab+n2w off)%w=memory z(tab+n2w off)%w).
{ intros off Oo D;rewrite Words,YUG.
- destruct(decide _)as[E|_];[exfalso;exact(Off off 64 Oo ltac:(lia)D E)|reflexivity].
- intros(k & In & E);destruct(YaUY tab nodes ord cap(next+n2w 1)%w pos Dist ltac:(lia)ltac:(lia))as(Hd1 & _ & _).
refine(Hd1 off(n2w k)Oo _ E);rewrite w2n_n2w,N.mod_small;[cbn in In;lia|change(k<18446744073709551616);cbn in In;lia]. }
assert(N64:memory z2(tab+n2w 64)%w=panSem.Word(next+n2w 1+n2w 1)%w).
{ rewrite Words,YUG;[destruct(decide _)as[_|Ne];[reflexivity|contradiction]|].
intros(k & In & E);destruct(YaUY tab nodes ord cap(next+n2w 1)%w pos Dist ltac:(lia)ltac:(lia))as(Hd1 & _ & _).
refine(Hd1 64(n2w k)ltac:(lia)_ E);rewrite w2n_n2w,N.mod_small;[cbn in In;lia|change(k<18446744073709551616);cbn in In;lia]. }
assert(Vnl:Ykm z2 nodes next 24(n2w size*n2w 8)%w).
{ destruct V24 as(V24 & M24);split;[unfold Yfa;rewrite Words,YUG|change(memaddrs z2(YbJ nodes next(n2w 24)));rewrite Dz2;exact M24].
- destruct(decide _)as[E|_];[exfalso;exact(Hd 64(n2w 24)ltac:(lia)ltac:(rewrite w2n_n2w,N.mod_small;[lia|change(24<18446744073709551616);lia])(eq_sym E))|exact V24].
- intros(k & In & E);destruct(Yb4k nodes next(next+n2w 1)%w cap 24 k Rn B ltac:(lia)ltac:(lia)ltac:(cbn in In;lia)E)as(Ej & _).
apply(f_equal w2n)in Ej;lia. }
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(pre2:=st)in * end.
assert(Tp2:Ya pre2(strlit "t")tab)by(unfold Ya,pre2,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Ns3:Yaj pre2 tab 40 nodes).
{ split;[change(memaddrs z2(tab+n2w 40)%w);rewrite Dz2;exact(proj1 Ns2)|unfold Yj;change(memory z2(tab+n2w 40)%w=panSem.Word nodes);rewrite HdrKeep by lia;exact(proj2 Ns2)]. }
assert(Bn:w2n n<=cap)by(destruct(Live n Ln);lia).
assert(Bp:w2n p<=cap)by(destruct Lp as[->|L];[change(0<=cap);lia|destruct(Live p L);lia]).
assert(Mi:forall k,List.In k[0;8;16;24] ->memaddrs pre2(YbJ nodes(next+n2w 1)%w(n2w k))).
{ intros k In;change(memaddrs z2(YbJ nodes(next+n2w 1)%w(n2w k)));rewrite Dz2;change(memaddrs z(YbJ nodes(next+n2w 1)%w(n2w k)));rewrite Dz;exact(Mapped(next+n2w 1)%w k ltac:(lia)In). }
assert(NiNl:(next+n2w 1)%w<>next)by(intro E;apply(f_equal w2n)in E;lia).
assert(NiN:(next+n2w 1)%w<>n)by(intro E;destruct(Live n Ln);apply(f_equal w2n)in E;lia).
assert(NlN:next<>n)by(intro E;destruct(Live n Ln);subst;lia).
assert(NiP:(next+n2w 1)%w<>p)by(intro E;destruct Lp as[->|L];apply(f_equal w2n)in E;[change(w2n(n2w 0:word 64))with 0 in E;lia|destruct(Live p L);lia]).
assert(FNi:~live(next+n2w 1)%w)by(intro L;destruct(Live _ L);lia).
assert(FNl:~live next)by(intro L;destruct(Live _ L);lia).
assert(LzP:Ypf pre2 nodes(n2w size*n2w 8)%w live tag)by exact Lz2.
assert(VniP:Ykm pre2 nodes(next+n2w 1)%w 24 bit)by exact Vni.
assert(VnlP:Ykm pre2 nodes next 24(n2w size*n2w 8)%w)by exact Vnl.
pose proof(YgR6 pre2 fin2 tab nodes cap(next+n2w 1)%w next n p bit(n2w size*n2w 8)%w live tag ret Sep ltac:(lia)B Bn Bp
NiNl NiN NlN NiP FNi FNl Ln(fun i L=>proj1(LiveB i L))ltac:(intro E;rewrite E in Bb;lia)Bits LzP VniP VnlP(Mi 8 ltac:(cbn;auto))(Mi 16 ltac:(cbn;auto))
Tp2(Ydn _ _ _ _ Tp2(proj1 Ns3)(proj2 Ns3))(YaS _ _ _)
ltac:(unfold Ya,pre2,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity)
ltac:(unfold Ya,pre2,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact N)
ltac:(unfold Ya,pre2,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact P)Tail2)as Lfin.
destruct(YgR3 pre2 fin2 tab nodes cap(next+n2w 1)%w next n p ret Sep ltac:(lia)B Bn Bp Tp2(Ydn _ _ _ _ Tp2(proj1 Ns3)(proj2 Ns3))(YaS _ _ _)
ltac:(unfold Ya,pre2,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity)
ltac:(unfold Ya,pre2,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact N)
ltac:(unfold Ya,pre2,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact P)Tail2)as(Dfin & Hkeep & R56').
assert(Dall:memaddrs fin2=memaddrs s)by(rewrite Dfin;change(memaddrs z2=memaddrs s);rewrite Dz2;exact Dz).
split;[exact Lfin|split;[|split;[|split;[|exact Dall]]]].
- apply(header_transfer z2 fin2);[rewrite Dfin;reflexivity|intros off In;rewrite Hkeep;[reflexivity|cbn in In;lia|cbn in In;lia]|].
intros off w Cases;split;[change(memaddrs z2(tab+n2w off)%w);rewrite Dz2;destruct Cases as[E|[E|[E|E]]];injection E as -> _;
first[exact(proj1(Next 72 _(or_introl eq_refl)))|exact(proj1(Next 64 _(or_intror(or_introl eq_refl))))|exact(proj1(Next 80 _(or_intror(or_intror(or_introl eq_refl)))))|exact(proj1(Next 8 _(or_intror(or_intror(or_intror eq_refl)))))]|].
unfold Yj;destruct Cases as[E|[E|[E|E]]];injection E as -> ->.
+ rewrite HdrKeep by lia;exact(proj2(Next 72 _(or_introl eq_refl))).
+ exact N64.
+ rewrite HdrKeep by lia;exact(proj2(Next 80 _(or_intror(or_intror(or_introl eq_refl))))).
+ rewrite HdrKeep by lia;exact(proj2(Next 8 _(or_intror(or_intror(or_intror eq_refl))))).
- apply(YcVX z fin2);[exact(eq_trans Dfin Dz2)|intros off In;rewrite Hkeep by(cbn in In;lia);change(memory z2(tab+n2w off)%w=memory z(tab+n2w off)%w);apply HdrKeep;cbn in In;lia|exact Layout].
- destruct R56' as[E|E];[left|right];(split;[change(memaddrs fin2(tab+n2w 56)%w);rewrite Dall;exact(proj1 Root)|unfold Yj]).
+ change(memory fin2(tab+n2w 56)%w=panSem.Word root);rewrite E;change(memory z2(tab+n2w 56)%w=panSem.Word root);rewrite HdrKeep by lia;exact(proj2 R56).
+ change(memory fin2(tab+n2w 56)%w=panSem.Word(next+n2w 1)%w);exact E.
Qed.

 
Lemma Yhl3 {F}(s t:state 64 F)(tab nodes leaf:word 64)cap value ret bits live tag:
YuJ tab nodes cap ->(forall i,live i ->w2n i<=cap) ->live leaf ->tag leaf=bits ->
eval s(YeB 40)=Some(ValWord nodes) ->Ya s(strlit "leaf")leaf ->eval s(Var Local(strlit "value"))=Some(Val value) ->
Ypf s nodes bits live tag ->evaluate(YPV,s)=(Some(panSem.Return ret),t) ->
Ypf t nodes bits live tag /\memaddrs t=memaddrs s /\(forall off,off<88 ->memory t(tab+n2w off)%w=memory s(tab+n2w off)%w).
Proof.
intros Sep Bound Ll Tl Ns L V O Run.
destruct(Ya09 s t nodes leaf value ret Ns L V Run)as(Dom & Keep).
pose proof Sep as(_ & Rn & _).
split;[|split;[exact Dom|intros off Oo;apply Keep;intro E;
exact(Yyl tab nodes cap leaf(n2w 8)off Sep(Bound _ Ll)ltac:(rewrite w2n_n2w,N.mod_small;[lia|change(8<18446744073709551616);lia])Oo E)]].
intros i Li;destruct(O i Li)as((V24 & M24) & W & E).
assert(Bi:w2n i<=cap)by exact(Bound i Li).
assert(K24:memory t(YbJ nodes i(n2w 24))=memory s(YbJ nodes i(n2w 24))).
{ apply Keep;intro Eq;destruct(Yb4k nodes i leaf cap 24 8 Rn Bi(Bound _ Ll)ltac:(lia)ltac:(lia)Eq)as(_ & X);discriminate X. }
split;[split;[unfold Yfa;rewrite K24;exact V24|rewrite Dom;exact M24]|split;[exact W|intros Ne]].
assert(Ni:i<>leaf)by(intro;subst;contradiction).
destruct(E Ne)as(l & h & (Vl & Ml) & (Vh & Mh) & L1 & L2);exists l,h.
assert(Kk:forall k,k<32 ->memory t(YbJ nodes i(n2w k))=memory s(YbJ nodes i(n2w k))).
{ intros k Kb;apply Keep;intro Eq;destruct(Yb4k nodes i leaf cap k 8 Rn Bi(Bound _ Ll)Kb ltac:(lia)Eq)as(X & _);exact(Ni X). }
split;[split;[unfold Yfa;rewrite Kk by lia;exact Vl|rewrite Dom;exact Ml]|split;[split;[unfold Yfa;rewrite Kk by lia;exact Vh|rewrite Dom;exact Mh]|auto]].
Qed.

Definition Y76 {F}(t:state 64 F)tab keys nodes ord pos next root size stride cap live tag:=
Ypf t nodes(n2w size*n2w 8)%w live tag /\Ydj t tab(n2w 0)next cap stride /\
Yml t tab keys nodes ord pos size stride cap /\Yaj t tab 56 root.

 
Lemma Yh7k {F}(s t:state 64 F)(tab keys nodes ord pos next root leaf b ka:word 64)live tag size stride cap value ret:
Yml s tab keys nodes ord pos size stride cap ->Ydj s tab(n2w 0)next cap stride ->
YS keys((cap+1)*stride)nodes((cap+1)*32) ->
(forall i k,w2n i<=cap ->List.In k[0;8;16;24] ->memaddrs s(YbJ nodes i(n2w k))) ->
w2n next+1<=cap ->w2n pos<cap ->cap<dimword 64 ->size*8<dimword 64 ->
(forall i,live i ->0<w2n i<w2n next) ->Ypf s nodes(n2w size*n2w 8)%w live tag ->live root ->
Yaj s tab 56 root ->live leaf ->tag leaf=(n2w size*n2w 8)%w ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")b ->eval s YpW=Some(ValWord ka) ->
Ya s(strlit "klen")(n2w size) ->(size=20 \/size=52) ->Ya s(strlit "leaf")leaf ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(Ysg,s)=(Some(panSem.Return ret),t) ->memaddrs t=memaddrs s /\
(Y76 t tab keys nodes ord pos next root size stride cap live tag \/
exists bit root',w2n bit<size*8 /\(root'=root \/root'=(next+n2w 1)%w) /\
Y76 t tab keys nodes ord(pos+n2w 1)%w(next+n2w 1+n2w 1)%w root' size stride cap
(YkM live(next+n2w 1)%w next)(Ymu tag(next+n2w 1)%w next bit(n2w size*n2w 8)%w)).
Proof.
intros Lay Head KN Mapped Nx Ps Small Bsz Live O Lr Rs Ll Tl M T K A Len Width L V Run.
pose proof Lay as(Dist & _ & _ & _ & _ & _ & _ & _ & _ & Ns & _).
pose proof Dist as(Rt & Rn & _ & NH & _).
assert(Sep:YuJ tab nodes cap)by(unfold YuJ;unfold YS in NH;lia).
assert(Bound:forall i,live i ->w2n i<=cap)by(intros i Li;destruct(Live i Li);lia).
destruct(YcLR s t ka b size ret M K A Len Width Run)as[(f & w & fin & Ne & Up & Frame)|(f & g & d & fin & Dsm & New & Frame)].
- lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st)in Up end.
assert(Tp:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
destruct(Yhl3 pre fin tab nodes leaf cap value ret _ live tag Sep Bound Ll Tl(Ydn _ _ _ _ Tp(proj1 Ns)(proj2 Ns))
ltac:(apply Yav;[discriminate|exact L])ltac:(unfold pre;cbn[eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V)O Up)
as(Lf & Df & Hf).
assert(Dt:memaddrs t=memaddrs s)by(change(memaddrs(Yl t)=memaddrs s);rewrite Frame;exact Df).
split;[exact Dt|left].
change(Y76(Yl t)tab keys nodes ord pos next root size stride cap live tag);rewrite Frame.
split;[exact Lf|split;[|split]].
+ apply(header_transfer pre fin);[exact Df|intros off In;apply Hf;cbn in In;lia|exact Head].
+ apply(YcVX pre fin);[exact Df|intros off In;apply Hf;cbn in In;lia|exact Lay].
+ split;[change(memaddrs fin(tab+n2w 56)%w);rewrite Df;exact(proj1 Rs)|unfold Yj;change(memory fin(tab+n2w 56)%w=panSem.Word root);rewrite Hf by lia;exact(proj2 Rs)].
- lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st)in New end.
assert(Tp:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Bits:w2n(n2w size*n2w 8:word 64)=size*8)by(rewrite word_mul_n2w,w2n_n2w,N.mod_small;[reflexivity|exact Bsz]).
destruct(YbIy pre fin Yka nodes root(n2w size*n2w 8)%w live tag d ret O Lr
ltac:(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity)ltac:(rewrite Bits;lia)
(Ydn _ _ _ _ Tp(proj1 Ns)(proj2 Ns))(Ydn _ _ _ _ Tp(proj1 Rs)(proj2 Rs))New)
as(u & fin2 & (i & p & I & Li & P & Lp) & Fr & Keep & Tail & End).
assert(Mu:mapped u)by(change(mapped(Yl u));rewrite Fr;exact M).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite Keep;[exact Tp|vm_compute;reflexivity|discriminate|discriminate|discriminate]).
assert(Du:Ya u(strlit "d")d)by(unfold Ya;rewrite Keep;[unfold pre;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|vm_compute;reflexivity|discriminate|discriminate|discriminate]).
assert(Vu:FLOOKUP(locals u)(strlit "value")=Some(Val value))by(rewrite Keep;[unfold pre;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V|vm_compute;reflexivity|discriminate|discriminate|discriminate]).
destruct(Yfp0 u fin2 tab keys nodes ord pos next i p d root size stride cap value ret live tag
ltac:(change(Yml(Yl u)tab keys nodes ord pos size stride cap);rewrite Fr;exact Lay)
ltac:(change(Ydj(Yl u)tab(n2w 0)next cap stride);rewrite Fr;exact Head)KN
ltac:(intros j k Bj In;change(memaddrs(Yl u)(YbJ nodes j(n2w k)));rewrite Fr;exact(Mapped j k Bj In))
Nx Ps Small Live ltac:(change(Ypf(Yl u)nodes(n2w size*n2w 8)%w live tag);rewrite Fr;exact O)
Li Lp ltac:(rewrite Bits;lia)ltac:(change(Yaj(Yl u)tab 56 root);rewrite Fr;exact Rs)
Mu Tu Du Vu I P Tail)as(Lf & Hf & Yf & Rf & Df).
assert(Dt:memaddrs t=memaddrs s)by(change(memaddrs(Yl t)=memaddrs s);rewrite Frame,<-End;change(memaddrs fin2=memaddrs s);rewrite Df;change(memaddrs(Yl u)=memaddrs(Yl s));rewrite Fr;reflexivity).
split;[exact Dt|right].
destruct Rf as[Rf|Rf];[exists d,root|exists d,(next+n2w 1)%w];(split;[exact Dsm|split;[auto|]]).
+ change(Y76(Yl t)tab keys nodes ord(pos+n2w 1)%w(next+n2w 1+n2w 1)%w root size stride cap
(YkM live(next+n2w 1)%w next)(Ymu tag(next+n2w 1)%w next d(n2w size*n2w 8)%w));rewrite Frame,<-End;
exact(conj Lf(conj Hf(conj Yf Rf))).
+ change(Y76(Yl t)tab keys nodes ord(pos+n2w 1)%w(next+n2w 1+n2w 1)%w(next+n2w 1)%w size stride cap
(YkM live(next+n2w 1)%w next)(Ymu tag(next+n2w 1)%w next d(n2w size*n2w 8)%w));rewrite Frame,<-End;
exact(conj Lf(conj Hf(conj Yf Rf))).
Qed.

Theorem YgEt {F}(s t:state 64 F)(tab keys nodes ord pos next root b:word 64)live tag size stride cap value ret:
Yml s tab keys nodes ord pos size stride cap ->Ydj s tab(n2w 0)next cap stride ->
YS keys((cap+1)*stride)nodes((cap+1)*32) ->
(forall i k,w2n i<=cap ->List.In k[0;8;16;24] ->memaddrs s(YbJ nodes i(n2w k))) ->
w2n next+1<=cap ->w2n pos<cap ->cap<dimword 64 ->size*8<dimword 64 ->(size=20 \/size=52) ->
(forall i,live i ->0<w2n i<w2n next) ->Ypf s nodes(n2w size*n2w 8)%w live tag ->live root ->
Yaj s tab 56 root ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")b ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->memaddrs t=memaddrs s /\
(Y76 t tab keys nodes ord pos next root size stride cap live tag \/
exists bit root',w2n bit<size*8 /\(root'=root \/root'=(next+n2w 1)%w) /\
Y76 t tab keys nodes ord(pos+n2w 1)%w(next+n2w 1+n2w 1)%w root' size stride cap
(YkM live(next+n2w 1)%w next)(Ymu tag(next+n2w 1)%w next bit(n2w size*n2w 8)%w)).
Proof.
intros Lay Head KN Mapped Nx Ps Small Bsz Width Live O Lr Rs M T K V Run.
assert(B:forall i,live i ->w2n i<=cap)by(intros i Li;destruct(Live i Li);lia).
assert(NZ:forall i,live i ->i<>n2w 0)by(intros i Li E;destruct(Live i Li);subst;change(w2n(n2w 0:word 64))with 0 in *;lia).
pose proof Lay as(_ & _ & _ & _ & _ & _ & Len & Str & Ks & Ns & _).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len & last1 & Read & R1 & ->).
change(eval s(YeB 0)=Some len)in Read;rewrite(Ydn _ _ _ _ T(proj1 Len) (proj2 Len))in Read;injection Read as <-.
destruct(returned_decl _ _ _ _ _ _ _ R1)as(str & last2 & ReadS & R2 & ->).
assert(T1:Ya(set_var(strlit "klen")(ValWord(n2w size))s)(strlit "t")tab)by(apply Yav;[discriminate|exact T]).
change(eval(set_var(strlit "klen")(ValWord(n2w size))s)(YeB 8)=Some str)in ReadS.
rewrite(Ydn _ _ _ _ T1(proj1 Str)(proj2 Str))in ReadS;injection ReadS as <-.
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in * end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ya8 _ _ _ _ _ _ _ _ R2)as(vs & bd & ls & rt & val & z & u & A & L & Call & Tail & ->);clear Run R1 R2.
cbn[extra.OPT_MMAP eval]in A;rewrite Tb in A;destruct(FLOOKUP(locals before)(strlit "key"))eqn:Kb;[injection A as <-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[|discriminate L].
injection L as Bd LS RT;subst bd ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
destruct(Yb26 entry z tab(n2w size)nodes root live tag val eq_refl Len Ns Rs O Lr Call)as(leaf & -> & Valid & Tag).
pose proof(YzV entry z _(proj1 M)Call)as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(keyptr & last & KR & End & ->).
lazymatch type of KR with eval ?q _=_=>set(lookup_end:=q)in * end.
assert(Tl:Ya lookup_end(strlit "t")tab)by(unfold lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(KSlot:Yaj lookup_end tab 32 keys)by(change(Yaj(Yl z)tab 32 keys);rewrite Frame;exact Ks).
change(eval lookup_end(YeB 32)=Some keyptr)in KR;rewrite(Ydn _ _ _ _ Tl(proj1 KSlot)(proj2 KSlot))in KR;injection KR as <-.
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st)in * end.
assert(F0:Yl st0=Yl s)by exact Frame.
assert(Lf:Ya st0(strlit "leaf")leaf)by(unfold st0,lookup_end,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq(If Ym6 YrW panLang.Skip)Ysg,st0)=(Some(panSem.Return ret),last))in End.
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in End;cbn[evaluate_body Ym6 eval]in End;rewrite Lf in End.
cbn[ValWord asm.word_cmp]in End.
destruct(bool_decide(leaf=n2w 0))eqn:Z in End.
{ apply bool_decide_spec in Z;exfalso;exact(NZ leaf Valid Z). }
cbn in End;rewrite evaluate_eqn in End;cbn[evaluate_body]in End.
change(evaluate(Ysg,st0)=(Some(panSem.Return ret),last))in End.

assert(Adr:eval st0 YpW=Some(ValWord(keys+leaf*n2w stride)%w)).
{ unfold YpW,st0,lookup_end,before;cbn[eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some(ValWord(keys+(leaf*n2w stride+n2w 0))%w)=Some(ValWord(keys+leaf*n2w stride)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(Mst:mapped st0)by(change(mapped(Yl st0));rewrite F0;exact M).
assert(Tg:tag leaf=(n2w size*n2w 8)%w)by(destruct Tag as[E|E];[exfalso;exact(NZ leaf Valid E)|exact E]).
assert(Ds0:memaddrs st0=memaddrs s)by(change(memaddrs(Yl st0)=memaddrs(Yl s));rewrite F0;reflexivity).
destruct(Yh7k st0 last tab keys nodes ord pos next root leaf b(keys+leaf*n2w stride)%w live tag size stride cap value ret
ltac:(change(Yml(Yl st0)tab keys nodes ord pos size stride cap);rewrite F0;exact Lay)
ltac:(change(Ydj(Yl st0)tab(n2w 0)next cap stride);rewrite F0;exact Head)KN
ltac:(intros j k Bj In;rewrite Ds0;exact(Mapped j k Bj In))Nx Ps Small Bsz Live
ltac:(change(Ypf(Yl st0)nodes(n2w size*n2w 8)%w live tag);rewrite F0;exact O)Lr
ltac:(change(Yaj(Yl st0)tab 56 root);rewrite F0;exact Rs)Valid Tg Mst
ltac:(unfold st0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tl)
ltac:(unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K)Adr
ltac:(unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity)Width Lf
ltac:(unfold st0,lookup_end,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V)End)as(Dl & Post).
split;[change(memaddrs last=memaddrs s);rewrite Dl;exact Ds0|exact Post].
Qed.

 
Lemma YiMP {F}(s t:state 64 F)(tab next keys nodes ord pos:word 64)size stride cap value ret:
mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Ydj s tab(n2w 0)next cap stride ->w2n next<=cap ->w2n pos<cap ->
Yml s tab keys nodes ord pos size stride cap ->
evaluate(YrW,s)=(Some(panSem.Return ret),t) ->memaddrs t=memaddrs s /\
Y76 t tab keys nodes ord(pos+n2w 1)%w(next+n2w 1)%w next size stride cap(fun i=>i=next)(fun _=>(n2w size*n2w 8)%w).
Proof.
intros M T V Head Ix Bound Layout Run.
pose proof Layout as(Dist & _).
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & val & z & u & A & L & Call & Tail & ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T,V in A;destruct(FLOOKUP(locals s)(strlit "key"));[injection A as <-|discriminate].
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
destruct(Ya43 entry z tab next size stride keys nodes ord pos cap value val M eq_refl eq_refl Head Ix Bound Layout Call)as(V24 & _ & -> & _ & Next & Lay1).
pose proof(proj1(evaluate_invariants _ _ _ _ Call))as Dz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
assert(Tp:Ya pre(strlit "t")tab)by(apply Yav;[discriminate|exact T]).
destruct(YcM _ _ _ _ _ _ Tail)as(post & Put & End).
destruct(YbE pre post _(Var Local(strlit "nl"))_ _(Ybc pre _ _(n2w 56)Tp) (YaS _ _ _)Put)as(D56 & Slot & Else).
pose proof(proj1(evaluate_invariants _ _ _ _ Put))as Dp.
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as <- <-|discriminate].
destruct(YaUY tab nodes ord cap next pos Dist Ix ltac:(lia))as(Hd & _ & _).
pose proof Dist as(Rt & _).
assert(Off:forall a,a<88 ->a<>56 ->(tab+n2w a)%w<>(tab+n2w 56)%w).
{ intros a Aa D E;apply Ydg in E;[contradiction|change(dimword 64)with 18446744073709551616;lia..]. }
assert(Dall:memaddrs post=memaddrs s)by(rewrite Dp;exact Dz).
change(memaddrs post=memaddrs s /\Y76 post tab keys nodes ord(pos+n2w 1)%w(next+n2w 1)%w next size stride cap(fun i=>i=next)(fun _=>(n2w size*n2w 8)%w)).
split;[exact Dall|split;[|split;[|split]]].
- intros i ->;split;[split;[unfold Yfa;rewrite Else;[exact(proj1 V24)|exact(fun E=>Hd 56(n2w 24)ltac:(lia)ltac:(rewrite w2n_n2w,N.mod_small;[lia|change(24<18446744073709551616);lia])(eq_sym E))]|rewrite Dp;exact(proj2 V24)]|split;[lia|intros Ne;contradiction]].
- apply(header_transfer z post);[exact Dp|intros off In;apply Else;apply Off;cbn in In;lia|exact Next].
- apply(YcVX z post);[exact Dp|intros off In;apply Else;apply Off;cbn in In;lia|exact Lay1].
- split;[change(memaddrs post(tab+n2w 56)%w);rewrite Dp;exact D56|exact Slot].
Qed.

Theorem YfTg {F} (s t:state 64 F)tab idx size stride keys nodes order pos cap value ret:
mapped s -> Ya s(strlit "t")tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Yd5 s tab -> Ydj s tab(n2w 0)idx cap stride -> w2n idx<=cap -> w2n pos<cap ->
Yml s tab keys nodes order pos size stride cap ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->memaddrs t=memaddrs s /\
Y76 t tab keys nodes order(pos+n2w 1)%w(idx+n2w 1)%w idx size stride cap(fun i=>i=idx)(fun _=>(n2w size*n2w 8)%w).
Proof.
intros M T V Empty Head Ix Bound Layout Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len & last1 & _ & R1 & ->).
destruct(returned_decl _ _ _ _ _ _ _ R1)as(str & last2 & _ & R2 & ->).
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in * end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ya8 _ _ _ _ _ _ _ _ R2)as(vs & b & ls & rt & val & z & u & A & L & Call & Tail & ->);clear Run R1 R2.
cbn[extra.OPT_MMAP eval]in A;rewrite Tb in A;destruct(FLOOKUP(locals before)(strlit "key"));[injection A as <-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
pose proof(Yavo entry z tab val eq_refl Empty Call)as ->.
pose proof(YzV entry z _(proj1 M)Call)as Frame.
assert(Mem:memory z=memory s)by exact(f_equal(@memory 64 F)Frame).
assert(Gl:globals z=globals s)by exact(f_equal(@globals 64 F)Frame).
pose proof(proj1(evaluate_invariants _ _ _ _ Call))as Dom;change(memaddrs z=memaddrs s)in Dom.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(kptr & fin & _ & Branch & ->).
lazymatch type of Branch with evaluate(_,?st)=_=>set(st0:=st)in * end.
assert(T0:Ya st0(strlit "t")tab)by(unfold st0,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Tb).
assert(V0:FLOOKUP(locals st0)(strlit "value")=Some(Val value))by(unfold st0,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Zero:Ya st0(strlit "leaf") (n2w 0))by(unfold st0,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(G:eval st0 Ym6=Some(ValWord(n2w 1)))by(cbn[Ym6 eval];rewrite Zero;reflexivity).
lazymatch type of Branch with evaluate(Seq _ ?other,_) = _ => change(evaluate(Seq(If Ym6 YrW panLang.Skip)other,st0)=(Some(panSem.Return ret),fin))in Branch end.
rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Branch;cbn[evaluate_body]in Branch;rewrite G in Branch.
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Branch.
destruct(evaluate(YrW,st0))as[[r|]finish]eqn:R;[injection Branch as -> ->|exact(False_ind _(YaA8 st0 finish R))].
assert(Head0:Ydj st0 tab(n2w 0)idx cap stride)by(unfold Ydj,Yj;change(memaddrs st0)with(memaddrs z);change(memory st0)with(memory z);rewrite Dom,Mem;exact Head).
assert(Layout0:Yml st0 tab keys nodes order pos size stride cap)by
(change(Yml z tab keys nodes order pos size stride cap);unfold Yml,Yaj,Yj;rewrite Dom,Mem;exact Layout).
destruct(YiMP st0 fin tab idx keys nodes order pos size stride cap value ret(YP _ entry _ _ Call M)T0 V0 Head0 Ix Bound Layout0 R)as(Df & Post).
split;[change(memaddrs fin=memaddrs s);rewrite Df;exact Dom|exact Post].
Qed.

Lemma YeFC {F}(s:state 64 F)nodes bits live live' tag tag':
(forall i,live' i <->live i) ->(forall i,live i ->tag' i=tag i) ->
Ypf s nodes bits live tag ->Ypf s nodes bits live' tag'.
Proof.
intros Eq Tg O i L';apply Eq in L';destruct(O i L')as(V & W & E);rewrite Tg by exact L'.
split;[exact V|split;[exact W|intros Ne;destruct(E Ne)as(l & h & A & B & C & D);exists l,h;exact(conj A(conj B(conj(proj2(Eq l)C)(proj2(Eq h)D))))]].
Qed.

 
Definition Yjt4 {F}(s:state 64 F)tab keys nodes ord size stride cap:=
exists pos next root tag,Y76 s tab keys nodes ord pos next root size stride cap(fun i=>0<w2n i<w2n next)tag /\
YS keys((cap+1)*stride)nodes((cap+1)*32) /\
(forall i k,w2n i<=cap ->List.In k[0;8;16;24] ->memaddrs s(YbJ nodes i(n2w k))) /\
((w2n next=1 /\root=n2w 0 /\w2n pos=0) \/(0<w2n root<w2n next /\w2n next=2*w2n pos)) /\
w2n next<=cap /\N.Even cap /\cap<dimword 64 /\size*8<dimword 64 /\(size=20 \/size=52).

Lemma Yasv(w:word 64)n:w2n w+1<n ->n<=dimword 64 ->w2n(w+n2w 1)%w=w2n w+1.
Proof. intros B D;rewrite<-(n2w_w2n w)at 1;rewrite word_add_n2w,w2n_n2w,N.mod_small;[reflexivity|lia]. Qed.

Lemma word_eq_w2n(a b:word 64):w2n a=w2n b ->a=b.
Proof. intros E;rewrite<-(n2w_w2n a),<-(n2w_w2n b),E;reflexivity. Qed.

 
Theorem YdD3 {F}(s t:state 64 F)(tab keys nodes ord pos next root b:word 64)tag size stride cap value ret:
Y76 s tab keys nodes ord pos next root size stride cap(fun i=>0<w2n i<w2n next)tag ->
YS keys((cap+1)*stride)nodes((cap+1)*32) ->
(forall i k,w2n i<=cap ->List.In k[0;8;16;24] ->memaddrs s(YbJ nodes i(n2w k))) ->
((w2n next=1 /\root=n2w 0 /\w2n pos=0) \/(0<w2n root<w2n next /\w2n next=2*w2n pos)) ->
w2n next<cap ->N.Even cap ->cap<dimword 64 ->size*8<dimword 64 ->(size=20 \/size=52) ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")b ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
memaddrs t=memaddrs s /\Yjt4 t tab keys nodes ord size stride cap.
Proof.
intros(O & Head & Lay & Rs)KN Mapped Shape Below Ev Small Bsz Width M T K V Run.
destruct Ev as(h & Ch).
assert(Mt:forall u:state 64 F,memaddrs u=memaddrs s ->forall i k,w2n i<=cap ->List.In k[0;8;16;24] ->memaddrs u(YbJ nodes i(n2w k)))
by(intros u D i k Bi In;rewrite D;exact(Mapped i k Bi In)).
destruct Shape as[(N1 & R0 & P0)|(Rr & Np)].
- subst root.
assert(Pc:w2n pos<cap)by lia.
destruct(YfTg s t tab next size stride keys nodes ord pos cap value ret M T V(proj2 Rs)Head ltac:(lia)Pc Lay Run)as(Dt & Post).
split;[exact Dt|].
assert(Nx:w2n(next+n2w 1)%w=2)by(rewrite Yasv with(n:=dimword 64);lia).
assert(Px:w2n(pos+n2w 1)%w=1)by(rewrite Yasv with(n:=dimword 64);lia).
exists(pos+n2w 1)%w,(next+n2w 1)%w,next,(fun _=>(n2w size*n2w 8)%w).
destruct Post as(Ot & Ht & Lt & St).
split;[split;[|exact(conj Ht(conj Lt St))]|].
+ apply(YeFC t nodes _(fun i=>i=next)_(fun _=>(n2w size*n2w 8)%w));[|reflexivity|exact Ot].
intros i;rewrite Nx;split;[intros B;apply word_eq_w2n;lia|intros ->;lia].
+ split;[exact KN|split;[exact(Mt t Dt)|split;[right;split;[lia|lia]|split;[lia|split;[exists h;exact Ch|split;[exact Small|split;[exact Bsz|exact Width]]]]]]].
- assert(Nx1:w2n next+1<=cap)by lia.
assert(Pc:w2n pos<cap)by lia.
destruct(YgEt s t tab keys nodes ord pos next root b(fun i=>0<w2n i<w2n next)tag size stride cap value ret Lay Head KN Mapped Nx1 Pc Small Bsz Width
ltac:(intros i L;exact L)O Rr Rs M T K V Run)as(Dt & [Same|(bit & root' & Bb & Rr' & Post)]);split;try exact Dt.
+ exists pos,next,root,tag;split;[exact Same|split;[exact KN|split;[exact(Mt t Dt)|split;[right;split;[exact Rr|exact Np]|split;[lia|split;[exists h;exact Ch|split;[exact Small|split;[exact Bsz|exact Width]]]]]]]].
+ assert(Even2:w2n next+2<=cap)by lia.
assert(N1:w2n(next+n2w 1)%w=w2n next+1)by(apply Yasv with(n:=dimword 64);lia).
assert(N2:w2n(next+n2w 1+n2w 1)%w=w2n next+2)by(rewrite Yasv with(n:=dimword 64);try rewrite N1;lia).
assert(Px:w2n(pos+n2w 1)%w=w2n pos+1)by(apply Yasv with(n:=dimword 64);lia).
exists(pos+n2w 1)%w,(next+n2w 1+n2w 1)%w,root',(Ymu tag(next+n2w 1)%w next bit(n2w size*n2w 8)%w).
destruct Post as(Ot & Ht & Lt & St).
split;[split;[|exact(conj Ht(conj Lt St))]|].
* apply(YeFC t nodes _(YkM(fun i=>0<w2n i<w2n next)(next+n2w 1)%w next)_(Ymu tag(next+n2w 1)%w next bit(n2w size*n2w 8)%w));[|reflexivity|exact Ot].
intros i;unfold YkM;rewrite N2;split.
{ intros B;destruct(N.lt_ge_cases(w2n i)(w2n next))as[Lt'|Ge];[left;lia|right].
destruct(N.eq_dec(w2n i)(w2n next))as[E|Ne];[right;exact(word_eq_w2n _ _ E)|left;apply word_eq_w2n;lia]. }
{ intros[B|[->| ->]];lia. }
* split;[exact KN|split;[exact(Mt t Dt)|split;[right;split;[destruct Rr' as[->| ->];lia|lia]|split;[lia|split;[exists h;exact Ch|split;[exact Small|split;[exact Bsz|exact Width]]]]]]].
Qed.
End QTg.

Module QXo.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import alignment.

Import QcW.
Import Q1E Q2y QiL Qbd.
Import Qad QabU Qae Qfi QkN Q2o QfZ Qbc QaF QaJ Qak QU Qav Qap Qdl Qik QaI Qaq QY Qxo Qa7 QZ QmG QaX QaC QN QT QAb QlZ QQ Q9A QgP Qea.
Import Parameters SourceSemantics.
Import Qme Qk9 Qacg QlN Qds QaY Qadf.

Import Qabf QLC QabF QwH Qaar QTg QOA Q00 Q1v Qabh QsR QuM Qacj Qvx Qbd QJ1 Qds QQ Qd0 QabS Q8E QKv QGK QvE QMh Qac Qac5 QOt QmM QsO Qack.

 
Lemma Yivd blocks(src dst:word 64):
w2n dst+32*blocks<=w2n src ->w2n src+32*blocks<=dimword 64 ->Ybqz blocks src dst.
Proof.
intros Before Room j k J K Same;apply(f_equal w2n)in Same;rewrite !Yq in Same by lia;lia.
Qed.



Lemma YjNb {F}(s t:state 64 F)de se ne(src dst:word 64)blocks:
code s=Yi ->eval s de=Some(ValWord dst) ->eval s se=Some(ValWord src) ->
eval s ne=Some(ValWord(n2w(32*blocks))) ->32*blocks+32<dimword 64 ->
aligned 3 src ->aligned 3 dst ->Ybqz blocks src dst ->w2n dst+32*blocks<dimword 64 ->
evaluate(copy_call de se ne,s)=(None,t) ->
forall i lane,w2n i<blocks ->lane<4 ->memory t(YbJ dst i(n2w(8*lane)))=memory s(YbJ src i(n2w(8*lane))).
Proof.
intros C D S N Size As Ad Apart Room Run;destruct(YbI _ _ _ _ _ Run I)as(vs & pc & ls & sh & rv & u & Args & L & Call & _ & ->).
cbn[extra.OPT_MMAP]in Args;rewrite D,S,N in Args;injection Args as <-.
unfold lookup_code in L;rewrite C,(proj2 scan_code_lookup)in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in Call end.
destruct(Yfo3 blocks Size entry u src dst rv eq_refl eq_refl eq_refl As Ad Apart Room Call)as(_ & Target).
intros i lane I L;change(memory u(YbJ dst i(n2w(8*lane)))=memory s(YbJ src i(n2w(8*lane)))).
rewrite !YbTZ,Target by lia;reflexivity.
Qed.

Lemma Yi26 {F} k e q(s t:state 64 F)p bytes ret:
code s=Yi -> Yo s p -> w2n p<=w2n Yy -> eval s e=Some(ValWord bytes) ->
evaluate(DecCall k One(strlit "alloc") [e]q,s)=(Some(panSem.Return ret),t) ->
exists(entry final:state 64 F)next,next=Yaa p bytes /\locals entry=locals s |+ (k,ValWord p) /\ memory entry=memory s /\
code entry=Yi /\ Yo entry next /\ w2n p+w2n bytes<=w2n next /\ w2n next<=w2n Yy /\
evaluate(q,entry)=(Some(panSem.Return ret),final) /\ memory final=memory t /\globals final=globals t /\memaddrs entry=memaddrs s.
Proof.
intros C Hp Fit V E;destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & sh & val & z & final & A & L & Alloc & Tail & ->).
cbn[extra.OPT_MMAP]in A;rewrite V in A;injection A as <-.
unfold lookup_code in L;rewrite C,Yet in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Alloc with evaluate(_,?st)=_=>destruct(YdK st z bytes val C ltac:(reflexivity)Alloc)
as(base & Start & Room & Lim & -> & Mem & G)end.
change(Yo s base)in Start;unfold Yo in Start,Hp;rewrite Hp in Start;injection Start as <-.
lazymatch type of Tail with evaluate(_,?st)=_=>exists st,final,(Yaa p bytes)end.
repeat split;try reflexivity;try assumption.
- exact(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)C).
- unfold Yo;cbn[set_var set_locals globals];rewrite G,FLOOKUP_UPDATE;reflexivity.
- exact(Room Fit).
- exact(proj1(evaluate_invariants _ _ _ _ Alloc)).
Qed.
 
Lemma YbZ1 {F} key off width q cap stride d(s t:state 64 F)(tab heap:word 64)ret:
key<>strlit "t" ->key<>strlit "stride" ->key<>strlit "ncap" ->key<>strlit "nodecap" ->
off+8<=88 ->(forall s:state 64 F,YwB s cap stride ->eval s width=Some(ValWord(n2w d))) ->
(2*cap+1)*d<dimword 64 ->(cap+1)*d+32<dimword 64 ->w2n tab+88<=dimword 64 ->
Yam7 s tab heap cap stride ->
evaluate(YacV key off width q,s)=(Some(panSem.Return ret),t) ->
exists next(u v w fin:state 64 F),Yam7 w tab next cap stride /\next=Yaa heap(n2w((2*cap+1)*d)) /\
w2n heap+(2*cap+1)*d<=w2n next /\memory u=memory s /\Ya u key heap /\Ya u(strlit "t")tab /\code u=Yi /\YwB u cap stride /\
evaluate(copy_call(Var Local key)(YeB off)(YaBq(strlit "nodecap")width),u)=(None,v) /\
(forall a,a<>(tab+n2w off)%w ->memory w a=memory v a) /\memory w(tab+n2w off)%w=panSem.Word heap /\
YdA u v(w2n heap)((cap+1)*d) /\memaddrs u=memaddrs s /\memaddrs w=memaddrs s /\
evaluate(q,w)=(Some(panSem.Return ret),fin) /\memory fin=memory t /\globals fin=globals t.
Proof.
intros Kt Ks Kn Kc Off Width Large Small Rt(Code & T & Loc & N & Hp & Limit)E.
destruct(Yi26 key _ _ s t heap _ ret Code Hp Limit(Ya4G _ _ _ _ _ N(Width _ Loc))E)
as(u & fin & next & Nx & Lu & Mu & Cu & Hu & Space & Lim & Run & Result & Gres & Du).
assert(U:Ya u(strlit "t")tab /\YwB u cap stride /\Ya u(strlit "ncap")(n2w(2*cap)) /\Ya u key heap).
{ destruct Loc as(Old & Str);unfold YwB,Ya in *;rewrite Lu,!FLOOKUP_UPDATE;repeat split;repeat match goal with |-context[if decide ?P then _ else _]=>destruct(decide P)end;congruence. }
destruct U as(Tu & Locu & Nu & Dest).
destruct(Ydl _ _ _ _ _(YlT(copy_call _ _ _)eq_refl)Run)as(v & Copy & Tail).
rewrite w2n_n2w,(N.mod_small _ _ Large)in Space.
assert(Room:w2n heap+(cap+1)*d<=dimword 64)by(pose proof(w2n_lt next);nia).
destruct(copy_call_range u v(Var Local key)(YeB off)_ heap((cap+1)*d)Cu Dest(YaVN _ _ _ _(proj1 Locu)(Width _ Locu))Small Room Copy)as(Lv & Outside).
assert(Gv:globals v=globals u)by exact(globals_check_sound _ YzT(copy_call _ _ _)eq_refl u v _ Cu Copy).
assert(Tv:Ya v(strlit "t")tab)by(unfold Ya;rewrite Lv;exact Tu).
assert(Dv:Ya v key heap)by(unfold Ya;rewrite Lv;exact Dest).
destruct(YcM _ _ _ _ _ _ Tail)as(w & Put & End).
destruct(YbE _ _ _(Var Local key)_ _(Ybc v _ _(n2w off)Tv)Dv Put)as(_ & Slot & Other).
destruct(Ybi _ _ _ _ Put)as(Lw & Gw).
assert(Tw:Ya w(strlit "t")tab)by(unfold Ya;rewrite Lw;exact Tv).
assert(Locw:YwB w cap stride)by(unfold YwB,Ya in *;rewrite Lw,Lv;exact Locu).
assert(Nw:Ya w(strlit "ncap")(n2w(2*cap)))by(unfold Ya;rewrite Lw,Lv;exact Nu).
assert(Hw:Yo w next)by(unfold Yo;rewrite Gw,Gv;exact Hu).
assert(Cw:code w=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Put),(evaluate_code_invariant _ _ _ _ Copy);exact Cu).
assert(Dw:memaddrs w=memaddrs s)by(rewrite(proj1(evaluate_invariants _ _ _ _ Put)),(proj1(evaluate_invariants _ _ _ _ Copy));exact Du).
exists next,u,v,w,fin.
exact(conj(conj Cw(conj Tw(conj Locw(conj Nw(conj Hw Lim))))) (conj Nx(conj Space(conj Mu(conj Dest(conj Tu(conj Cu(conj Locu(conj Copy(conj Other(conj Slot(conj Outside(conj Du(conj Dw(conj End(conj Result Gres)))))))))))))))).
Qed.

Lemma YiW9 {F}(s t:state 64 F)ret:evaluate(Yarj,s)=(Some(panSem.Return ret),t) ->globals t=globals s.
Proof.
intros E;destruct(YcM _ _ _ _ _ _ E)as(u & First & Tail).
destruct(YcM _ _ _ _ _ _ Tail)as(z & Put & Ret).
rewrite(YoG _ _ _ Ret);cbn[globals empty_locals set_locals].
rewrite(proj2(Ybi _ _ _ _ Put)),(proj2(Ybi _ _ _ _ First));reflexivity.
Qed.

 
Theorem Yf4e {F}(s t:state 64 F)(tab heap nodes:word 64)cap stride ret:
code s=Yi ->Ya s(strlit "t")tab ->Yo s heap ->w2n heap<=w2n Yy ->
w2n Yy<=w2n tab ->w2n tab+88<=dimword 64 ->
Yaj s tab 80(n2w cap) ->Yaj s tab 8(n2w stride) ->Yaj s tab 40 nodes ->
aligned 3 nodes ->YS tab 88 nodes((cap+1)*32) ->
((w2n Yy<=w2n nodes /\w2n nodes+(cap+1)*32<=dimword 64) \/w2n nodes+(cap+1)*32<=w2n heap) ->
YjO cap stride ->YjW cap stride ->
evaluate(Yh guestFn_htab_grow,s)=(Some(panSem.Return ret),t) ->
exists ns os hp,memory t(tab+n2w 32)%w=panSem.Word heap /\memory t(tab+n2w 40)%w=panSem.Word ns /\memory t(tab+n2w 48)%w=panSem.Word os /\
w2n heap+(2*cap+1)*stride<=w2n ns /\w2n ns+(2*cap+1)*32<=w2n os /\w2n os+(2*cap+1)*8<=w2n hp /\w2n hp<=w2n Yy /\
aligned 3 ns /\aligned 3 os /\aligned 3 hp /\Yo t hp /\
(forall i lane,w2n i<=cap ->lane<4 ->memory t(YbJ ns i(n2w(8*lane)))=memory s(YbJ nodes i(n2w(8*lane)))).
Proof.
intros Code T Hp Lim Hi Rt(D80 & C80)(D8 & C8)(D40 & C40)An NH Place Fits Large E.
rewrite grow_shape in E;destruct(returned_decl _ _ _ _ _ _ _ E)as(old & z & R & Body & ->).
rewrite(Ydn _ _ _ _ T D80 C80)in R;injection R as <-.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(v & u & V & Tail & ->).
cbn[Yaf6 eval extra.OPT_MMAP set_var set_locals locals]in V;rewrite FLOOKUP_UPDATE in V.
change(Some(ValWord((n2w cap:word 64)*n2w 2)%w)=Some v)in V;rewrite word_mul_n2w,N.mul_comm in V;injection V as <-.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
assert(Tp:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v & last & R & End & ->).
rewrite(Ydn pre tab 8 _ Tp D8 C8)in R;injection R as <-.
lazymatch type of End with evaluate(_,?st)=_=>set(e0:=st)in End end.
assert(E0:Yam7 e0 tab heap cap stride).
{ unfold Yam7,YwB,Ya,e0,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto. }
unfold YN9 in End.
destruct(YbZ1(strlit "keys")32(Var Local(strlit "stride"))_ cap stride stride e0 _ tab heap ret ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)
ltac:(lia)(fun st H=>proj2 H)(Large stride(or_introl eq_refl))(Fits stride(or_introl eq_refl))Rt E0 End)
as(n1 & u1 & v1 & w1 & f1 & E1 & Nx1 & Sp1 & Mu1 & Dk1 & Tu1 & Cu1 & Lu1 & Cp1 & Oth1 & Sl1 & Out1 & Du1 & Dw1 & End1 & R1 & G1).
destruct(YbZ1(strlit "nodes")40(panLang.Const(n2w 32))_ cap stride 32 w1 _ tab n1 ret ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)
ltac:(lia)(fun st H=>eq_refl)(Large 32(or_intror(or_introl eq_refl)))(Fits 32(or_intror(or_introl eq_refl)))Rt E1 End1)
as(n2 & u2 & v2 & w2 & f2 & E2 & Nx2 & Sp2 & Mu2 & Dk2 & Tu2 & Cu2 & Lu2 & Cp2 & Oth2 & Sl2 & Out2 & Du2 & Dw2 & End2 & R2 & G2).
destruct(YbZ1(strlit "order")48(panLang.Const(n2w 8))Yarj cap stride 8 w2 f2 tab n2 ret ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)
ltac:(lia)(fun st H=>eq_refl)(Large 8(or_intror(or_intror eq_refl)))(Fits 8(or_intror(or_intror eq_refl)))Rt E2 End2)
as(n3 & u3 & v3 & w3 & f3 & E3 & Nx3 & Sp3 & Mu3 & Dk3 & Tu3 & Cu3 & Lu3 & Cp3 & Oth3 & Sl3 & Out3 & Du3 & Dw3 & End3 & R3 & G3).
pose proof E3 as(_ & _ & _ & _ & Hp3 & Lim3).
pose proof E2 as(_ & _ & _ & _ & _ & Lim2).
pose proof E1 as(_ & _ & _ & _ & _ & Lim1).
assert(An1:aligned 3 n1)by(rewrite Nx1;apply aligned_align).
assert(An2:aligned 3 n2)by(rewrite Nx2;apply aligned_align).
assert(An3:aligned 3 n3)by(rewrite Nx3;apply aligned_align).
assert(Rn:w2n nodes+(cap+1)*32<=dimword 64)by(destruct Place as[[_ P]|P];[exact P|pose proof(w2n_lt heap);lia]).
assert(Fw:forall i lane,w2n i<=cap ->lane<4 ->forall base:word 64,w2n base+(cap+1)*32<=dimword 64 ->
w2n(YbJ base i(n2w(8*lane)))=w2n base+w2n i*32+8*lane).
{ intros i lane I L base B;rewrite(YqO base i(n2w(8*lane))cap B I);[rewrite w2n_n2w,N.mod_small;[reflexivity|change(8*lane<18446744073709551616);lia]|rewrite w2n_n2w,N.mod_small;[lia|change(8*lane<18446744073709551616);lia]]. }
assert(Src:forall i lane,w2n i<=cap ->lane<4 ->memory w1(YbJ nodes i(n2w(8*lane)))=memory s(YbJ nodes i(n2w(8*lane)))).
{ intros i lane I L;pose proof(Fw i lane I L nodes Rn)as W.
rewrite Oth1,Out1,Mu1;[reflexivity| |].
- destruct Place as[[P _]|P];[right|left];lia.
- intro Eq;apply(f_equal w2n)in Eq;rewrite W,Yq in Eq by lia;unfold YS in NH;lia. }
assert(Disj:Ybqz(cap+1)nodes n1).
{ destruct Place as[[P _]|P].
- apply Yivd;lia.
- apply YfQn;[lia|pose proof(w2n_lt Yy);lia]. }
clear Place NH.
assert(Fin:forall a,a<>(tab+n2w 16)%w ->a<>(tab+n2w 80)%w ->memory last a=memory w3 a).
{ intros a A16 A80;rewrite<-R1,<-R2,<-R3;exact(YcR1 w3 f3 tab n3 cap stride ret E3 End3 a A16 A80). }
assert(Off:forall a b,a<88 ->b<88 ->a<>b ->(tab+n2w a)%w<>(tab+n2w b)%w).
{ intros a b A B D Eq;apply Ydg in Eq;[contradiction|change(dimword 64)with 18446744073709551616;lia..]. }
assert(High:forall off,off<88 ->w2n Yy<=w2n(tab+n2w off)%w)by(intros off O;rewrite Yq by lia;lia).
assert(Read40:eval u2(YeB 40)=Some(ValWord nodes)).
{ apply(Ydn u2 tab 40 nodes Tu2);[rewrite Du2,Dw1;exact D40|].
pose proof(High 40 ltac:(lia)).
unfold Yj;rewrite Mu2;rewrite Oth1 by(apply Off;lia);rewrite Out1 by lia;rewrite Mu1;exact C40. }
assert(Amount:eval u2(YaBq(strlit "nodecap")(panLang.Const(n2w 32)))=Some(ValWord(n2w(32*(cap+1))))).
{ rewrite N.mul_comm;exact(YaVN u2(panLang.Const(n2w 32))cap 32(proj1 Lu2)eq_refl). }
pose proof(YjNb u2 v2(Var Local(strlit "nodes"))(YeB 40)_ nodes n1(cap+1)Cu2 Dk2 Read40 Amount ltac:(pose proof(Fits 32(or_intror(or_introl eq_refl)));lia)
An An1 Disj ltac:(pose proof(w2n_lt Yy);lia)Cp2)as Copied.
exists n1,n2,n3.
split;[|split;[|split;[|split;[lia|split;[lia|split;[lia|split;[exact Lim3|split;[exact An1|split;[exact An2|split;[exact An3|split]]]]]]]]]].
- pose proof(High 32 ltac:(lia));change(memory last(tab+n2w 32)%w=panSem.Word heap).
rewrite Fin by(apply Off;lia);rewrite Oth3 by(apply Off;lia);rewrite Out3 by lia;rewrite Mu3;rewrite Oth2 by(apply Off;lia);rewrite Out2 by lia;rewrite Mu2;exact Sl1.
- pose proof(High 40 ltac:(lia));change(memory last(tab+n2w 40)%w=panSem.Word n1).
rewrite Fin by(apply Off;lia);rewrite Oth3 by(apply Off;lia);rewrite Out3 by lia;rewrite Mu3;exact Sl2.
- change(memory last(tab+n2w 48)%w=panSem.Word n2);rewrite Fin by(apply Off;lia);exact Sl3.
- unfold Yo;change(FLOOKUP(globals last)(strlit "heap_ptr")=Some(ValWord n3)).
rewrite<-G1,<-G2,<-G3,(YiW9 w3 f3 ret End3);exact Hp3.
- intros i lane I L;pose proof(Fw i lane I L n1 ltac:(pose proof(w2n_lt Yy);lia))as W.
assert(Ne:forall off,off<88 ->YbJ n1 i(n2w(8*lane))<>(tab+n2w off)%w)
by(intros off O Eq;apply(f_equal w2n)in Eq;rewrite W,Yq in Eq by lia;lia).
change(memory last(YbJ n1 i(n2w(8*lane)))=memory s(YbJ nodes i(n2w(8*lane)))).
rewrite Fin by(apply Ne;lia);rewrite Oth3 by(apply Ne;lia);rewrite Out3 by lia;rewrite Mu3;rewrite Oth2 by(apply Ne;lia).
rewrite(Copied i lane ltac:(lia)L),Mu2;exact(Src i lane I L).
Qed.

 
Lemma Yf6P(nodes i:word 64)cap k:sourceBase<=w2n nodes ->w2n nodes+(cap+1)*32<=2952790016 ->aligned 3 nodes=true ->
w2n i<=cap ->List.In k[0;8;16;24] ->ordinaryDomain(YbJ nodes i(n2w k)).
Proof.
intros Lo Hi Al Ix K.
assert(Kb:k<32)by(cbn in K;lia).
assert(W:w2n(YbJ nodes i(n2w k))=w2n nodes+w2n i*32+k).
{ rewrite(YqO nodes i(n2w k)cap);[rewrite w2n_n2w,N.mod_small;[reflexivity|change(k<18446744073709551616);lia]|change(dimword 64)with 18446744073709551616;lia|exact Ix|rewrite w2n_n2w,N.mod_small;[exact Kb|change(k<18446744073709551616);lia]]. }
apply Y5E;[rewrite W;lia|rewrite W,Yc8q;lia|].
apply aligned_iff;rewrite W;apply aligned_iff in Al;change(w2n nodes mod 8=0)in Al;change((w2n nodes+w2n i*32+k)mod 8=0).
assert(K8:k mod 8=0)by(cbn in K;destruct K as[<-|[<-|[<-|[<-|[]]]]];reflexivity).
rewrite N.Div0.add_mod,(N.Div0.add_mod(w2n nodes)),Al,K8,N.add_0_l.
replace(w2n i*32)with((w2n i*4)*8)by lia;rewrite N.Div0.mod_mul;reflexivity.
Qed.

 
Lemma YjtL {F}(s t:state 64 F)nodes ns bits live tag:
(forall j k,live j ->(k=8 \/k=16 \/k=24) ->memory t(YbJ ns j(n2w k))=memory s(YbJ nodes j(n2w k))) ->
(forall j k,live j ->(k=8 \/k=16 \/k=24) ->memaddrs t(YbJ ns j(n2w k))) ->
Ypf s nodes bits live tag ->Ypf t ns bits live tag.
Proof.
intros Keep Dom O i L;destruct(O i L)as((V & _) & W & E).
split;[split;[unfold Yfa;rewrite Keep by auto;exact V|apply Dom;auto]|split;[exact W|intros Ne]].
destruct(E Ne)as(l & h & (Vl & _) & (Vh & _) & Ll & Lh);exists l,h.
split;[split;[unfold Yfa;rewrite Keep by auto;exact Vl|apply Dom;auto]|split;[split;[unfold Yfa;rewrite Keep by auto;exact Vh|apply Dom;auto]|auto]].
Qed.

Definition YaOi {F}(t:state 64 F)(tab heap ns os hp:word 64)cap stride:=
memory t(tab+n2w 32)%w=panSem.Word heap /\memory t(tab+n2w 40)%w=panSem.Word ns /\memory t(tab+n2w 48)%w=panSem.Word os /\
w2n heap+(2*cap+1)*stride<=w2n ns /\w2n ns+(2*cap+1)*32<=w2n os /\w2n os+(2*cap+1)*8<=w2n hp /\w2n hp<=w2n Yy /\
aligned 3 ns /\aligned 3 os /\aligned 3 hp /\Yo t hp.

Lemma Yf4b {F}(s t:state 64 F)(tab heap nodes:word 64)cap stride:
code s=Yi ->Ya s(strlit "t")tab ->Yo s heap ->w2n heap<=w2n Yy ->
w2n Yy<=w2n tab ->w2n tab+88<=dimword 64 ->
Yaj s tab 80(n2w cap) ->Yaj s tab 8(n2w stride) ->Yaj s tab 40 nodes ->
aligned 3 nodes ->YS tab 88 nodes((cap+1)*32) ->
((w2n Yy<=w2n nodes /\w2n nodes+(cap+1)*32<=dimword 64) \/w2n nodes+(cap+1)*32<=w2n heap) ->
YjO cap stride ->YjW cap stride ->evaluate(Yt0,s)=(None,t) ->
exists ns os hp,YaOi t tab heap ns os hp cap stride /\
(forall i lane,w2n i<=cap ->lane<4 ->memory t(YbJ ns i(n2w(8*lane)))=memory s(YbJ nodes i(n2w(8*lane)))).
Proof.
intros Code T Hp Lim Hi Rt S80 S8 S40 An NH Place Fit Large E.
destruct(YbI _ _ _ _ _ E Logic.I)as(vs & pc & ls & rt & ret & mid & Args & Look & Body & _ & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "htab_grow")=Some([(strlit "t",One)],(Yh guestFn_htab_grow,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code in Look;rewrite Fn in Look.
destruct(_ && _)%bool in Look;[|discriminate Look].
injection Look as BP LS RT;subst pc ls rt.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in Body end.
destruct(Yf4e en mid tab heap nodes cap stride ret Code eq_refl Hp Lim Hi Rt S80 S8 S40 An NH Place Fit Large Body)
as(ns & os & hp & A & B & C & D & G & H & I & J & K & L & M & Copy).
exists ns,os,hp;exact(conj(conj A(conj B(conj C(conj D(conj G(conj H(conj I(conj J(conj K(conj L M))))))))))Copy).
Qed.

Lemma YjNk {F}(s t:state 64 F)r:code s=Yi ->evaluate(Yan2,s)=(r,t) ->globals t=globals s.
Proof. intros C E;exact(globals_check_sound _ YzT Yan2 eq_refl s t _ C E). Qed.

 
Theorem Ygro {F}(s t:state 64 F)(tab heap nodes next:word 64)cap stride ret:
code s=Yi ->Ya s(strlit "t")tab ->Ydj s tab(n2w 0)next cap stride ->Yaj s tab 40 nodes ->
Yo s heap ->w2n heap<=w2n Yy ->w2n Yy<=w2n tab ->w2n tab+88<=dimword 64 ->cap<dimword 64 ->cap<w2n next ->
aligned 3 nodes ->YS tab 88 nodes((cap+1)*32) ->
((w2n Yy<=w2n nodes /\w2n nodes+(cap+1)*32<=dimword 64) \/w2n nodes+(cap+1)*32<=w2n heap) ->
YjO cap stride ->YjW cap stride ->
evaluate(Yh guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->
ret=ValWord next /\Ydj t tab(n2w 0)(next+n2w 1)%w(2*cap)stride /\memaddrs t=memaddrs s /\
(forall off,List.In off[0;24;56] ->memory t(tab+n2w off)%w=memory s(tab+n2w off)%w) /\
exists ns os hp,YaOi t tab heap ns os hp cap stride /\
(forall i lane,w2n i<=cap ->lane<4 ->memory t(YbJ ns i(n2w(8*lane)))=memory s(YbJ nodes i(n2w(8*lane)))).
Proof.
intros Code T Head S40 Hp Lim Hi Rt Small Grow An NH Place Fit Large Run.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dall.
destruct(Head _ _(or_introl eq_refl))as(Df & F0).
destruct(Head _ _(or_intror(or_introl eq_refl)))as(Dn & Nv).
rewrite YagK in Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(f & last & Read & Body & ->).
rewrite(Ydn _ _ _ _ T Df F0)in Read;injection Read as <-.
set(one:=set_var(strlit "f") (ValWord(n2w 0))s)in *.
assert(T1:Ya one(strlit "t")tab)by(apply Yav;[discriminate|exact T]).
assert(G:eval one YG8=Some(ValWord(n2w 0)))by(unfold one;cbn[YG8 eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
apply(YabB _ _ _ _ _ _ G)in Body.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(n & finish & Read & Tail & ->).
change(eval one(YeB 64)=Some n)in Read;rewrite(Ydn _ _ _ _ T1 Dn Nv)in Read;injection Read as <-.
set(two:=set_var(strlit "next") (ValWord next)one)in *.
assert(T2:Ya two(strlit "t")tab)by(apply Yav;[discriminate|exact T1]).
destruct(Ydl _ _ _ _ _(fun a b r R=>QcE.Yih(If Yza Yt0 panLang.Skip)eq_refl a b _ R)Tail)as(u & Guard & End).
destruct(Head 80 _(or_intror(or_intror(or_introl eq_refl))))as(Dc & C).
destruct(Head 8 _(or_intror(or_intror(or_intror eq_refl))))as(Ds & S).
assert(Test:eval two Yza=Some(ValWord(n2w 1))).
{ unfold Yza;cbn[eval];rewrite(Ydn two tab 80 _ T2 Dc C).
assert(I:Ya two(strlit "next")next)by apply YaS;rewrite I;cbn[ValWord word_cmp];rewrite word_lo_w2n,w2n_n2w,N.mod_small by exact Small.
destruct(N.ltb_spec cap(w2n next));[reflexivity|lia]. }
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;rewrite Test in Guard.
change(evaluate(Yt0,two)=(None,u))in Guard.
destruct(Yewu two u tab heap cap stride next Code T2 Hp Lim Hi Rt Head(proj1 S40)Fit Large Guard)
as(Tu & Hu & _ & Frame).
destruct(Yf4b two u tab heap nodes cap stride Code T2 Hp Lim Hi Rt(conj Dc C)(conj Ds S)S40 An NH Place Fit Large Guard)
as(ns & os & hp & Arr & Copy).
destruct(Ydvu u finish tab next(2*cap)stride ret Tu Hu End)as(Ret & Hf).
pose proof(YaNU u finish tab next ret Tu(Hu 64 _(or_intror(or_introl eq_refl)))End)as Fin.
assert(Cu:code u=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Guard)Code).
pose proof(YjNk u finish _ Cu End)as Gf.
assert(Off:forall a b,a<88 ->b<88 ->a<>b ->(tab+n2w a)%w<>(tab+n2w b)%w).
{ intros a b A B D Eq;apply Ydg in Eq;[contradiction|change(dimword 64)with 18446744073709551616;lia..]. }
pose proof Arr as(A32 & A40 & A48 & B1 & B2 & B3 & B4 & Al1 & Al2 & Al3 & Hpu).
change(ret=ValWord next /\Ydj finish tab(n2w 0)(next+n2w 1)%w(2*cap)stride /\memaddrs finish=memaddrs s /\
(forall off,List.In off[0;24;56] ->memory finish(tab+n2w off)%w=memory s(tab+n2w off)%w) /\
exists ns os hp,YaOi finish tab heap ns os hp cap stride /\
(forall i lane,w2n i<=cap ->lane<4 ->memory finish(YbJ ns i(n2w(8*lane)))=memory s(YbJ nodes i(n2w(8*lane))))).
split;[exact Ret|split;[exact Hf|split;[exact Dall|split]]].
- intros off In;rewrite Fin by(apply Off;cbn in In;lia).
change(memory u(tab+n2w off)%w=memory two(tab+n2w off)%w);apply Frame;[rewrite Yq by(cbn in In;lia);lia|].
intros o O;apply Off;unfold YFK in O;cbn in In;lia.
- exists ns,os,hp;split.
+ refine(conj _(conj _(conj _(conj B1(conj B2(conj B3(conj B4(conj Al1(conj Al2(conj Al3 _)))))))))).
* rewrite Fin by(apply Off;lia);exact A32.
* rewrite Fin by(apply Off;lia);exact A40.
* rewrite Fin by(apply Off;lia);exact A48.
* unfold Yo;rewrite Gf;exact Hpu.
+ intros i lane I L;rewrite Fin;[exact(Copy i lane I L)|].
intro Eq;apply(f_equal w2n)in Eq.
rewrite(YqO ns i(n2w(8*lane))(2*cap))in Eq;[|pose proof(w2n_lt Yy);lia|lia|rewrite w2n_n2w,N.mod_small;[lia|change(8*lane<18446744073709551616);lia]].
rewrite Yq in Eq by lia;rewrite w2n_n2w,N.mod_small in Eq by(change(8*lane<18446744073709551616);lia);pose proof(w2n_lt Yy);lia.
Qed.

 
Theorem YeK3 {F}(s t:state 64 F)(tab heap nodes next bit:word 64)cap stride ret bits live tag:
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "bit")bit ->
Ydj s tab(n2w 0)next cap stride ->Yaj s tab 40 nodes ->
Yo s heap ->sourceBase<=w2n heap ->w2n heap<=w2n Yy ->w2n Yy<=w2n tab ->w2n tab+88<=dimword 64 ->
cap<w2n next ->w2n next<=2*cap ->2*cap<dimword 64 ->
aligned 3 nodes ->YS tab 88 nodes((cap+1)*32) ->
((w2n Yy<=w2n nodes /\w2n nodes+(cap+1)*32<=dimword 64) \/w2n nodes+(cap+1)*32<=w2n heap) ->
YjO cap stride ->YjW cap stride ->
(forall i,live i ->w2n i<=cap) ->Ypf s nodes bits live tag ->
evaluate(Yh guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->
ret=ValWord next /\Ydj t tab(n2w 0)(next+n2w 1)%w(2*cap)stride /\memaddrs t=memaddrs s /\
(forall off,List.In off[0;24;56] ->memory t(tab+n2w off)%w=memory s(tab+n2w off)%w) /\
exists ns os hp,YaOi t tab heap ns os hp cap stride /\Ypf t ns bits live tag /\
Ykm t ns next 24 bit /\(forall k,List.In k[0;8;16;24] ->memaddrs t(YbJ ns next(n2w k))).
Proof.
intros M T Bit Head S40 Hp Base Lim Hi Rt Grow Bn Small An NH Place Fit Large Bound O Run.
change(evaluate(DecCall(strlit "n")One(strlit "htab_new_node")[Var Local(strlit "t")]Y71,s)=(Some(panSem.Return ret),t))in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & id & z & fin & A & L & Node & Tail & ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A;injection A as <-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_node")=Some([(strlit "t",One)],(Yh guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set(entry:=st)in * end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
destruct(Ygro entry z tab heap nodes next cap stride id(proj1 M)eq_refl Head S40 Hp Lim Hi Rt ltac:(lia)Grow An NH Place Fit Large Node)
as(-> & Hz & Dz & Kz & ns & os & hp & Arr & Copy).
pose proof Arr as(A32 & A40 & A48 & B1 & B2 & B3 & B4 & Al1 & Al2 & Al3 & Hpz).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yav;[discriminate|exact T]).
assert(Bp:Ya pre(strlit "bit")bit)by(apply Yav;[discriminate|exact Bit]).
assert(Nsp:Yaj pre tab 40 ns).
{ split;[change(memaddrs z(tab+n2w 40)%w);rewrite Dz;exact(proj1 S40)|exact A40]. }
destruct(YbsV pre fin tab ns next bit ret Tp(YaS _ _ _)Bp Nsp Tail)as(Id & Doms & Writes).
pose proof(proj1(evaluate_invariants _ _ _ _ Tail))as Dfin.
assert(Rn:w2n ns+(2*cap+1)*32<=dimword 64)by(pose proof(w2n_lt Yy);lia).
assert(Out:forall c,w2n Yy<=w2n c ->~YTo ns next c).
{ intros c High(k & In & E);subst c;rewrite(YqO ns next(n2w k)(2*cap)Rn Bn)in High;
[rewrite w2n_n2w,N.mod_small in High;[cbn in In;lia|change(k<18446744073709551616);cbn in In;lia]|rewrite w2n_n2w,N.mod_small;[cbn in In;lia|change(k<18446744073709551616);cbn in In;lia]]. }
assert(Hfield:forall off,off<88 ->w2n Yy<=w2n(tab+n2w off)%w)by(intros off Oo;rewrite Yq by lia;lia).
assert(Dall:memaddrs fin=memaddrs s)by(rewrite Dfin;exact Dz).
change(ret=ValWord next /\Ydj fin tab(n2w 0)(next+n2w 1)%w(2*cap)stride /\memaddrs fin=memaddrs s /\
(forall off,List.In off[0;24;56] ->memory fin(tab+n2w off)%w=memory s(tab+n2w off)%w) /\
exists ns os hp,YaOi fin tab heap ns os hp cap stride /\Ypf fin ns bits live tag /\
Ykm fin ns next 24 bit /\(forall k,List.In k[0;8;16;24] ->memaddrs fin(YbJ ns next(n2w k)))).
assert(HK:forall off,off<88 ->memory fin(tab+n2w off)%w=memory z(tab+n2w off)%w)
by(intros off Oo;rewrite Writes,YUG by exact(Out _(Hfield off Oo));reflexivity).
split;[exact Id|split;[|split;[exact Dall|split]]].
- apply(header_transfer z fin);[exact Dfin|intros off In;apply HK;cbn in In;lia|exact Hz].
- intros off In;rewrite HK by(cbn in In;lia);exact(Kz off In).
- assert(Cp:code pre=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Node)(proj1 M)).
pose proof(globals_check_sound _ YzT Y71 eq_refl pre fin _ Cp Tail)as Gfin.
exists ns,os,hp;split;[|split;[|split]].
+ refine(conj _(conj _(conj _(conj B1(conj B2(conj B3(conj B4(conj Al1(conj Al2(conj Al3 _))))))))));
[rewrite HK by lia;exact A32|rewrite HK by lia;exact A40|rewrite HK by lia;exact A48|unfold Yo;rewrite Gfin;exact Hpz].
+ apply(YjtL s fin nodes ns bits live tag);[|intros j k Lj K|exact O].
* intros j k Lj K.
assert(Bj:w2n j<=cap)by exact(Bound j Lj).
assert(Nj:~YTo ns next(YbJ ns j(n2w k))).
{ intros(o & In & E);destruct(Yb4k ns j next(2*cap)k o Rn ltac:(lia)Bn ltac:(lia)ltac:(cbn in In;lia)E)as(Ej & _);subst j;lia. }
rewrite Writes,YUG by exact Nj.
change(memory z(YbJ ns j(n2w k))=memory s(YbJ nodes j(n2w k))).
destruct K as[->|[->| ->]];[exact(Copy j 1 Bj ltac:(lia))|exact(Copy j 2 Bj ltac:(lia))|exact(Copy j 3 Bj ltac:(lia))].
* rewrite Dall,(proj2 M);apply(Yf6P ns j(2*cap)k);[lia|rewrite<-YD0;lia|exact Al1|pose proof(Bound j Lj);lia|destruct K as[->|[->| ->]];cbn;auto].
+ split;[unfold Yfa;rewrite Writes;unfold initialized_word,Yade|rewrite Dfin;exact(Doms 24 ltac:(cbn;auto 5))].
destruct(decide(_=YbJ ns next(n2w 24)))as[_|Ne];[reflexivity|contradiction].
+ intros k In;rewrite Dfin;exact(Doms k In).
Qed.

 
Theorem YfLC {F}(s t:state 64 F)(tab keys nodes ord pos next n p bit root heap:word 64)size stride cap value ret live tag:
Yml s tab keys nodes ord pos size stride cap ->Ydj s tab(n2w 0)next cap stride ->
YS keys((cap+1)*stride)nodes((cap+1)*32) ->
w2n next=cap ->1<=cap ->w2n pos<cap ->2*cap<dimword 64 ->
Yo s heap ->sourceBase<=w2n heap ->w2n heap<=w2n Yy ->w2n Yy<=w2n tab ->aligned 3 nodes ->
((w2n Yy<=w2n nodes /\w2n nodes+(cap+1)*32<=dimword 64) \/w2n nodes+(cap+1)*32<=w2n heap) ->
YjO cap stride ->YjW cap stride ->
(forall i,live i ->0<w2n i<w2n next) ->Ypf s nodes(n2w size*n2w 8)%w live tag ->
live n ->(p=n2w 0 \/live p) ->w2n bit<w2n(n2w size*n2w 8:word 64) ->Yaj s tab 56 root ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")bit ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Ya s(strlit "n")n ->Ya s(strlit "p")p ->
evaluate(Yka,s)=(Some(panSem.Return ret),t) ->
exists ns os hp,YaOi t tab heap ns os hp cap stride /\
Ypf t ns(n2w size*n2w 8)%w(YkM live(next+n2w 1)%w next)(Ymu tag(next+n2w 1)%w next bit(n2w size*n2w 8)%w) /\
Ydj t tab(n2w 0)(next+n2w 1+n2w 1)%w(2*cap)stride /\Yml t tab heap ns os(pos+n2w 1)%w size stride(2*cap) /\
(Yaj t tab 56 root \/Yaj t tab 56(next+n2w 1)%w) /\memaddrs t=memaddrs s.
Proof.
intros Lay Head KN Nx Cap1 Ps Small Hp Base Lim Hi An Place Fit Large Live O Ln Lp Bb Root M T Bit V N P Run.
pose proof Lay as(Dist & KH & _ & Width & _ & Rk & _ & _ & _ & Ns & _).
pose proof Dist as(Rt & Rn & Ro & NH & OH & NO).
assert(Sep:YuJ tab nodes cap)by(unfold YuJ;unfold YS in NH;lia).
assert(Off:forall a b,a<88 ->b<88 ->a<>b ->(tab+n2w a)%w<>(tab+n2w b)%w).
{ intros a b A B D E;apply Ydg in E;[contradiction|change(dimword 64)with 18446744073709551616;lia..]. }
assert(Ni:w2n(next+n2w 1)%w=w2n next+1).
{ rewrite<-(n2w_w2n next)at 1;rewrite word_add_n2w,w2n_n2w,N.mod_small;[reflexivity|lia]. }
assert(Bits:w2n bit<=w2n(n2w size*n2w 8:word 64))by lia.
change Yka with(DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]Yo7)in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(B:w2n next<=cap)by lia.
assert(LiveB:forall i,live i ->w2n i<=cap /\i<>next)by(intros i L;destruct(Live i L);split;[lia|intro E;subst;lia]).
pose proof(Yghv entry z tab next size stride keys nodes ord pos cap value id _ live tag M eq_refl eq_refl Head B Ps Lay KN LiveB O Call)as Lz.
destruct(Ya43 entry z tab next size stride keys nodes ord pos cap value id M eq_refl eq_refl Head B Ps Lay Call)as(V24 & _ & -> & Gz & Next & Layout).
pose proof(proj1(evaluate_invariants _ _ _ _ Call))as Dz.
destruct(YaUY tab nodes ord cap next pos Dist B ltac:(lia))as(Hd & Ho & _).
assert(R56:Yaj z tab 56 root).
{ split;[change(memaddrs z(tab+n2w 56)%w);rewrite Dz;exact(proj1 Root)|].
unfold Yj;rewrite(YbTS entry z tab next size stride keys nodes ord pos cap value(ValWord next)M eq_refl eq_refl Head B Ps Lay Call);[exact(proj2 Root)| | | | |].
- assert(Nm:w2n next*stride<=cap*stride)by(apply N.mul_le_mono_r;exact B).
rewrite Yq by lia;unfold YS in KH;destruct KH as[KH|KH];[left;lia|right;nia].
- intros(off & In & Eq);refine(Hd 56(n2w off)ltac:(lia)_ Eq);rewrite w2n_n2w,N.mod_small;[cbn in In;lia|change(off<18446744073709551616);cbn in In;lia].
- exact(Ho 56 ltac:(lia)).
- exact(Off 56 24 ltac:(lia)ltac:(lia)ltac:(lia)).
- exact(Off 56 64 ltac:(lia)ltac:(lia)ltac:(lia)). }
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
change Yo7 with(DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]Yus)in Tail.
destruct(Ya8 _ _ _ _ _ _ _ _ Tail)as(vs2 & pc2 & ls2 & sh2 & id2 & z2 & fin2 & Args2 & Look2 & Call2 & Tail2 & ->).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yav;[discriminate|exact T]).
assert(Dp:Ya pre(strlit "d")bit)by(apply Yav;[discriminate|exact Bit]).
cbn[extra.OPT_MMAP eval]in Args2;rewrite Tp,Dp in Args2;injection Args2 as <-.
assert(Fn2:FLOOKUP Yi(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(Yh guestFn_htab_new_internal,One)))by(vm_compute;reflexivity).
assert(Cp:code pre=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M)).
unfold lookup_code in Look2;rewrite Cp,Fn2 in Look2;destruct(_ && _)%bool in Look2;[injection Look2 as <- <- <-|discriminate Look2].
lazymatch type of Call2 with evaluate(_,?st)=_=>set(entry2:=st)in * end.
pose proof Layout as(_ & _ & _ & _ & _ & _ & L0z & L8z & L32z & Nsz & L24z & L48z).
assert(M2:mapped entry2)by exact(YP _ entry _ _ Call M).
assert(Hp2:Yo entry2 heap)by(unfold Yo;change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord heap));rewrite Gz;exact Hp).
assert(Bd:forall i,live i ->w2n i<=cap)by(intros i L;destruct(Live i L);lia).
assert(Gr:cap<w2n(next+n2w 1)%w)by lia.
destruct(YeK3 entry2 z2 tab heap nodes(next+n2w 1)%w bit cap stride id2(n2w size*n2w 8)%w live tag M2 eq_refl eq_refl Next Nsz Hp2 Base Lim Hi Rt
Gr ltac:(lia)Small An NH Place Fit Large Bd Lz Call2)as(-> & Hz2 & Dz2 & Kz2 & ns & os & hp & Arr & Lns & Vni & Dni).
assert(Lone:Ypf z nodes(n2w size*n2w 8)%w(fun i=>i=next)(fun _=>(n2w size*n2w 8)%w)).
{ intros i ->;split;[exact V24|split;[lia|intros Ne;contradiction]]. }
destruct(YeK3 entry2 z2 tab heap nodes(next+n2w 1)%w bit cap stride(ValWord(next+n2w 1)%w)(n2w size*n2w 8)%w(fun i=>i=next)(fun _=>(n2w size*n2w 8)%w)
M2 eq_refl eq_refl Next Nsz Hp2 Base Lim Hi Rt Gr ltac:(lia)Small An NH Place Fit Large ltac:(intros i ->;lia)Lone Call2)as(_ & _ & _ & _ & ns' & os' & hp' & Arr' & Lnl & _ & _).
assert(Ens:ns'=ns)by(pose proof(proj1(proj2 Arr))as X;pose proof(proj1(proj2 Arr'))as Y;rewrite X in Y;injection Y as ->;reflexivity).
subst ns'.
assert(Vnl:Ykm z2 ns next 24(n2w size*n2w 8)%w)by exact(proj1(Lnl next eq_refl)).
pose proof Arr as(A32 & A40 & A48 & B1 & B2 & B3 & B4 & Al1 & Al2 & Al3 & Hpz).
pose proof(proj1(evaluate_invariants _ _ _ _ Call2))as Dz2'.
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(pre2:=st)in * end.
assert(Tp2:Ya pre2(strlit "t")tab)by(unfold Ya,pre2,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Ns3:Yaj pre2 tab 40 ns).
{ split;[change(memaddrs z2(tab+n2w 40)%w);rewrite Dz2;change(memaddrs entry2(tab+n2w 40)%w);exact(proj1 Nsz)|exact A40]. }
assert(Sep2:YuJ tab ns(2*cap))by(unfold YuJ;pose proof(w2n_lt Yy);lia).
assert(Bn:w2n n<=cap)by(destruct(Live n Ln);lia).
assert(Bp:w2n p<=cap)by(destruct Lp as[->|L];[change(0<=cap);lia|destruct(Live p L);lia]).
assert(NiNl:(next+n2w 1)%w<>next)by(intro E;apply(f_equal w2n)in E;lia).
assert(NiN:(next+n2w 1)%w<>n)by(intro E;destruct(Live n Ln);apply(f_equal w2n)in E;lia).
assert(NlN:next<>n)by(intro E;destruct(Live n Ln);subst;lia).
assert(NiP:(next+n2w 1)%w<>p)by(intro E;destruct Lp as[->|L];apply(f_equal w2n)in E;[change(w2n(n2w 0:word 64))with 0 in E;lia|destruct(Live p L);lia]).
assert(FNi:~live(next+n2w 1)%w)by(intro L;destruct(Live _ L);lia).
assert(FNl:~live next)by(intro L;destruct(Live _ L);lia).
assert(LzP:Ypf pre2 ns(n2w size*n2w 8)%w live tag)by exact Lns.
assert(VniP:Ykm pre2 ns(next+n2w 1)%w 24 bit)by exact Vni.
assert(VnlP:Ykm pre2 ns next 24(n2w size*n2w 8)%w)by exact Vnl.
pose proof(YgR6 pre2 fin2 tab ns(2*cap)(next+n2w 1)%w next n p bit(n2w size*n2w 8)%w live tag ret Sep2 ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)
NiNl NiN NlN NiP FNi FNl Ln(fun i L=>ltac:(pose proof(Bd i L);lia))ltac:(intro E;rewrite E in Bb;lia)Bits LzP VniP VnlP(Dni 8 ltac:(cbn;auto))(Dni 16 ltac:(cbn;auto))
Tp2(Ydn _ _ _ _ Tp2(proj1 Ns3)(proj2 Ns3))(YaS _ _ _)
ltac:(unfold Ya,pre2,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity)
ltac:(unfold Ya,pre2,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact N)
ltac:(unfold Ya,pre2,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact P)Tail2)as Lfin.
destruct(YgR3 pre2 fin2 tab ns(2*cap)(next+n2w 1)%w next n p ret Sep2 ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Tp2(Ydn _ _ _ _ Tp2(proj1 Ns3)(proj2 Ns3))(YaS _ _ _)
ltac:(unfold Ya,pre2,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity)
ltac:(unfold Ya,pre2,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact N)
ltac:(unfold Ya,pre2,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact P)Tail2)as(Dfin & Hkeep & R56').
assert(Cz2:code pre2=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Call2)Cp).
pose proof(globals_check_sound _ YzT Yus eq_refl pre2 fin2 _ Cz2 Tail2)as Gfin.
assert(Dall:memaddrs fin2=memaddrs s)by(rewrite Dfin;change(memaddrs z2=memaddrs s);rewrite Dz2;exact Dz).
assert(Dz2s:memaddrs z2=memaddrs z)by(rewrite Dz2;reflexivity).
assert(HK:forall off,off<88 ->off<>56 ->memory fin2(tab+n2w off)%w=memory z2(tab+n2w off)%w)by(intros off O1 O2;exact(Hkeep off O1 O2)).
change(exists ns0 os0 hp0,YaOi fin2 tab heap ns0 os0 hp0 cap stride /\
Ypf fin2 ns0(n2w size*n2w 8)%w(YkM live(next+n2w 1)%w next)(Ymu tag(next+n2w 1)%w next bit(n2w size*n2w 8)%w) /\
Ydj fin2 tab(n2w 0)(next+n2w 1+n2w 1)%w(2*cap)stride /\Yml fin2 tab heap ns0 os0(pos+n2w 1)%w size stride(2*cap) /\
(Yaj fin2 tab 56 root \/Yaj fin2 tab 56(next+n2w 1)%w) /\memaddrs fin2=memaddrs s).
exists ns,os,hp;split;[|split;[exact Lfin|split;[|split;[|split;[|exact Dall]]]]].
- refine(conj _(conj _(conj _(conj B1(conj B2(conj B3(conj B4(conj Al1(conj Al2(conj Al3 _))))))))));
[rewrite HK by lia;exact A32|rewrite HK by lia;exact A40|rewrite HK by lia;exact A48|unfold Yo;rewrite Gfin;exact Hpz].
- apply(header_transfer z2 fin2);[exact Dfin|intros off In;apply HK;cbn in In;lia|exact Hz2].
- pose proof Lay as(_ & _ & Pos0 & Wd & Sz & _).
assert(Slot:forall off w,off<88 ->off<>56 ->Yaj z2 tab off w ->Yaj fin2 tab off w).
{ intros off w O1 O2(Dm & Vm);split;[rewrite Dfin;exact Dm|unfold Yj;rewrite HK by lia;exact Vm]. }
assert(SlotZ:forall off w,List.In off[0;24] ->Yaj z tab off w ->Yaj z2 tab off w).
{ intros off w In(Dm & Vm);split;[rewrite Dz2s;exact Dm|unfold Yj;change(memory z2(tab+n2w off)%w=panSem.Word w);rewrite(Kz2 off ltac:(cbn in In|-*;tauto));exact Vm]. }
refine(conj _(conj _(conj Pos0(conj Wd(conj Sz(conj _(conj _(conj _(conj _(conj _(conj _ _))))))))))).
+ unfold YbqH,YS;pose proof(w2n_lt Yy);lia.
+ unfold YS;lia.
+ pose proof(w2n_lt Yy);lia.
+ apply Slot;[lia|lia|exact(SlotZ 0 _ ltac:(cbn;auto)L0z)].
+ apply Slot;[lia|lia|exact(Hz2 8 _(or_intror(or_intror(or_intror eq_refl))))].
+ apply Slot;[lia|lia|split;[change(memaddrs z2(tab+n2w 32)%w);rewrite Dz2s;exact(proj1 L32z)|exact A32]].
+ apply Slot;[lia|lia|split;[change(memaddrs z2(tab+n2w 40)%w);rewrite Dz2s;exact(proj1 Nsz)|exact A40]].
+ apply Slot;[lia|lia|exact(SlotZ 24 _ ltac:(cbn;auto)L24z)].
+ apply Slot;[lia|lia|split;[change(memaddrs z2(tab+n2w 48)%w);rewrite Dz2s;exact(proj1 L48z)|exact A48]].
- assert(R56z2:Yaj z2 tab 56 root).
{ split;[change(memaddrs z2(tab+n2w 56)%w);rewrite Dz2s;exact(proj1 R56)|unfold Yj;change(memory z2(tab+n2w 56)%w=panSem.Word root);rewrite(Kz2 56 ltac:(cbn;tauto));exact(proj2 R56)]. }
destruct R56' as[E|E];[left|right];(split;[change(memaddrs fin2(tab+n2w 56)%w);rewrite Dfin;exact(proj1 R56z2)|unfold Yj]).
+ change(memory fin2(tab+n2w 56)%w=panSem.Word root);rewrite E;exact(proj2 R56z2).
+ change(memory fin2(tab+n2w 56)%w=panSem.Word(next+n2w 1)%w);exact E.
Qed.

Lemma Yh7l {F}(s t:state 64 F)(tab keys nodes ord pos next root leaf b ka heap:word 64)live tag size stride cap value ret:
Yml s tab keys nodes ord pos size stride cap ->Ydj s tab(n2w 0)next cap stride ->
YS keys((cap+1)*stride)nodes((cap+1)*32) ->
(forall i k,w2n i<=cap ->List.In k[0;8;16;24] ->memaddrs s(YbJ nodes i(n2w k))) ->
w2n next=cap ->1<=cap ->w2n pos<cap ->2*cap<dimword 64 ->size*8<dimword 64 ->
Yo s heap ->sourceBase<=w2n heap ->w2n heap<=w2n Yy ->w2n Yy<=w2n tab ->aligned 3 nodes ->
((w2n Yy<=w2n nodes /\w2n nodes+(cap+1)*32<=dimword 64) \/w2n nodes+(cap+1)*32<=w2n heap) ->
YjO cap stride ->YjW cap stride ->
(forall i,live i ->0<w2n i<w2n next) ->Ypf s nodes(n2w size*n2w 8)%w live tag ->live root ->
Yaj s tab 56 root ->live leaf ->tag leaf=(n2w size*n2w 8)%w ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")b ->eval s YpW=Some(ValWord ka) ->
Ya s(strlit "klen")(n2w size) ->(size=20 \/size=52) ->Ya s(strlit "leaf")leaf ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(Ysg,s)=(Some(panSem.Return ret),t) ->memaddrs t=memaddrs s /\
(Y76 t tab keys nodes ord pos next root size stride cap live tag \/
exists bit root' ns os hp,w2n bit<size*8 /\(root'=root \/root'=(next+n2w 1)%w) /\YaOi t tab heap ns os hp cap stride /\
Y76 t tab heap ns os(pos+n2w 1)%w(next+n2w 1+n2w 1)%w root' size stride(2*cap)
(YkM live(next+n2w 1)%w next)(Ymu tag(next+n2w 1)%w next bit(n2w size*n2w 8)%w)).
Proof.
intros Lay Head KN Mapped Nx Cap1 Ps Small Bsz Hp Base Lim Hi An Place Fit Large Live O Lr Rs Ll Tl M T K A Len Width L V Run.
pose proof Lay as(Dist & _ & _ & _ & _ & _ & _ & _ & _ & Ns & _).
pose proof Dist as(Rt & Rn & _ & NH & _).
assert(Sep:YuJ tab nodes cap)by(unfold YuJ;unfold YS in NH;lia).
assert(Bound:forall i,live i ->w2n i<=cap)by(intros i Li;destruct(Live i Li);lia).
destruct(YcLR s t ka b size ret M K A Len Width Run)as[(f & w & fin & Ne & Up & Frame)|(f & g & d & fin & Dsm & New & Frame)].
- lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st)in Up end.
assert(Tp:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
destruct(Yhl3 pre fin tab nodes leaf cap value ret _ live tag Sep Bound Ll Tl(Ydn _ _ _ _ Tp(proj1 Ns)(proj2 Ns))
ltac:(apply Yav;[discriminate|exact L])ltac:(unfold pre;cbn[eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V)O Up)
as(Lf & Df & Hf).
assert(Dt:memaddrs t=memaddrs s)by(change(memaddrs(Yl t)=memaddrs s);rewrite Frame;exact Df).
split;[exact Dt|left].
change(Y76(Yl t)tab keys nodes ord pos next root size stride cap live tag);rewrite Frame.
split;[exact Lf|split;[|split]].
+ apply(header_transfer pre fin);[exact Df|intros off In;apply Hf;cbn in In;lia|exact Head].
+ apply(YcVX pre fin);[exact Df|intros off In;apply Hf;cbn in In;lia|exact Lay].
+ split;[change(memaddrs fin(tab+n2w 56)%w);rewrite Df;exact(proj1 Rs)|unfold Yj;change(memory fin(tab+n2w 56)%w=panSem.Word root);rewrite Hf by lia;exact(proj2 Rs)].
- lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st)in New end.
assert(Tp:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Bits:w2n(n2w size*n2w 8:word 64)=size*8)by(rewrite word_mul_n2w,w2n_n2w,N.mod_small;[reflexivity|exact Bsz]).
destruct(YbIy pre fin Yka nodes root(n2w size*n2w 8)%w live tag d ret O Lr
ltac:(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity)ltac:(rewrite Bits;lia)
(Ydn _ _ _ _ Tp(proj1 Ns)(proj2 Ns))(Ydn _ _ _ _ Tp(proj1 Rs)(proj2 Rs))New)
as(u & fin2 & (i & p & I & Li & P & Lp) & Fr & Keep & Tail & End).
assert(Mu:mapped u)by(change(mapped(Yl u));rewrite Fr;exact M).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite Keep;[exact Tp|vm_compute;reflexivity|discriminate|discriminate|discriminate]).
assert(Du:Ya u(strlit "d")d)by(unfold Ya;rewrite Keep;[unfold pre;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|vm_compute;reflexivity|discriminate|discriminate|discriminate]).
assert(Vu:FLOOKUP(locals u)(strlit "value")=Some(Val value))by(rewrite Keep;[unfold pre;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V|vm_compute;reflexivity|discriminate|discriminate|discriminate]).
assert(Hpu:Yo u heap)by(unfold Yo;change(FLOOKUP(globals(Yl u))(strlit "heap_ptr")=Some(ValWord heap));rewrite Fr;exact Hp).
destruct(YfLC u fin2 tab keys nodes ord pos next i p d root heap size stride cap value ret live tag
ltac:(change(Yml(Yl u)tab keys nodes ord pos size stride cap);rewrite Fr;exact Lay)
ltac:(change(Ydj(Yl u)tab(n2w 0)next cap stride);rewrite Fr;exact Head)KN
Nx Cap1 Ps Small Hpu Base Lim Hi An Place Fit Large Live ltac:(change(Ypf(Yl u)nodes(n2w size*n2w 8)%w live tag);rewrite Fr;exact O)
Li Lp ltac:(rewrite Bits;lia)ltac:(change(Yaj(Yl u)tab 56 root);rewrite Fr;exact Rs)
Mu Tu Du Vu I P Tail)as(ns & os & hp & Arr & Lf & Hf & Yf & Rf & Df).
assert(Dt:memaddrs t=memaddrs s)by(change(memaddrs(Yl t)=memaddrs s);rewrite Frame,<-End;change(memaddrs fin2=memaddrs s);rewrite Df;change(memaddrs(Yl u)=memaddrs(Yl s));rewrite Fr;reflexivity).
split;[exact Dt|right].
assert(ArrT:YaOi t tab heap ns os hp cap stride)
by(change(YaOi(Yl t)tab heap ns os hp cap stride);rewrite Frame,<-End;exact Arr).
destruct Rf as[Rf|Rf];[exists d,root,ns,os,hp|exists d,(next+n2w 1)%w,ns,os,hp];(split;[exact Dsm|split;[auto|split;[exact ArrT|]]]).
+ change(Y76(Yl t)tab heap ns os(pos+n2w 1)%w(next+n2w 1+n2w 1)%w root size stride(2*cap)
(YkM live(next+n2w 1)%w next)(Ymu tag(next+n2w 1)%w next d(n2w size*n2w 8)%w));rewrite Frame,<-End;
exact(conj Lf(conj Hf(conj Yf Rf))).
+ change(Y76(Yl t)tab heap ns os(pos+n2w 1)%w(next+n2w 1+n2w 1)%w(next+n2w 1)%w size stride(2*cap)
(YkM live(next+n2w 1)%w next)(Ymu tag(next+n2w 1)%w next d(n2w size*n2w 8)%w));rewrite Frame,<-End;
exact(conj Lf(conj Hf(conj Yf Rf))).
Qed.

Theorem Yc15 {F}(s t:state 64 F)(tab keys nodes ord pos next root b heap:word 64)live tag size stride cap value ret:
Yml s tab keys nodes ord pos size stride cap ->Ydj s tab(n2w 0)next cap stride ->
YS keys((cap+1)*stride)nodes((cap+1)*32) ->
(forall i k,w2n i<=cap ->List.In k[0;8;16;24] ->memaddrs s(YbJ nodes i(n2w k))) ->
w2n next=cap ->1<=cap ->w2n pos<cap ->2*cap<dimword 64 ->size*8<dimword 64 ->(size=20 \/size=52) ->
Yo s heap ->sourceBase<=w2n heap ->w2n heap<=w2n Yy ->w2n Yy<=w2n tab ->aligned 3 nodes ->
((w2n Yy<=w2n nodes /\w2n nodes+(cap+1)*32<=dimword 64) \/w2n nodes+(cap+1)*32<=w2n heap) ->
YjO cap stride ->YjW cap stride ->
(forall i,live i ->0<w2n i<w2n next) ->Ypf s nodes(n2w size*n2w 8)%w live tag ->live root ->
Yaj s tab 56 root ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")b ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->memaddrs t=memaddrs s /\
(Y76 t tab keys nodes ord pos next root size stride cap live tag \/
exists bit root' ns os hp,w2n bit<size*8 /\(root'=root \/root'=(next+n2w 1)%w) /\YaOi t tab heap ns os hp cap stride /\
Y76 t tab heap ns os(pos+n2w 1)%w(next+n2w 1+n2w 1)%w root' size stride(2*cap)
(YkM live(next+n2w 1)%w next)(Ymu tag(next+n2w 1)%w next bit(n2w size*n2w 8)%w)).
Proof.
intros Lay Head KN Mapped Nx Cap1 Ps Small Bsz Width Hp Base Lim Hi An Place Fit Large Live O Lr Rs M T K V Run.
assert(B:forall i,live i ->w2n i<=cap)by(intros i Li;destruct(Live i Li);lia).
assert(NZ:forall i,live i ->i<>n2w 0)by(intros i Li E;destruct(Live i Li);subst;change(w2n(n2w 0:word 64))with 0 in *;lia).
pose proof Lay as(_ & _ & _ & _ & _ & _ & Len & Str & Ks & Ns & _).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len & last1 & Read & R1 & ->).
change(eval s(YeB 0)=Some len)in Read;rewrite(Ydn _ _ _ _ T(proj1 Len) (proj2 Len))in Read;injection Read as <-.
destruct(returned_decl _ _ _ _ _ _ _ R1)as(str & last2 & ReadS & R2 & ->).
assert(T1:Ya(set_var(strlit "klen")(ValWord(n2w size))s)(strlit "t")tab)by(apply Yav;[discriminate|exact T]).
change(eval(set_var(strlit "klen")(ValWord(n2w size))s)(YeB 8)=Some str)in ReadS.
rewrite(Ydn _ _ _ _ T1(proj1 Str)(proj2 Str))in ReadS;injection ReadS as <-.
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in * end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ya8 _ _ _ _ _ _ _ _ R2)as(vs & bd & ls & rt & val & z & u & A & L & Call & Tail & ->);clear Run R1 R2.
cbn[extra.OPT_MMAP eval]in A;rewrite Tb in A;destruct(FLOOKUP(locals before)(strlit "key"))eqn:Kb;[injection A as <-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[|discriminate L].
injection L as Bd LS RT;subst bd ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
destruct(Yb26 entry z tab(n2w size)nodes root live tag val eq_refl Len Ns Rs O Lr Call)as(leaf & -> & Valid & Tag).
pose proof(YzV entry z _(proj1 M)Call)as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(keyptr & last & KR & End & ->).
lazymatch type of KR with eval ?q _=_=>set(lookup_end:=q)in * end.
assert(Tl:Ya lookup_end(strlit "t")tab)by(unfold lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(KSlot:Yaj lookup_end tab 32 keys)by(change(Yaj(Yl z)tab 32 keys);rewrite Frame;exact Ks).
change(eval lookup_end(YeB 32)=Some keyptr)in KR;rewrite(Ydn _ _ _ _ Tl(proj1 KSlot)(proj2 KSlot))in KR;injection KR as <-.
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st)in * end.
assert(F0:Yl st0=Yl s)by exact Frame.
assert(Lf:Ya st0(strlit "leaf")leaf)by(unfold st0,lookup_end,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq(If Ym6 YrW panLang.Skip)Ysg,st0)=(Some(panSem.Return ret),last))in End.
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in End;cbn[evaluate_body Ym6 eval]in End;rewrite Lf in End.
cbn[ValWord asm.word_cmp]in End.
destruct(bool_decide(leaf=n2w 0))eqn:Z in End.
{ apply bool_decide_spec in Z;exfalso;exact(NZ leaf Valid Z). }
cbn in End;rewrite evaluate_eqn in End;cbn[evaluate_body]in End.
change(evaluate(Ysg,st0)=(Some(panSem.Return ret),last))in End.

assert(Adr:eval st0 YpW=Some(ValWord(keys+leaf*n2w stride)%w)).
{ unfold YpW,st0,lookup_end,before;cbn[eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some(ValWord(keys+(leaf*n2w stride+n2w 0))%w)=Some(ValWord(keys+leaf*n2w stride)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(Mst:mapped st0)by(change(mapped(Yl st0));rewrite F0;exact M).
assert(Tg:tag leaf=(n2w size*n2w 8)%w)by(destruct Tag as[E|E];[exfalso;exact(NZ leaf Valid E)|exact E]).
assert(Ds0:memaddrs st0=memaddrs s)by(change(memaddrs(Yl st0)=memaddrs(Yl s));rewrite F0;reflexivity).
assert(Hp0:Yo st0 heap)by(unfold Yo;change(FLOOKUP(globals(Yl st0))(strlit "heap_ptr")=Some(ValWord heap));rewrite F0;exact Hp).
destruct(Yh7l st0 last tab keys nodes ord pos next root leaf b(keys+leaf*n2w stride)%w heap live tag size stride cap value ret
ltac:(change(Yml(Yl st0)tab keys nodes ord pos size stride cap);rewrite F0;exact Lay)
ltac:(change(Ydj(Yl st0)tab(n2w 0)next cap stride);rewrite F0;exact Head)KN
ltac:(intros j k Bj In;rewrite Ds0;exact(Mapped j k Bj In))Nx Cap1 Ps Small Bsz Hp0 Base Lim Hi An Place Fit Large Live
ltac:(change(Ypf(Yl st0)nodes(n2w size*n2w 8)%w live tag);rewrite F0;exact O)Lr
ltac:(change(Yaj(Yl st0)tab 56 root);rewrite F0;exact Rs)Valid Tg Mst
ltac:(unfold st0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tl)
ltac:(unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K)Adr
ltac:(unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity)Width Lf
ltac:(unfold st0,lookup_end,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V)End)as(Dl & Post).
split;[change(memaddrs last=memaddrs s);rewrite Dl;exact Ds0|exact Post].
Qed.
End QXo.

Module Qyr.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import alignment.

Import QcW.
Import Q1E Q2y QiL Qbd.
Import Qad QabU Qae Qfi QkN Q2o QfZ Qbc QaF QaJ Qak QU Qav Qap Qdl Qik QaI Qaq QY Qxo Qa7 QZ QmG QaX QaC QN QT QAb QlZ QQ Q9A QgP Qea.
Import Parameters SourceSemantics.
Import Qme Qk9 Qacg QlN Qds QaY Qadf.

Import Qabf QLC QabF Qaar QOA Q00 Q1v Qabh QsR QuM Qacj Qvx Qbd QJ1 Qds QQ Qd0 QabS Q8E QKv QGK QvE QMh Qac Qac5 QOt QmM QsO Qack.

Import QXo QTg Qlm QaS Q2n QcD Qxo Q2o QwH QjT QLZ Qab QIe QwF QJm.
Import SourceAllocation.

 
Definition Yccu(cap:N):Prop:=exists k,cap=4*2^k.
Lemma YhUU cap:Yccu cap ->N.Even cap.
Proof. intros(k & ->);exists(2*2^k);lia. Qed.
Coercion YhUU:Yccu>->N.Even.
Lemma YhUY cap:Yccu cap ->Yccu(2*cap).
Proof. intros(k & ->);exists(k+1);rewrite N.pow_add_r;change(2^1)with 2;lia. Qed.
Lemma YhUV:Yccu 4.
Proof. exists 0;reflexivity. Qed.

 
Definition Ymt {F}(s:state 64 F)(tab okeys onodes oord:word 64)ocap size stride:=
exists keys nodes ord pos next root tag cap,
Y76 s tab keys nodes ord pos next root size stride cap(fun i=>0<w2n i<w2n next)tag /\
YS keys((cap+1)*stride)nodes((cap+1)*32) /\
(forall i k,w2n i<=cap ->List.In k[0;8;16;24] ->memaddrs s(YbJ nodes i(n2w k))) /\
((w2n next=1 /\root=n2w 0 /\w2n pos=0) \/(0<w2n root<w2n next /\w2n next=2*w2n pos)) /\
w2n next<=cap /\Yccu cap /\2<=cap /\cap<134217728 /\stride<1048576 /\size*8<dimword 64 /\(size=20 \/size=52) /\
aligned 3 nodes /\w2n Yy<=w2n tab /\YaG sourceBase(globals s) /\
((keys=okeys /\nodes=onodes /\ord=oord /\cap=ocap /\w2n Yy<=w2n nodes /\w2n nodes+(cap+1)*32<=dimword 64) \/
(sourceBase<=w2n keys /\w2n keys+(cap+1)*stride<=w2n nodes /\w2n nodes+(cap+1)*32<=w2n ord /\YaG(w2n ord+(cap+1)*8)(globals s))).

Lemma YavG cap stride:cap<134217728 ->stride<1048576 ->YjO cap stride /\YjW cap stride.
Proof.
intros C S;split;intros w[->|[->| ->]];change(dimword 64)with 18446744073709551616;nia.
Qed.

Lemma YkpQ(live:word 64->Prop)(next:word 64)i:0<w2n next ->w2n next+2<dimword 64 ->(forall j,live j <->0<w2n j<w2n next) ->
YkM live(next+n2w 1)%w next i <->0<w2n i<w2n next+2.
Proof.
intros Z B L;unfold YkM;rewrite L.
assert(N1:w2n(next+n2w 1)%w=w2n next+1)by(apply Yasv with(n:=dimword 64);lia).
split;[intros[H|[->| ->]];lia|intros H].
destruct(N.lt_ge_cases(w2n i)(w2n next))as[Lt|Ge];[left;lia|right].
destruct(N.eq_dec(w2n i)(w2n next))as[E|Ne];[right;exact(word_eq_w2n _ _ E)|left;apply word_eq_w2n;lia].
Qed.

 
Theorem Ya3G {F}(s t:state 64 F)(tab okeys onodes oord b:word 64)ocap size stride value ret:
Ymt s tab okeys onodes oord ocap size stride ->mapped s ->
Ya s(strlit "t")tab ->Ya s(strlit "key")b ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
Ymt t tab okeys onodes oord ocap size stride /\memaddrs t=memaddrs s.
Proof.
intros(keys & nodes & ord & pos & next & root & tag & cap & Post & KN & Mapped & Shape & Nc & Ev & C2 & Cb & Sb & Bsz & Width & An & Hi & Floor & Place)M T K V Run.
destruct(YavG cap stride Cb Sb)as(Fit & Large).
assert(Small:cap<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(Run':=Run).
pose proof(YabM s t(Yh guestFn_htab_set)_ sourceBase ltac:(vm_compute;reflexivity)M Floor Run(or_intror(ex_intro _ _ eq_refl)))as Floor'.
assert(PlaceT:(keys=okeys /\nodes=onodes /\ord=oord /\cap=ocap /\w2n Yy<=w2n nodes /\w2n nodes+(cap+1)*32<=dimword 64) \/
(sourceBase<=w2n keys /\w2n keys+(cap+1)*stride<=w2n nodes /\w2n nodes+(cap+1)*32<=w2n ord /\YaG(w2n ord+(cap+1)*8)(globals t))).
{ destruct Place as[Orig|(Sk & KE & NO & Ford)];[left;exact Orig|right;split;[exact Sk|split;[exact KE|split;[exact NO|]]]].
exact(YabM s t(Yh guestFn_htab_set)_ _ ltac:(vm_compute;reflexivity)M Ford Run(or_intror(ex_intro _ _ eq_refl))). }
assert(Mt:mapped t)by exact(YP _ _ _ _ Run M).
destruct(N.lt_ge_cases(w2n next)cap)as[Lt|Ge].
- destruct(YdD3 s t tab keys nodes ord pos next root b tag size stride cap value ret Post KN Mapped Shape Lt Ev Small Bsz Width M T K V Run)
as(Dt & (pos' & next' & root' & tag' & Post' & KN' & Mapped' & Shape' & Nc' & Ev' & _ & _ & _)).
split;[|exact Dt].
exists keys,nodes,ord,pos',next',root',tag',cap.
repeat(split;[eassumption|]);exact PlaceT.
- assert(Eq:w2n next=cap)by lia.
destruct Shape as[(N1 & _ & _)|(Rr & Np)];[lia|].
destruct Post as(O & Head & Lay & Rs).
destruct Floor as(hp & Hpg & Lo & Up).
assert(PlaceX:(w2n Yy<=w2n nodes /\w2n nodes+(cap+1)*32<=dimword 64) \/w2n nodes+(cap+1)*32<=w2n hp).
{ destruct Place as[(_ & _ & _ & _ & P1 & P2)|(_ & _ & NO & (hp2 & Hpg2 & L2 & _))];[left;exact(conj P1 P2)|right].
rewrite Hpg in Hpg2;injection Hpg2 as <-;lia. }
assert(Small2:2*cap<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(Yc15 s t tab keys nodes ord pos next root b hp(fun i=>0<w2n i<w2n next)tag size stride cap value ret
Lay Head KN Mapped Eq ltac:(lia)ltac:(lia)Small2 Bsz Width Hpg Lo Up Hi An PlaceX Fit Large ltac:(intros i L;exact L)O Rr Rs M T K V Run)
as(Dt & [Same|(bit & root' & ns & os & hp' & Bb & Rr' & Arr & Post')]);split;try exact Dt.
+ exists keys,nodes,ord,pos,next,root,tag,cap.
split;[exact Same|split;[exact KN|split;[intros i k Bi In;rewrite Dt;exact(Mapped i k Bi In)|split;[right;exact(conj Rr Np)|]]]].
repeat(split;[eassumption|]);exact PlaceT.
+ pose proof Arr as(A32 & A40 & A48 & B1 & B2 & B3 & B4 & Al1 & Al2 & Al3 & Hpz).
assert(Lim:w2n Yy=2952790016)by exact YD0.
assert(N2:w2n(next+n2w 1+n2w 1)%w=w2n next+2)by(rewrite Yasv with(n:=dimword 64);try rewrite Yasv with(n:=dimword 64);lia).
assert(Px:w2n(pos+n2w 1)%w=w2n pos+1)by(apply Yasv with(n:=dimword 64);lia).
exists hp,ns,os,(pos+n2w 1)%w,(next+n2w 1+n2w 1)%w,root',(Ymu tag(next+n2w 1)%w next bit(n2w size*n2w 8)%w),(2*cap).
destruct Post' as(O' & H' & L' & R').
split;[split;[|exact(conj H'(conj L' R'))]|].
{ apply(YeFC t ns _(YkM(fun i=>0<w2n i<w2n next)(next+n2w 1)%w next)_(Ymu tag(next+n2w 1)%w next bit(n2w size*n2w 8)%w));[|reflexivity|exact O'].
intros i;rewrite N2;symmetry;apply YkpQ;[lia|lia|reflexivity]. }
split;[unfold YS;lia|].
split;[intros i k Bi In;rewrite(proj2 Mt);apply(Yf6P ns i(2*cap)k);[lia|lia|exact Al1|exact Bi|exact In]|].
split;[right;split;[destruct Rr' as[-> | ->];[lia|rewrite Yasv with(n:=dimword 64);lia]|lia]|].
split;[lia|split;[exact(YhUY cap Ev)|split;[lia|split;[lia|split;[exact Sb|split;[exact Bsz|split;[exact Width|split;[exact Al1|split;[exact Hi|split;[exact Floor'|]]]]]]]]]].
right;split;[lia|split;[lia|split;[lia|exists hp';split;[exact Hpz|lia]]]].
Qed.

 
Theorem YaqO {F}(s t:state 64 F)(tab okeys onodes oord b a:word 64)ocap size stride value ret:
Ymt s tab okeys onodes oord ocap size stride ->mapped s ->
Ya s(strlit "t")tab ->Ya s(strlit "key")b ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
w2n Yy<=w2n a ->YEm a tab okeys onodes oord stride ocap ->memory t a=memory s a.
Proof.
intros(keys & nodes & ord & pos & next & root & tag & cap & Post & KN & Mapped & Shape & Nc & Ev & C2 & Cb & Sb & Bsz & Width & An & Hi & Floor & Place)M T K V Run High Apart.
destruct(YavG cap stride Cb Sb)as(Fit & Large).
destruct Post as(O & Head & Lay & Rs).
pose proof Lay as(Dist & KH & Pos0 & Wd & Sz & Rk & _).
pose proof Dist as(Rt & Rn & Ro & _).
assert(Room:Y4z tab keys nodes ord stride cap)by(unfold Y4z;lia).
destruct Floor as(hp & Hpg & Lo & Up).
assert(Ap:YEm a tab keys nodes ord stride cap).
{ destruct Place as[(-> & -> & -> & -> & _)|(_ & KE & NO & (hp2 & Hpg2 & L2 & U2))];[exact Apart|].
rewrite Hpg in Hpg2;injection Hpg2 as <-.
destruct Apart as(St & _);unfold YEm,Ysv;split;[exact St|lia]. }
destruct Shape as[(N1 & -> & P0)|(Rr & Np)].
- assert(Empty:Yd5 s tab)by exact(proj2 Rs).
pose proof(Ydtx s t tab next size stride keys nodes ord pos cap value ret M T V Empty Head ltac:(lia)ltac:(lia)Lay Run)as W.
apply W;destruct Ap as(St & Sk & Sn & So);destruct Room as(R1 & R2 & R3 & R4).
intros[Key|[Int|[Ord|(i & In & E)]]].
+ unfold Ysv in Sk;assert(Nm:w2n next*stride<=cap*stride)by(apply N.mul_le_mono_r;lia);nia.
+ exact(Ya5q a nodes next cap ltac:(lia)R3 Sn Int).
+ exact(YdIW a ord pos cap ltac:(lia)R4 So Ord).
+ cbn in In;subst a;apply(Ybsr _ tab i ltac:(lia)R1 St);reflexivity.
- apply(YkbO s t tab keys nodes ord pos next root b hp a(fun i=>0<w2n i<w2n next)tag size stride cap value ret
Room Ap Lay Head Nc ltac:(lia)ltac:(lia)ltac:(change(dimword 64)with 18446744073709551616;lia)Bsz Width Hpg Up Hi Fit Large High O Rr
ltac:(intros i L;cbv beta in L;lia)ltac:(intros i L E;cbv beta in L;subst;change(w2n(n2w 0:word 64))with 0 in L;lia)Rs M T K V Run).
Qed.

Definition YenD {F}(start:state 64 F)tab okeys onodes oord ocap size stride(u:state 64 F):=
Ymt u tab okeys onodes oord ocap size stride /\memaddrs u=memaddrs start /\
forall a,w2n Yy<=w2n a ->YEm a tab okeys onodes oord stride ocap ->memory u a=memory start a.

 
Theorem YenC {F}(start t:state 64 F)(tab okeys onodes oord:word 64)ocap size stride rv:
mapped start ->Ya start(strlit "dst")tab ->Ymt start tab okeys onodes oord ocap size stride ->
evaluate(Yh guestFn_htab_union_into,start)=(Some(panSem.Return rv),t) ->
YenD start tab okeys onodes oord ocap size stride t.
Proof.
intros M Dst Ready Run.
change(YenD start tab okeys onodes oord ocap size stride(Yl t)).
refine(YbAB start(YenD start tab okeys onodes oord ocap size stride)(proj1 M)_ t rv Run _).
- intros entry finish v At Set_(R & D & Keep).
destruct(YapF start entry tab(proj1 M)Dst At)as(caller & key & val & _ & T & K & V & _ & _).
assert(Me:mapped entry)by exact(path_mapped _ _ _ _ M At).
assert(Re:Ymt entry tab okeys onodes oord ocap size stride)by exact R.
destruct(Ya3G entry finish tab okeys onodes oord key ocap size stride(Word val)v Re Me T K V Set_)as(R' & D').
split;[exact R'|split;[change(memaddrs finish=memaddrs start);rewrite D';exact D|]].
intros a High Ap;change(memory finish a=memory start a).
rewrite(YaqO entry finish tab okeys onodes oord key a ocap size stride(Word val)v Re Me T K V Set_ High Ap);exact(Keep a High Ap).
- split;[exact Ready|split;[reflexivity|intros;reflexivity]].
Qed.

Lemma Yk4f(base:word 64)off:aligned 3 base=true ->off mod 8=0 ->scratchStart<=w2n base ->w2n base+off+8<=scratchEnd ->
scratchEnd<=dimword 64 ->ordinaryDomain(base+n2w off)%w.
Proof.
intros Al O Lo Hi D.
apply aligned_iff in Al;change(w2n base mod 8=0)in Al.
assert(W:w2n(base+n2w off)%w=w2n base+off)by(apply Yq;lia).
apply scratch_in_ordinaryDomain;rewrite W;[rewrite N.Div0.add_mod,Al,O;reflexivity|lia].
Qed.

 
Theorem YiR0 {F}(s:state 64 F)(tab keys nodes ord parent:word 64):
mapped s ->Yrn tab keys nodes ord parent 24 4 ->
(forall i w,List.In(i,w)(Y0Y keys nodes ord) ->Yj s tab i=panSem.Word w) ->
aligned 3 tab=true ->aligned 3 nodes=true ->w2n parent<=scratchEnd ->YaG sourceBase(globals s) ->
Ymt s tab keys nodes ord 4 20 24.
Proof.
intros M Ord H At An Pe Floor.
pose proof Ord as(Lo & ON & NK & KT & TP).
destruct(YdTg tab keys nodes ord parent 24 4 Ord)as(Dist & KH).
assert(SE:scratchEnd<=dimword 64)by(vm_compute;discriminate).
assert(SS:w2n Yy=scratchStart)by(rewrite YD0,Yc8q;reflexivity).
assert(HD:forall off,off<88 ->off mod 8=0 ->memaddrs s(tab+n2w off)%w).
{ intros off O8 Om;rewrite(proj2 M);apply Yk4f;[exact At|exact Om|lia|lia|exact SE]. }
assert(Slot:forall off w,off<88 ->off mod 8=0 ->List.In(off,w)(Y0Y keys nodes ord) ->Yaj s tab off w).
{ intros off w O8 Om In;split;[exact(HD off O8 Om)|exact(H off w In)]. }
exists keys,nodes,ord,(n2w 0),(n2w 1),(n2w 0),(fun _=>n2w 0),4.
split;[split;[|split;[|split]]|].
- intros i L;cbv beta in L;change(w2n(n2w 1:word 64))with 1 in L;lia.
- intros off w Cases;destruct Cases as[E|[E|[E|E]]];injection E as -> ->;
(split;[apply HD;reflexivity|apply H;cbn;tauto]).
- refine(conj Dist(conj KH(conj _(conj _(conj _(conj _(conj _(conj _(conj _(conj _(conj _ _)))))))))));
try(apply Slot;[lia|reflexivity|cbn;tauto]);try lia;change(dimword 64)with 18446744073709551616;pose proof(w2n_lt parent);lia.
- apply Slot;[lia|reflexivity|cbn;tauto].
- split;[unfold YS;lia|].
split;[intros i k Bi In;rewrite(proj2 M);assert(Kb:k<32)by(cbn in In;lia);
assert(Fw:w2n(YbJ nodes i(n2w k))=w2n nodes+w2n i*32+k)
by(rewrite(YqO nodes i(n2w k)4);[rewrite w2n_n2w,N.mod_small;[reflexivity|change(k<18446744073709551616);cbn in In;lia]|pose proof(w2n_lt parent);lia|exact Bi|rewrite w2n_n2w,N.mod_small;[cbn in In;lia|change(k<18446744073709551616);cbn in In;lia]]);
apply scratch_in_ordinaryDomain;rewrite Fw;[|lia];
apply aligned_iff in An;change(w2n nodes mod 8=0)in An;
assert(K8:k mod 8=0)by(cbn in In;destruct In as[<-|[<-|[<-|[<-|[]]]]];reflexivity);
rewrite N.Div0.add_mod,(N.Div0.add_mod(w2n nodes)),An,K8,N.add_0_l;replace(w2n i*32)with((w2n i*4)*8)by lia;rewrite N.Div0.mod_mul;reflexivity|].
split;[left;split;[reflexivity|split;[reflexivity|reflexivity]]|].
split;[change(w2n(n2w 1:word 64))with 1;lia|split;[exact YhUV|split;[lia|split;[lia|split;[lia|split;[change(dimword 64)with 18446744073709551616;lia|split;[left;reflexivity|split;[exact An|split;[lia|split;[exact Floor|]]]]]]]]]].
left;repeat split;try reflexivity;[lia|pose proof(w2n_lt parent);lia].
Qed.

 



 



 
End Qyr.

Module QabA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO Qkt QeO QbF QfF Qay QaH.
Import Qak QeN QiY QaV Qjt QjE QdS QY QZ.
Import QAC QGr QgR Qgb.
Import Q8F QoK QdN QdX Qap Qa7.
Import QRe QR5 QQd QdL Qhk Qav5 Qaq Qd6 QbNw Q6d.
Lemma Ycdq {F}(s t:state 64 F)ev bs pl rows n bo arr tx log builder msg fence first:
YxA s ev bs pl rows n bo arr tx log builder msg fence first ->
(forall k,List.In k Ylu ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->
(forall i,List.In i[144;216] ->Yj t ev i=Yj s ev i) ->
YxA t ev bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros[Z|(hp & old & fresh & warm & dst & cap & Layout & Dst & Cap & Size & Sep)]Keys Dom Byte Words Slots.
- left;rewrite Slots by(cbn;auto);exact Z.
- right;exists hp,old,fresh,warm,dst,cap;split;[|rewrite(Slots 144 ltac:(cbn;auto)),(Slots 216 ltac:(cbn;auto));tauto].
pose proof(proj1 Layout)as(H & Al & Lim & _).
apply(YbsN s t _ _ _ _ _ _ _ _ _ _ _ _ hp hp old fresh warm Layout);try assumption.
+ unfold Yo;rewrite Keys by(cbn;auto);exact H.
+ lia.
+ apply Keys;cbn;auto.
+ apply Keys;cbn;auto.
+ intros a Live;apply Words;pose proof(Ysq s _ _ _ _ _ _ _ _ _ _ _ _ hp old fresh warm(proj1 Layout)a Live);change(w2n hp<=scratchStart)in Lim;lia.
Qed.
Theorem YgI0 {F}(s t:state 64 F)ev r bs pl rows n bo arr tx log builder msg fence first:
mapped s ->YG ev ->YD s ev ->Yge s ev ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
YxA s ev bs pl rows n bo arr tx log builder msg fence first ->
evaluate(Yh guestFn_stack_push,s)=(r,t) ->Yaf r ->
YxA t ev bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Ev Stack Width Valid Run Flow.
destruct Stack as(base & sp & cap & fp & top & B & Sp & Cap & Size & Limit & Low & Gap & High & Bottom & Floor & Ordered & Top).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Cells:forall addr,(w2n addr+8<=scratchStart \/ w2n ev<=w2n addr) ->YaTn ev addr ->memory t addr=memory s addr).
{ destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- intros addr Side Away;destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
+ apply(YWG s t ev base cap sp rv M Fr Ev B Sp Cap Room(proj2 Limit)ltac:(pose proof(w2n_lt ev);lia)Width Run addr);[destruct Side;[left|right];lia|apply Away;cbn;auto].
+ destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
* destruct Side as[L|H].
-- exact(Yczw s t ev sp cap fp top rv M Fr Ev Sp Cap High Bottom Floor Ordered ltac:(lia)ltac:(lia)Width Run addr L).
-- exact(proj1(YaBr s t ev sp cap fp top rv M Fr Ev Sp Cap High Bottom Floor Ordered ltac:(lia)ltac:(lia)Width Run)addr ltac:(lia)Away).
* destruct(Yaap s t ev sp cap _ M Fr Ev Sp Cap Max Full Run)as([Bad|Bad] & _);discriminate Bad.
- change(tag=strlit "EvmErr")in Flow;subst tag;intros;destruct(YNP s t ev sp cap exn M Fr Ev Sp Cap Size(proj2 Limit)Run)as(_ & _ & Eq);now rewrite(f_equal fst Eq:memory t=memory s). }
apply(Ycdq s t ev _ _ _ _ _ _ _ _ _ _ _ _ Valid);try assumption.
- intros k In;exact(globals_check_sound k _(Yvk k 6)_((proj1(forallb_forall _ _))push_table_keys k In)s t _(proj1 M)Run).
- intros addr Small;apply Cells;[auto|intros i I;apply Ypy;try exact Fr;destruct I as[<-|[<-|[<-|[]]]];lia].
- intros i I;apply Cells;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof;assert(Small:2965299200<dimword 64)by(vm_compute;reflexivity).
+ right;destruct I as[<-|[<-|[]]];rewrite Yq by lia;lia.
+ intros j J Eq;apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[]]];destruct J as[<-|[<-|[<-|[]]]];rewrite !Yq in Eq by lia;lia.
Qed.

Import QwA Qqk QuS Q6d QBk QYE Qa0 Qm4 Qcf Qyl.
Lemma Yiu6 {F}(s t:state 64 F)args ev rec r bs pl rows n bo arr tx log builder msg fence first:
mapped s ->YG ev ->Ya0 s ev rec ->YxA s ev bs pl rows n bo arr tx log builder msg fence first ->
evaluate(discard "stack_push" args,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
YxA t ev bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr(Ev & Cur & Empty & Stack)Valid Run Flow;unfold discard in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;try solve[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate].
destruct(lookup_code _ _ _)as[[p[ls sh]]|]eqn:L in Run;try solve[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate].
destruct(clock s=?0)eqn:Clock in Run;try solve[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate].
assert(Enter:QJ.entry_call s(strlit "stack_push")args p ls sh)by(exists vs;split;[exact A|split;[exact L|now apply N.eqb_neq]]).
destruct(YB4 s args p ls sh(proj1 M)Enter)as(-> & Width).
rewrite fix_clock_evaluate in Run;set(en:=set_locals ls(dec_clock s))in *.
assert(Ven:YxA en ev bs pl rows n bo arr tx log builder msg fence first).
{ apply(Ycdq s en ev _ _ _ _ _ _ _ _ _ _ _ _ Valid);intros;reflexivity. }
destruct(evaluate(Yh guestFn_stack_push,en))as[[res|]z]eqn:Body in Run;
[destruct res|];try solve[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate].
- destruct(negb _)in Run;[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate|injection Run as <- <-].
pose proof(YgI0 en z ev _ _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ev Stack Width Ven Body Logic.I)as Vz.
eapply(Ycdq z _ ev _ _ _ _ _ _ _ _ _ _ _ _ Vz);intros;reflexivity.
- injection Run as <- <-;destruct Flow as[Bad|(exn & Eq)];[discriminate|injection Eq as -> ->].
pose proof(YgI0 en z ev _ _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ev Stack Width Ven Body eq_refl)as Vz.
eapply(Ycdq z _ ev _ _ _ _ _ _ _ _ _ _ _ _ Vz);intros;reflexivity.
Qed.
Theorem YjG2 {F}(s t:state 64 F)p ev rec r bs pl rows n bo arr tx log builder msg fence first:
(p=Yy8 \/p=YtA) ->mapped s ->YG ev ->
Yd0 s ev rec bs pl rows n bo arr tx log builder msg fence first ->
YxA s ev bs pl rows n bo arr tx log builder msg fence first ->evaluate(p,s)=(r,t) ->
(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
Yd0 t ev rec bs pl rows n bo arr tx log builder msg fence first /\YxA t ev bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Q M Fr I V E Flow;assert(Shape:p=Seq Yn7(Yyo p))by(destruct Q as[->| ->];reflexivity).
rewrite Shape in E at 1;destruct(YoZ Yn7(Yyo p)s t r ltac:(apply YlY;unfold YlJ;cbn[List.In];tauto) (proj1 M)E Flow)as(u & SetData & Push).
destruct(Yatn s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr I V SetData)as(Iu & Vu).
pose proof(YP _ _ _ _ SetData M)as Mu.
split.
- apply(Yqa(Yyo p)u t ev rec 1 r _ _ _ _ _ _ _ _ _ _ _ _(Ya6q _ Q)Mu Fr Iu Push).
destruct Flow as[->|(exn & ->)];[exact Logic.I|reflexivity].
- destruct Q as[->| ->];[change(evaluate(discard "stack_push"[YWd 0],u)=(r,t))in Push|change(evaluate(discard "stack_push"[YWd 1],u)=(r,t))in Push];
eapply(Yiu6 u t _ ev rec r _ _ _ _ _ _ _ _ _ _ _ _ Mu Fr(proj1 Iu)Vu);eassumption.
Qed.
End QabA.

Module QWy.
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
Import QT QN QU QkY QpN QQ QG0 QD7 QaY Qa0 Qmq QoM Qex.
Import asm.
Import panLang.
Open Scope N_scope.

Import QJZ QmR QfX Qxv Qp0 QqF QtV QbP.

Import Qut Qb3 QqD QpK Qdn Qay QaH Qb6.
Import QaX Qat Qfb Qak QaF.
Import QaJ Qa7.
Import QiG.
Local Opaque evaluate.
Import QoZ.


Import Qhz.

Import QY QZ QhP Qaw QhD QhI QaP Qf2.
Import alignment.
Local Opaque Yi.

Import Qap.

Import QcW.
Import Qow Qce.
Import QB2 Qjq QnT QbU QpY QJ Qav.
Import Qcz.
Import Qac.
Import QOg QNK Qcf QdX Ql3 Qgf QaE QbF QdO.
Import QKc QUS QzF Q9w QTx Qoq Qh8 QiV Qa1 Qdi Qaa Qaf.
Import QuS Qep Qer QcE QeL Qd6 Qbr QaC Qbd Qm4 QCx.
Import QQ9 QZ.
Import QT7 Qyl QwA Qqk Qab Qoj.
Import QbV QOU Qa2 Qbw Qah Qm5 QY Q6d.
Import QBk QabA QRe QJ8 Qaag.
Definition YkMW(offsets:list N):=forallb(fun i=>(i<?280) && negb(i=?144) && negb(i=?216))offsets.
Lemma YlG3 {F}(s t:state 64 F)p r ev names offsets bs pl rows n bo arr tx log builder msg fence first:
mapped s ->YG ev ->YD s ev ->YxA s ev bs pl rows n bo arr tx log builder msg fence first ->
forallb(Ya2v(Ydv names)offsets)names=true ->forallb(preserves_key(strlit "ev")4)names=true ->
bound_frame_writes(Ydv names)offsets p=true ->YoO p=true ->YkMW offsets=true ->
forallb(fun k=>call_global_check k(preserves_key k 6)p)Ylu=true ->
evaluate(p,s)=(r,t) ->YxA t ev bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M(Low & Roof & _)Ev Valid Calls EvChecks Writes Check Off Keys Run.
change(w2n ev+280<=2965299200)in Roof;assert(Small:2965299200<dimword 64)by(vm_compute;reflexivity).
assert(Keep:forall a,(forall i,List.In i offsets ->a<>(ev+n2w i)%w) ->memory t a=memory s a).
{ intros a Dist;pose proof(YcJA _ _ _ _ _ _(proj1 M)Ev(Yyb _ _ EvChecks)(YcJz _ _ Calls)Writes Dist)as Sep.
exact(YgH p s a(proj1 M)Sep(p,s)(reached_root _ _)Check r t Run). }
assert(Allowed:forall i,List.In i offsets ->i<280 /\i<>144 /\i<>216).
{ intros i I;pose proof(proj1(forallb_forall _ _)Off i I)as B;repeat rewrite andb_true_iff in B;destruct B as((A & B) & C);
apply N.ltb_lt in A;apply Bool.negb_true_iff,N.eqb_neq in B,C;auto. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(Ycdq s t ev _ _ _ _ _ _ _ _ _ _ _ _ Valid);try assumption.
- intros k I;exact(YbD k _(Ybw k 6)p(proj1(forallb_forall _ _)Keys k I)s t r(proj1 M)Run).
- intros a L;apply Keep;intros i I Eq;specialize(Allowed i I);subst a;rewrite Yq in L by lia;lia.
- intros i I;apply Keep;intros j J Eq;specialize(Allowed j J);apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[]]];rewrite !Yq in Eq by lia;lia.
Qed.




Corollary Ya1K {F}(s t:state 64 F)r ev bs pl rows n bo arr tx log builder msg fence first:
mapped s ->YG ev ->YD s ev ->YxA s ev bs pl rows n bo arr tx log builder msg fence first ->
evaluate(Ynh,s)=(r,t) ->YxA t ev bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Ev V Run;apply(YlG3 s t Ynh r ev YceL accounting_slots _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ev V);try exact Run;vm_compute;reflexivity.
Qed.
End QWy.

Module QabK.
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
Import QT QN QU QkY QpN QQ QG0 QD7 QaY Qa0 Qmq QoM Qex.
Import asm.
Import panLang.
Open Scope N_scope.

Import QJZ QmR QfX Qxv Qp0 QqF QtV QbP.

Import Qut Qb3 QqD QpK Qdn Qay QaH Qb6.
Import QaX Qat Qfb Qak QaF.
Import QaJ Qa7.
Import QiG.
Local Opaque evaluate.
Import QoZ.


Import Qhz.

Import QY QZ QhP Qaw QhD QhI QaP Qf2.
Import alignment.
Local Opaque Yi.

Import Qap.

Import QcW.
Import Qow Qce.
Import QB2 Qjq QnT QbU QpY QJ Qav.
Import Qcz.
Import Qac.
Import QOg QNK Qcf QdX Ql3 Qgf QaE QbF QdO.
Import QKc QUS QzF Q9w QTx Qoq Qh8 QiV Qa1 Qdi Qaa Qaf.
Import QuS Qep Qer QcE QeL Qd6 Qbr QaC Qbd Qm4 QCx.
Import QQ9 QZ.
Import QT7 Qyl QwA Qqk Qab Qaag Qoj.
Import QbV QOU Qa2 Qbw Qah Qm5 QY Q6d.
Import Q9y Qbjo QaL Qnr QKb.
Theorem YiAS {F}(s t:state 64 F)child ev rec logs tab bs pl rows n bo arr tx log builder msg fence first:
mapped s ->Ya s(strlit "child")child ->YG ev ->w2n child+280<=w2n ev ->
w2n logs+24<=w2n child ->w2n tab+88<=w2n child ->
holds(Ybeg child 88 logs 8)(memory s) ->holds(Ybeg child 136 tab 24)(memory s) ->
Yd0 s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(Yc0,s)=(None,t) ->
Yd0 t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Ch(FloorEv & Limit & _)Gap LogFit TabFit Logs Table
((Ev & Cur & (empty & Empty) & base & sp & cap & fp & top & A & B & C & Height & Cap & Floor & Roof & Top & Fp & Low & Ord & High) & Ix)Run.
change(w2n ev+280<=2965299200)in Limit;assert(Small:2965299200<dimword 64)by(vm_compute;reflexivity).
destruct(YaQ YI Yc0 s)as(k & W).
destruct(YBG _ _ _ _ _ Run W)as(vs & body & ls & sh & rv & z & cost & Args & L & Call & Work & End & _).
cbn[extra.OPT_MMAP eval]in Args;rewrite Ch in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "incorporate_child_on_success")=Some([(strlit "child",One)],(Yh guestFn_incorporate_child_on_success,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(Ydtm en z ev child logs tab rv(proj1 M)Ev eq_refl ltac:(lia)Gap LogFit TabFit Logs Table Call)as(G & Frame)end.
assert(Keys:globals t=globals s)by(rewrite End;exact G).
assert(Keep:forall a,YzZ ev a ->a<>(ev+n2w 96)%w ->memory t a=memory s a)by(rewrite End;exact Frame).
assert(Cells:forall i,List.In i[8;16;232] ->Yj t ev i=Yj s ev i).
{ intros i I;apply Keep;[intros j J Eq|intro Eq];apply(f_equal w2n)in Eq;
destruct I as[<-|[<-|[<-|[]]]];try destruct J as[<-|[<-|[<-|[<-|[]]]]];rewrite !Yq in Eq by lia;lia. }
split.
- split;[unfold YD;now rewrite Keys|split;[now rewrite Keys|split;[exists empty;now rewrite Keys|]]].
exists base,sp,cap,fp,top;rewrite !Cells by(cbn;auto);rewrite Keys;tauto.
- destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(YQG s t _ _ _ _ _ _ _ _ _ _ _ _ Ix);try assumption.
+ intros;now rewrite Keys.
+ intros a Lo;apply Keep;[intros i I Eq|intro Eq];subst a;
try destruct I as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq in Lo by lia;lia.
Qed.
End QabK.

Module QTh.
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
Import QT QN QU QkY QpN QQ QG0 QD7 QaY Qa0 Qmq QoM Qex.
Import asm.
Import panLang.
Open Scope N_scope.

Import QJZ QmR QfX Qxv Qp0 QqF QtV QbP.

Import Qut Qb3 QqD QpK Qdn Qay QaH Qb6.
Import QaX Qat Qfb Qak QaF.
Import QaJ Qa7.
Import QiG.
Local Opaque evaluate.
Import QoZ.


Import Qhz.

Import QY QZ QhP Qaw QhD QhI QaP Qf2.
Import alignment.
Local Opaque Yi.

Import Qap.

Import QcW.
Import Qow Qce.
Import QB2 Qjq QnT QbU QpY QJ Qav.
Import Qcz.
Import Qac.
Import QOg QNK Qcf QdX Ql3 Qgf QaE QbF QdO.
Import QKc QUS QzF Q9w QTx Qoq Qh8 QiV Qa1 Qdi Qaa Qaf.
Import QuS Qep Qer QcE QeL Qd6 Qbr QaC Qbd Qm4 QCx.
Import QZ.
Import QT7 Qyl QwA Qqk Qab Qoj.
Import QbV QOU Qa2 Qbw Qah Qm5 QY.
Import QabK QAo QBk Q6d QJ8 QaL Qbjo QQ9 Qaag.
Definition Yfgp {F}(s:state 64 F)child:=
YHl(memory s)child 168 264 /\ YHl(memory s)child 176 272.
Definition Yeqw {F}(s:state 64 F) (child parent:word 64):=
w2n child+280<=w2n parent /\ exists logs tab,w2n logs+24<=w2n child /\w2n tab+88<=w2n child /\
holds(Ybeg child 88 logs 8)(memory s) /\holds(Ybeg child 136 tab 24)(memory s).
End QTh.

Module Qab0.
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
Import QT QN QU QkY QpN QQ QG0 QD7 QaY Qa0 Qmq QoM Qex.
Import asm.
Import panLang.
Open Scope N_scope.

Import QJZ QmR QfX Qxv Qp0 QqF QtV QbP.

Import Qut Qb3 QqD QpK Qdn Qay QaH Qb6.
Import QaX Qat Qfb Qak QaF.
Import QaJ Qa7.
Import QiG.
Local Opaque evaluate.
Import QoZ.


Import Qhz.

Import QY QZ QhP Qaw QhD QhI QaP Qf2.
Import alignment.
Local Opaque Yi.

Import Qap.

Import QcW.
Import Qow Qce.
Import QB2 Qjq QnT QbU QpY QJ Qav.
Import Qcz.
Import Qac.
Import QOg QNK Qcf QdX Ql3 Qgf QaE QbF QdO.
Import QKc QUS QzF Q9w QTx Qoq Qh8 QiV Qa1 Qdi Qaa Qaf.
Import QuS Qep Qer QcE QeL Qd6 Qbr QaC Qbd Qm4 QCx.
Import QQ9 QZ.
Import QT7 Qyl QwA Qqk Qab Qaag Qoj.
Import QbV QOU Qa2 Qbw Qah Qm5 QY Q6d.
Import Q9y Qbjo QaL Qnr QKb.
Import QWy QRe QabA QAo QTh.
Lemma YlFc {F}(s t:state 64 F)ev child bs pl rows n bo arr tx log builder msg fence first:
mapped s ->Ya s(strlit "child")child ->Yfgp s child ->
YxA s ev bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yht,s)=(None,t) ->
YxA t ev bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Ch(Ac & St)V Run;destruct(YaQ YI Yht s)as(k & W).
destruct(YcEz s t child k M Ch Ac St Run W)as(_ & Cells & Keys).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(Ycdq s t ev _ _ _ _ _ _ _ _ _ _ _ _ V);auto;intros;apply Cells.
Qed.
Lemma YiAT {F}(s t:state 64 F)ev child bs pl rows n bo arr tx log builder msg fence first:
mapped s ->YG ev ->YD s ev ->Ya s(strlit "child")child ->Yeqw s child ev ->
YxA s ev bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yc0,s)=(None,t) ->
YxA t ev bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M(FloorEv & Limit & _)Ev Ch(Gap & logs & tab & LogFit & TabFit & Logs & Table)V Run.
change(w2n ev+280<=2965299200)in Limit;assert(Small:2965299200<dimword 64)by(vm_compute;reflexivity).
destruct(YaQ YI Yc0 s)as(k & W).
destruct(YBG _ _ _ _ _ Run W)as(vs & body & ls & sh & rv & z & cost & Args & L & Call & Work & End & _).
cbn[extra.OPT_MMAP eval]in Args;rewrite Ch in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "incorporate_child_on_success")=Some([(strlit "child",One)],(Yh guestFn_incorporate_child_on_success,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(Ydtm en z ev child logs tab rv(proj1 M)Ev eq_refl ltac:(lia)Gap LogFit TabFit Logs Table Call)as(G & Frame)end.
assert(Keys:globals t=globals s)by(rewrite End;exact G).
assert(Keep:forall a,YzZ ev a ->a<>(ev+n2w 96)%w ->memory t a=memory s a)by(rewrite End;exact Frame).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(Ycdq s t ev _ _ _ _ _ _ _ _ _ _ _ _ V);try assumption.
- intros;now rewrite Keys.
- intros a Lo;apply Keep;[intros i I Eq|intro Eq];subst a;try destruct I as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq in Lo by lia;lia.
- intros i I;apply Keep;[intros j J Eq|intro Eq];apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[]]];try destruct J as[<-|[<-|[<-|[<-|[]]]]];rewrite !Yq in Eq by lia;lia.
Qed.
End Qab0.

Module Qdp0.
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
Import QT QN QU Qak QoZ QY QaF Qav Qap QaE Qam QaY QQ Qay QaH Qee Qbc QfZ Qkr Qah Qa2 Qfi QG9 QaP Qa0 QaJ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QdG QaX Q9c Qn9 Qk9 Qak QG9 Qat QcZ QsO.
Import QZ Q7k Qfe Qae Qad.
Import QcE QbfM Qyl Qnr Qbo.
Import alignment.
Import QbJm Qm4 Qgf Qhk QaG QdX Ql3 Qcf Qbq.
Import QQd QdL Qee QaL Qar.
Import QR5 QbNw Q6d QcJ.
Import Qmj QbSg QbW3 QJ QaC Qdr QT7.
Import QRe Qet QbQ QUq QahF QbSf Q7k.
Lemma YkQZ {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:
mapped s ->YG ev ->Yd0 s ev rec bs pl rows n bo arr tx log builder msg fence first ->
YxA s ev bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yn7,s)=(None,t) ->
(forall i,Ymm i ->Yj t ev i=Yj s ev i) /\(Yab s ev ->Yab t ev).
Proof.
intros M Fr(Stack & Ix)Valid Run;pose proof Stack as(Ev & Cur & (empty & Empty) & Pl).
pose proof Fr as(Low & Roof & _);change(w2n ev+280<=2965299200)in Roof.
assert(Off:forall i,Ymm i ->w2n(ev+n2w i)%w=w2n ev+i).
{ intros i[->|[->| ->]];apply Yq;change(dimword 64)with 18446744073709551616;lia. }
assert(Away:forall i,Ymm i ->forall j,List.In j[144;152;216] ->(ev+n2w i)%w<>(ev+n2w j)%w).
{ intros i[->|[->| ->]]j[<-|[<-|[<-|[]]]]E;apply WORD_EQ_ADD_LCANCEL in E;discriminate. }
lazymatch goal with |- ?goal=>assert(Enough:(FLOOKUP(globals t)(strlit "frame_mem_ptr")=FLOOKUP(globals s)(strlit "frame_mem_ptr") /\(forall i,Ymm i ->Yj t ev i=Yj s ev i)) ->goal)end.
{ intros(Key & Fields);exact(conj Fields(Yio s t ev Key Fields)). }
apply Enough;destruct(Yad9 s t M Run)as(len & Len & Limit).
assert(Fit:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Limit;change(dimword 64)with 18446744073709551616;lia).
destruct(decide(len=n2w 0))as[->|NZ].
- destruct(Yaiu s t ev empty(proj1 M)Len Ev Empty Run)as(Gl & Keep);split;[now rewrite Gl|intros i I;apply Keep;exact(Away i I)].
- destruct(Yj s ev 216)as[cap]eqn:Capacity.
pose proof(YQ0 s ev 216 cap M Fr Ev ltac:(cbn;auto)Capacity)as Cap.
destruct(N.lt_ge_cases(w2n cap)(w2n len))as[Grow|Within].
+ destruct Ix as(((hp & old & fresh & warm & Ptr & Al & Hi & _) & _) & _).
destruct(YacS s t ev hp len cap(proj1 M)Ev Ptr Hi Low ltac:(change(dimword 64)with 18446744073709551616;lia)Len Cap Grow Fit Run)as(Keys & Span & _ & _ & _ & Keep).
split;[rewrite Keys,FLOOKUP_UPDATE;reflexivity|].
intros i I;apply Keep;[right;rewrite(Off i I);change(w2n Yy)with scratchStart in Span;lia|exact(Away i I)].
+ destruct(YcES _ _ _ _ _ _ _ _ _ _ _ _ _ _ Valid len cap Len Capacity NZ Within)as(hp & old & fresh & warm & dst & cap' & Layout & Dst & Cap' & Bound & _).
rewrite Capacity in Cap';injection Cap' as <-;pose proof(proj1 Layout)as(_ & _ & Hi & _);change(w2n hp<=scratchStart)in Hi.
destruct(YaQ YI Yn7 s)as(k & W).
destruct(YczH s t ev dst cap len k(proj1 M)Ev Len Cap(YQ0 s ev 144 dst M Fr Ev ltac:(cbn;auto)Dst)NZ Within Fit ltac:(pose proof(w2n_lt hp);lia)Run W)as(_ & Keys & _ & Keep).
split;[apply Keys|intros i I;apply Keep;[right;rewrite(Off i I);lia|apply(Away i I);cbn;auto]].
Qed.
End Qdp0.

Module QYk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO Qkt QeO QbF QfF Qay QaH.
Import Qak QeN QiY QaV Qjt QjE QdS QY QZ.
Import QAC QGr QgR Qgb.
Import Q8F QoK QdN QdX Qap Qa7.
Import Qag QcZ Qbq QeL QbQ QjP QbA Qi6.
Import QwA Qqk QuS Q6d QBk QYE Qa0 Qm4 Qcf Qyl.
Import Qd6 Qet Qdp0 QabA QRe.
Lemma YgIJ {F}(s t:state 64 F)ev r:
mapped s ->YG ev ->YD s ev ->Yge s ev ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(Yh guestFn_stack_push,s)=(r,t) ->Yaf r ->
(forall i,Ymm i ->Yj t ev i=Yj s ev i) /\(Yab s ev ->Yab t ev).
Proof.
intros M Fr Ev Stack Width Run Flow.
destruct Stack as(base & sp & cap & fp & top & B & Sp & Cap & Size & Limit & Low & Gap & High & Bottom & Floor & Ordered & Top).
assert(Off:forall i,Ymm i ->w2n(ev+n2w i)%w=w2n ev+i).
{ intros i I;unfold Ymm in I;rewrite Yq by(pose proof(proj1(proj2 Fr))as EndFr;change(w2n ev+280<=2965299200)in EndFr;change(dimword 64)with 18446744073709551616;lia);reflexivity. }
assert(Free:forall i,Ymm i ->YaTn ev(ev+n2w i)%w).
{ intros i I j[<-|[<-|[<-|[]]]]E;unfold Ymm in I;apply Ydg in E;try reflexivity;try(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Key:FLOOKUP(globals t)(strlit "frame_mem_ptr")=FLOOKUP(globals s)(strlit "frame_mem_ptr")).
{ refine(YbD _ _(Ybw _ 6) (Yh guestFn_stack_push)_ s t _(proj1 M)Run);vm_compute;reflexivity. }
enough(Fields:forall i,Ymm i ->Yj t ev i=Yj s ev i)by exact(conj Fields(Yio s t ev Key Fields)).
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- intros i I;unfold Yj;destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
+ apply(YWG s t ev base cap sp rv M Fr Ev B Sp Cap Room(proj2 Limit)ltac:(pose proof(w2n_lt ev);lia)Width Run);[right;rewrite Off by exact I;lia|apply(Free i I);cbn;auto].
+ destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
* exact(proj1(YaBr s t ev sp cap fp top rv M Fr Ev Sp Cap High Bottom Floor Ordered ltac:(lia)ltac:(lia)Width Run)_ ltac:(rewrite Off by exact I;lia) (Free i I)).
* destruct(Yaap s t ev sp cap _ M Fr Ev Sp Cap Max Full Run)as([Bad|Bad] & _);discriminate Bad.
- change(tag=strlit "EvmErr")in Flow;subst tag;intros;destruct(YNP s t ev sp cap exn M Fr Ev Sp Cap Size(proj2 Limit)Run)as(_ & _ & Eq);unfold Yj;now rewrite(f_equal fst Eq:memory t=memory s).
Qed.
Lemma YeoT {F}(s t:state 64 F)args ev rec r:
mapped s ->YG ev ->Ya0 s ev rec ->
evaluate(discard "stack_push" args,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
(forall i,Ymm i ->Yj t ev i=Yj s ev i) /\(Yab s ev ->Yab t ev).
Proof.
intros M Fr(Ev & Cur & Empty & Stack)Run Flow;unfold discard in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;try solve[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate].
destruct(lookup_code _ _ _)as[[p[ls sh]]|]eqn:L in Run;try solve[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate].
destruct(clock s=?0)eqn:Clock in Run;try solve[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate].
assert(Enter:QJ.entry_call s(strlit "stack_push")args p ls sh)by(exists vs;split;[exact A|split;[exact L|now apply N.eqb_neq]]).
destruct(YB4 s args p ls sh(proj1 M)Enter)as(-> & Width).
rewrite fix_clock_evaluate in Run;set(en:=set_locals ls(dec_clock s))in *.
destruct(evaluate(Yh guestFn_stack_push,en))as[[res|]z]eqn:Body in Run;
[destruct res|];try solve[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate].
- destruct(negb _)in Run;[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate|injection Run as <- <-].
exact(YgIJ en z ev _ M Fr Ev Stack Width Body Logic.I).
- injection Run as <- <-;destruct Flow as[Bad|(exn & Eq)];[discriminate|injection Eq as -> ->].
exact(YgIJ en z ev _ M Fr Ev Stack Width Body eq_refl).
Qed.
Theorem Ygpe {F}(s t:state 64 F)p ev rec r bs pl rows n bo arr tx log builder msg fence first:
(p=Yy8 \/p=YtA) ->mapped s ->YG ev ->
Yd0 s ev rec bs pl rows n bo arr tx log builder msg fence first ->
YxA s ev bs pl rows n bo arr tx log builder msg fence first ->evaluate(p,s)=(r,t) ->
(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
(forall i,Ymm i ->Yj t ev i=Yj s ev i) /\(Yab s ev ->Yab t ev).
Proof.
intros Q M Fr I V E Flow;assert(Shape:p=Seq Yn7(Yyo p))by(destruct Q as[->| ->];reflexivity).
rewrite Shape in E at 1;destruct(YoZ Yn7(Yyo p)s t r ltac:(apply YlY;unfold YlJ;cbn[List.In];tauto) (proj1 M)E Flow)as(u & SetData & Push).
destruct(Yatn s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr I V SetData)as(Iu & Vu).
pose proof(YP _ _ _ _ SetData M)as Mu.
destruct(YkQZ s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr I V SetData)as(SetFields & SetBuffer).
enough(Pushed:(forall i,Ymm i ->Yj t ev i=Yj u ev i) /\(Yab u ev ->Yab t ev)).
{ destruct Pushed as(Fields & Pl);split;[intros i Off;rewrite(Fields i Off);apply SetFields;exact Off|auto]. }
destruct Q as[->| ->];[change(evaluate(discard "stack_push"[YWd 0],u)=(r,t))in Push|change(evaluate(discard "stack_push"[YWd 1],u)=(r,t))in Push];
eapply(YeoT u t _ ev rec r Mu Fr(proj1 Iu));eassumption.
Qed.
End QYk.

Module QiD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbF QY Qfc QdE Qre QaE Qcl QaQ QJ Qaf Qaa QiH Qbj Qa1 Qcy Qay QaH Qa5 Qb1 Qbq Qm3 QEw Qac QaB Qav Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qab Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import Parameters.
Import QGO Qoq QGs Qqe Qup Qr9 Qcf QaG.
Import QbE Qbj QaE Qa5 QAM Q5c Qer Qeg Qld QdN.
Section ActiveDriver.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qas.builder_region.
Variables msg fence first:word 64.
Definition YlD(s:state 64 F):Prop:=exists ev rec a b,
YG ev /\scratchStart<=w2n rec /\w2n rec+104<=w2n ev /\
Yg2 s ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Lemma Yqp(s t:state 64 F):Yl t=Yl s ->YlD s ->YlD t.
Proof.
intros Eq(ev & rec & a & b & Fr & Lo & Gap & L);exists ev,rec,a,b;
exact(conj Fr(conj Lo(conj Gap(Yix s t ev rec bs pl rows n bo arr tx log builder msg fence first a b Eq L)))).
Qed.
Lemma YhwR(s:state 64 F)child:YD s child ->YlD s ->YBQ s child.
Proof.
intros Active(ev & rec & a & b & Fr & Lo & Gap & Stack & Tables & (hp & Rows) & Links).
pose proof(proj1 Stack)as E;unfold YD in E,Active;rewrite Active in E;injection E as <-.
exists hp,a,b;split;[destruct Fr as(_ & Max & _);change(w2n child+280<=2965299200)in Max;change(dimword 64)with 18446744073709551616;lia|exact Rows].
Qed.
Definition YaSB(s:state 64 F)(op:word 8):Prop:=Ygi2 s op \/YvU YcE 3(w2w op)=true.


End ActiveDriver.
End QiD.

Module Qayr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbF QY Qfc QdE Qre QaE Qcl QaQ QJ Qaf Qaa QiH Qbj Qa1 Qcy Qay QaH Qa5 Qb1 Qbq Qm3 QEw Qac QaB Qav Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qab Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import Parameters.
Import Qoq Qqe Qup Qr9 Qcf QaG.
Import Qkl.
Import QbE QBE QoH QQl Qak.
Import QHo Q1F.
Import Q1O Qae.
Import QUB.
Import QiD Q5c Qeg QiH QGO QGs QdN.
Section Combined.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qas.builder_region.
Variables msg fence first:word 64.
Local Abbreviation W := (@YlD F bs pl rows n bo arr tx log builder msg fence first).
Definition Ydeo(x:state 64 F):=W x /\YE4 x.
Lemma YlJz(x y:state 64 F):Yl y=Yl x ->Ydeo x ->Ydeo y.
Proof.
intros E(A & B);exact(conj(Yqp bs pl rows n bo arr tx log builder msg fence first x y E A)
(YapT x y E B)).
Qed.


End Combined.
End Qayr.

Module Qpb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbF QY Qfc QdE Qre QaE Qcl QaQ QJ Qaf Qaa QiH Qbj Qa1 Qcy Qay QaH Qa5 Qb1 Qbq Qm3 QEw Qac QaB Qav Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qab Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import Parameters.
Import Qqe Qr9 Qcf QaG.
Import Qkl.
Import QbE QBE QoH QQl Qak.
Import QHo Q1F.
Import Q1O Qae.
Import QUB.
Import QiD Q5c Qeg QiH QGO QGs QdN.
Import Qayr QNK Qsr Qgf QayM Qoq Qup.
Section Joint.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qas.builder_region.
Variables msg fence first:word 64.
Local Abbreviation W := (@YlD F bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation WB := (@Ydeo F bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Ix := (fun x:state 64 F=>Yee x bs pl rows n bo arr tx log builder msg fence first).
Definition Yez(x:state 64 F):=Ix x /\WB x.
Lemma YoT(x y:state 64 F):Yl y=Yl x ->Yez x ->Yez y.
Proof.
intros E(I & B);split;[exact(YJR x y _ _ _ _ _ _ _ _ _ _ _ _ E I)|
exact(YlJz bs pl rows n bo arr tx log builder msg fence first x y E B)].
Qed.


End Joint.
End Qpb.

Module Qagi.
Import Qcq Qbb.
Import alignment.
Import QbI Qaz.
Import Qbn.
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
Import Qau QY QU Qat Qak Qdo Qc8.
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
Import Qe3 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk Qa4.
Import QFq Qb5 Qbm.
Import QCt QbC QbX.
Import Qe0.
Import QbA QnD Qcd QAu Qa9 QaA QaG Qad QZ Q9h.
Import QacW Qjc QV0 QyG Qbf Qaq.
Import QgW Qap.
Lemma Ye5l {F}(s:state 64 F)hp msg child other:
YawA s hp msg other ->YG child ->w2n hp<=w2n Yy ->
Y8(memory s)child 168=Y8(memory s)msg 152 ->Y8(memory s)child 176=Y8(memory s)msg 160 ->
exists a b,YeH s hp child a b.
Proof.
intros G Fr Limit A B;destruct(Yjtc s hp msg child other G A B)as(a & b & Pa & Pb & Wa & Wb & Ra & Rb & Apart).
destruct Fr as(Low & _);change(w2n Yy<=w2n child)in Low.
exists a,b;exact(conj Pa(conj Pb(conj Wa(conj Wb(conj Ra(conj Rb(conj Apart(conj(Y55 s hp a child(proj1 Ra)ltac:(lia))(Y55 s hp b child(proj1 Rb)ltac:(lia)))))))))).
Qed.
End Qagi.

Module Qjh.
Import Qcq Qbb.
Import alignment.
Import QbI Qaz.
Import Qbn.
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
Import Qau QY QU Qat Qak Qdo Qc8.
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
Import Qe3 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk Qa4.
Import QFq Qb5 Qbm.
Import QCt QbC QbX.
Import Qe0.
Import QbA QnD Qcd QAu Qa9 QaA QaG Qad QZ Q9h.
Import QacW Qjc QV0 QyG Qbf Qaq.
Import QgW Qap.
Import Qagi QbW Qcj QdN Qkl.
 
Definition YbW {F}(s:state 64 F)msg off:=
exists hp r,Yj s msg off=Word(Yv r) /\YaM s hp r.
Lemma YalK {F}(s:state 64 F)msg off hp r:
YbW s msg off ->Yj s msg off=Word(Yv r) ->
Ybb s hp r ->YCd s r.
Proof.
intros(top & a & WordA & Ready & Linked)WordR R.
rewrite WordR in WordA;injection WordA as E.
rewrite(Ya6 s hp top r a R Ready E);exact Linked.
Qed.
Lemma Ya1l {F}(s:state 64 F)ev bs pl rows n bo arr tx log builder msg fence first:
Yak s bs pl rows n bo arr tx log builder msg fence first ->
YG ev ->Ybf s ev msg ->
YbW s msg 152 ->YbW s msg 160 ->
Yjt s bs pl rows n bo arr tx log builder msg fence first ev.
Proof.
intros Tables Fr Links A B.
pose proof Tables as(hp & old & fresh & warm & H & _ & Limit & _ & _ & _ & _ & _ & _ & _ & _ & _ & W & Group & Unique & _).
assert(Access:YawA s hp msg(old++fresh)).
{ unfold message_access_rows in W.
inversion W as[|a0 a l0 m0 R0 W1];subst;inversion W1 as[|a1 b l1 m1 R1 W2];subst;inversion W2;subst.
exists a,b;split;[exact W|split].
- apply(YalK s msg 152 hp a A(proj2(proj1 R0))).
apply(proj1(proj1 Group a ltac:(apply in_or_app;right;cbn;auto))).
- split.
+ apply(YalK s msg 160 hp b B(proj2(proj1 R1))).
apply(proj1(proj1 Group b ltac:(apply in_or_app;right;cbn;auto))).
+ eexists;exact(conj Group Unique). }
destruct(Ye5l s hp msg ev _ Access Fr Limit(proj1 Links)(proj2 Links))as(a & b & Pair).
exists a,b;exact(conj Tables(conj(ex_intro _ hp Pair)Links)).
Qed.
End Qjh.
