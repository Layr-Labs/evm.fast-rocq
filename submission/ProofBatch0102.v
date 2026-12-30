From Candidate Require Import ProofBatch0054 ProofBatch0089 ProofBatch0096 ProofBatch0078 ProofBatch0080 ProofBatch0101 ProofBatch0100 ProofBatch0006 ProofBatch0000 ProofBatch0011 ProofBatch0002 ProofBatch0063 ProofBatch0055 ProofBatch0040 ProofBatch0047 ProofBatch0034 ProofBatch0007 ProofBatch0032 ProofBatch0039 ProofBatch0013 ProofBatch0075 ProofBatch0095 ProofBatch0024 ProofBatch0046 ProofBatch0012 ProofBatch0044 ProofBatch0056 ProofBatch0062 ProofBatch0057 ProofBatch0051 ProofBatch0068 ProofBatch0072 ProofBatch0088 ProofBatch0058 ProofBatch0073 ProofBatch0071 ProofBatch0042 ProofBatch0025 ProofBatch0059 ProofBatch0019 ProofBatch0014 ProofBatch0023 ProofBatch0074 ProofBatch0077 ProofBatch0003 ProofBatch0097 ProofBatch0094 ProofBatch0083 ProofBatch0021 ProofBatch0076 ProofBatch0087 ProofBatch0043 ProofBatch0026 ProofBatch0091 ProofBatch0010 ProofBatch0036 ProofBatch0035 ProofBatch0090 ProofBatch0067 ProofBatch0081 ProofBatch0092 ProofBatch0082 ProofBatch0022 ProofBatch0085 ProofBatch0086 ProofBatch0004 ProofBatch0084 ProofBatch0070 ProofBatch0018 ProofBatch0066 ProofBatch0045 ProofBatch0099 ProofBatch0064 ProofBatch0065 ProofBatch0098 ProofBatch0049 ProofBatch0001 ProofBatch0093 ProofBatch0060 ProofBatch0069 ProofBatch0009 ProofBatch0079 ProofBatch0028 ProofBatch0053 ProofBatch0038 ProofBatch0041.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.pancake Require panLang.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list.
From Stdlib.Sorting Require Permutation.
From Stdlib Require List.
Module Qbj1.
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
Import QaA QbMi QbZ9 Qp6 Qwc Qb8V Qb6 Qbia Qbfe QbN0 Qar QY QT QdI QZ QaD Qd6 QQ Qa6 QN Qaq Qaz Qbv Qae Qbff Qbj0.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Theorem YgsB {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address ret:let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@Yg8 F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in
mapped s ->G s ->Live s ->w2n pl+64<=w2n bs ->w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->Yak bs tx ->w2n(YE bs)+64<=w2n log ->FLOOKUP(globals s)sk_key=Some(ValWord(YE bs)) ->evaluate(Yi guestFn_sk_make,s)=(Some(panSem.Return ret),t) ->YQf head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s t/\
Yj t tx 32=Yj s tx 32/\YEF s t bs tx msg fence first.
Proof.
intros G Live M Gs(prior& (rn&L&Facts) &Pf)PL After Bo Arr Floor(Lo&Hi)Gap Key Run.
pose proof Facts as(_&_&_&_&R&_).
pose proof R as(hp&old&fresh&warm&Lay).
pose proof Lay as(H&Al&Lim&_&TF&FM&Top&Fit&_&_&_&_&_&Gr&_).
pose proof(w2n_lt hp)as Dim.
destruct(Yjw s t(YE bs)ret(proj1 M)Key ltac:(lia)Run)as(Gl&W).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
set(builder:=BuilderKeyBuffer buf).
pose proof(YX0 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s t M Gs PL Lo Gap ltac:(lia)Bo Arr Floor Gl D B W)as Gt.
destruct(YDw s t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)L Lo Gap After Gl D B W(ex_intro _ prior(conj(ex_intro _ rn Facts)Pf)))as(next& (count&Post) &Bound).
assert(T:Yo t hp)by(unfold Yo;rewrite Gl;exact H).
assert(Keep:forall a,Yh8 bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).
{ intros a[C|[C|[C|(r&b&len&I&S&C)]]];apply W;unfold YB in C;try lia.
assert(O:YS bs pl rows n bo arr tx log builder fence first(YE bs)64)by(left;left;right;right;right;left;left;left;split;reflexivity).
pose proof(proj2(proj1 Gr r I)_ _ _ _ O S)as Away;unfold YV in Away;lia. }
split;[|split].
2: { unfold Yj;apply W;rewrite Yq by lia;lia. }
2: { intros owns Rt b len O Lb a C;apply W;unfold YB in C;lia. }
refine(conj Gt(conj _(conj _(conj _(conj _ _))))).
- exists next;split;[exists count,L;exact Post|exact Bound].
- apply YLs;split;[intros a HiA;apply W;lia|].
split;[intros;now rewrite Gl|split;[exact D|now rewrite Gl]].
- exact(YZM s t bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm Lay
T Al(conj(N.le_refl _)Lim)ltac:(now rewrite Gl)ltac:(now rewrite Gl)D B Keep).
- exact(YgVF s t bs pl rows n bo arr tx log builder msg fence first Lo Hi Gl D B W R).
- intros Reads;split.
+refine(Yf3L s t bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm Lay T(N.le_refl _)D B Reads _).
intros a C;apply Keep;destruct C as[C|[C|[C|(r&b&len&I&_&Seg&Cell)]]];[now left|right;now left|right;right;now left|].
right;right;right;exists r,b,len;auto.
+intros i I;unfold Yj;apply W;destruct I as[->| ->];rewrite Yq by lia;lia.
Qed.
End Qbj1.
Module Qbj2.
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
Import QY Qp6 QbiQ Qwc QbiR Qbia Qbfe QT QU Qan Qap Qm5 QaD Qcd QQ Qa6 Qai QJ Qaa QN QG QdX Qbib Qbis QIx Qb6 Qbit Qbiw Qbiy Qbiz Qbix Qaz Qbv Qah Qab Qbj1 Qeb Qbff.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation clear:= (Yi guestFn_destroy_storage).
Theorem YgsC input ctxt s0 k head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@Yg8 HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in
let Step:=YQf head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address in
let Write:=fun x y=>Step x y/\Yj y tx 32=Yj x tx 32/\YEF x y bs tx msg fence first in
mapped s ->reached QG.entry_call start clear s ->G s ->Live s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->Yak bs tx ->evaluate(clear,s)=(Some(panSem.Return ret),t) ->
(forall x y,mapped x ->G x ->Live x ->Ya x(strlit "k")(YE bs) ->evaluate(YdZ 24 "k",x)=(None,y) ->Write x y) ->
(forall x y v tab key,reached QG.entry_call start(Yi guestFn_jdel)x ->mapped x ->G x ->Live x ->Yj x tx 32=Word tab ->Ya x(strlit "t")tab ->Ya x(strlit "key")key ->evaluate(Yi guestFn_jdel,x)=(Some(panSem.Return v),y) ->Write x y) ->Step s t/\YEF s t bs tx msg fence first.
Proof.
intros D start G Live Step Write M Site Gs Ls PL Before After Output Array Floor Order Body Mark Delete.
pose proof(proj1(proj1 Gs))as(_&_&_&_&_&_&_&BT&_&_&_&_&Bs&Ts&_).
pose proof Ls as(_& (_&_&_&_& (_&_&_&_&_&_& (_&_&_&_&_&_&J&_) &_) &_) &_).
destruct(Ygs8 input ctxt s0 k s clear s bs tx log D Site(reached_root _ _)Bs Ts J BT)as(Key&Gap).
set(P:=fun x:state 64 HostMemory=>forall y:state 64 HostMemory,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->Write s y).
assert(Join:forall x y,Write s x ->Write x y ->Write s y).
{ intros x y(A&I&Wx)(B&K&Wy);exact(conj(Ygra head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s x y A B)(conj(eq_trans K I)(Ygkd s x y bs tx msg fence first(proj1(proj2(proj2(proj2 A))))Wx Wy))). }
assert(Lift:forall x,mapped x ->Write s x ->P x).
{ intros x Mx W y E Dom B;pose proof W as((Gx&Lx&_) &_).
apply(Join x y W);split.
- exact(Ygrf head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address PL Before After Output Array Floor x y Mx Gx Lx E Dom B).
- split;[exact(f_equal(fun m=>m(tx+n2w 32)%w)(f_equal fst E))|].
intros owns Rt b len O L a C;now rewrite(f_equal fst E:memory y=memory x). }
assert(Pt:P t).
{ refine(clear_rule s t bs tx ret P M Order Key Ts _ _ _ _ Body _).
- intros x y E Dom B Px z E' D' B';exact(Px z(eq_trans E' E)(eq_trans D' Dom)(eq_trans B' B)).
- intros x y v Hit Mx Px K Run;pose proof(Px x eq_refl eq_refl eq_refl)as W;pose proof W as((Gx&Lx&_) &_).
exact(Lift y(YQ _ _ _ _ Run Mx)(Join x y W(YgsB head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address v Mx Gx Lx PL After Output Array Floor Order Gap K Run))).
- intros x y Mx Px K Run;pose proof(Px x eq_refl eq_refl eq_refl)as W;pose proof W as((Gx&Lx&_) &_).
exact(Lift y(YQ _ _ _ _ Run Mx)(Join x y W(Mark x y Mx Gx Lx K Run))).
- intros x y v tab key Hit Mx Px Sl T K Run;pose proof(Px x eq_refl eq_refl eq_refl)as W;pose proof W as((Gx&Lx&_) &Eq&_).
exact(Lift y(YQ _ _ _ _ Run Mx)(Join x y W(Delete x y v tab key(Yn _ _ _ _ _ _ Site Hit)Mx Gx Lx(eq_trans Eq Sl)T K Run))).
- exact(Lift s M(conj(YgrZ head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s s eq_refl Gs Ls)(conj eq_refl(fun _ _ _ _ _ _ _ _=>eq_refl)))). }
destruct(Pt t eq_refl eq_refl eq_refl)as(S&_&W);exact(conj S W).
Qed.
End Qbj2.
Module Qbj3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QaQ Qae QaH Qaq QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaW.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qaq.
Local Abbreviation getcode:=(Yi guestFn_get_code).
Import Qaz Qas Qbq Qcp QaA.
Import Qr1 QjS Qb9 QeQ Qbd Qa9 QeI Qd6 Qaq Qlx Qb8V Qbh QaI Qcj QaxY.
Definition YgsD {F}(s:state 64 F)tx(old warm:list table_instance)r:=List.In r old \/List.In r warm \/exists i,List.In i[8;40] /\Yj s tx i=Word(Yx r).
Definition YgsE {F}(s:state 64 F)bs tx msg old fresh warm a:=YB bs 80 a \/YB tx 72 a \/YB msg 176 a \/exists r b len,List.In r((old++fresh)++warm) /\YgsD s tx old warm r/\YZ r b len/\YB b len a.
Lemma YgsF {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm(blk:bool)spec item:Ygq s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->List.In spec(if blk then block_rows++[YaF]else tx_rows) ->
(blk=false ->List.In(record_offset spec)[8;40]) ->let base:=if blk then bs else tx in
record_offset spec+8<=(if blk then 80 else 72) ->Yan s base(record_offset spec)(Yx item) ->YaP s hp item ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,YgsE s bs tx msg old fresh warm a ->memory t a=memory s a) ->Yan t base(record_offset spec)(Yx item) /\YaP t stop item.
Proof.
intros(H&Al&Lim&BT&Th&Fm&Msg&Top&BG&TG&Block&Tx&Warm&Group&ND&Bounds)Member Safe base Off Slot R Grow Dom Byte Keep.
pose proof Group as Gr.
assert(Rep:List.Forall2(YaR s base)(if blk then block_rows++[YaF]else tx_rows)(if blk then old else fresh))by(destruct blk;assumption).
destruct(Ybn s base _ _ spec Rep Member)as(pre&q&post&ListEq&Sq&_).
assert(Icold:List.In q(old++fresh))by(apply in_or_app;destruct blk;[left|right];rewrite ListEq;apply in_elt).
assert(I:List.In q((old++fresh)++warm))by(apply in_or_app;auto).
destruct(proj1 Gr q I)as(Ready&Apart).
assert(E:item=q)by(apply(Ya8 s hp hp item q(proj1 R)Ready);pose proof(proj2 Slot);pose proof(proj2 Sq);congruence).
subst item.
split.
- destruct Slot as(D&Cell);split;[now rewrite Dom|unfold Yj in*;rewrite Keep;[exact Cell|]].
unfold base;destruct blk;[left|right;left];unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- apply(YqF t hp stop q Grow);apply(Yeq s t hp q R Dom Byte).
intros b len a Seg Word;apply Keep;right;right;right;exists q,b,len.
split;[exact I|split;[|auto]].
destruct blk.
+left;rewrite ListEq;apply in_elt.
+right;right;exists(record_offset spec);exact(conj(Safe eq_refl)(proj2 Slot)).
Qed.
Theorem YgsG {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm:Ygq s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->Yo s hp ->Yo t stop ->w2n hp<=w2n stop ->YfR s tx(YE bs) ->YbZ s bs tx ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,YgsE s bs tx msg old fresh warm a ->memory t a=memory s a) ->YfR t tx(YE bs) /\YbZ t bs tx.
Proof.
intros G H P Grow(hc&c&Hc&Sc&Rc&Wc&Floor)((ha&a&Ha&Sa&Ra&Wa) &hb&b&Hb&Sb&Rb&Wb)Dom Byte Keep.
unfold Yo in Hc,Ha,Hb;rewrite H in Hc,Ha,Hb;injection Hc as<-;injection Ha as<-;injection Hb as<-.
assert(Cin:List.In(Build_record_table 40 52 56 8)tx_rows)by(cbn[tx_rows List.In];tauto).
assert(Bin:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(YgsF s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm false _ c G Cin ltac:(intros;cbn;tauto)ltac:(change(40+8<=72);lia)Sc Rc Grow Dom Byte Keep)as(Cs&Cr).
destruct(YgsF s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm false(Build_record_table 8 20 24 32)a G(or_introl eq_refl)ltac:(intros;cbn;tauto)ltac:(change(8+8<=72);lia)Sa Ra Grow Dom Byte Keep)as(As&Ar).
destruct(YgsF s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm true _ b G Bin ltac:(discriminate)ltac:(change(72+8<=80);lia)Sb Rb Grow Dom Byte Keep)as(Bs&Br).
split;[exists stop,c;exact(conj P(conj Cs(conj Cr(conj Wc Floor))))|split;[exists stop,a;exact(conj P(conj As(conj Ar Wa)))|exists stop,b;exact(conj P(conj Bs(conj Br Wb)))]].
Qed.
Lemma YgsH {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm off:Ygq s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->Yo t stop ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->List.In off[152;160] ->YjQ s msg off ->
(forall a,YgsE s bs tx msg old fresh warm a ->memory t a=memory s a) ->YjQ t msg off.
Proof.
intros Lay Pt Grow D B Off L Keep.
pose proof Lay as(H&_&_&_&_&_&MF&FH&_&_&_&_&W&Gr&_).
apply(Yedv s t msg off 176 hp stop L H Pt Grow D B);[destruct Off as[<-|[<-|[]]];lia|pose proof(w2n_lt hp);lia|intros a C;apply Keep;right;right;now left|].
intros r b len a S Tr Seg C.
assert(I:List.In r warm).
{ assert(Find:exists spec,List.In spec message_access_rows/\record_offset spec=off).
{ destruct Off as[<-|[<-|[]]];[exists(List.hd YaF message_access_rows)|exists(List.hd YaF(List.tl message_access_rows))];split;[left| |right;left|];reflexivity. }
destruct Find as(spec&In&E).
destruct(Ybn s msg _ _ spec W In)as(pre&q&post&Eq& (_&Sq) &_).
assert(Iq:List.In q warm)by(rewrite Eq;apply in_elt).
rewrite E in Sq.
assert(r=q)by(apply(Ya8 s hp hp r q(proj1 Tr)(proj1(proj1 Gr q(in_or_app _ _ _(or_intror Iq)))));congruence).
now subst r. }
apply Keep;right;right;right;exists r,b,len;split;[apply in_or_app;now right|split;[right;now left|auto]].
Qed.
Theorem YgsI {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm:Ygq s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->Yo t stop ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->YJ9 s bs tx msg ->
(forall a,YgsE s bs tx msg old fresh warm a ->memory t a=memory s a) ->YJ9 t bs tx msg.
Proof.
intros Lay P Grow D B(Cache&Idx&Aa&Ak)K.
destruct(YgsG s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm Lay(proj1 Lay)P Grow Cache Idx D B K)as(C&I).
split;[exact C|split;[exact I|split]].
- exact(YgsH s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm 152 Lay P Grow D B(or_introl eq_refl)Aa K).
- exact(YgsH s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm 160 Lay P Grow D B(or_intror(or_introl eq_refl))Ak K).
Qed.
Lemma YgsJ {F}(s:state 64 F)tx fs spec dst i:List.Forall2(YaR s tx)tx_rows fs ->List.NoDup(map Yx fs) ->List.In spec tx_rows ->~List.In(record_offset spec)[8;40] ->Yj s tx(record_offset spec)=Word dst ->List.In i[8;40] ->Yj s tx i<>Word dst.
Proof.
intros Bind ND Member Mut Slot Off Same.
assert(Peer:exists peer,List.In peer tx_rows/\ record_offset peer=i).
{ destruct Off as[<-|[<-|[]]];first[exists(Build_record_table 8 20 24 32);split;[cbn;tauto|reflexivity]
|exists(Build_record_table 24 52 56 32);split;[cbn;tauto|reflexivity]
|exists(Build_record_table 40 52 56 8);split;[cbn;tauto|reflexivity]
|exists(Build_record_table 56 20 24 8);split;[cbn;tauto|reflexivity]]. }
destruct Peer as(peer&InP&Eq).
destruct(List.In_nth_error _ _ Member)as(j&J);destruct(List.In_nth_error _ _ InP)as(k&K).
destruct(YDQ _ _ _ j spec Bind J)as(u&U& (_&Su) &_).
destruct(YDQ _ _ _ k peer Bind K)as(v&V& (_&Sv) &_).
rewrite Eq in Sv;rewrite Same in Sv;rewrite Slot in Su.
assert(j=k).
{ apply(proj1(List.NoDup_nth_error _)ND);[apply List.nth_error_Some;rewrite List.nth_error_map,U;discriminate|].
rewrite !List.nth_error_map,U,V;cbn;congruence. }
subst k;rewrite J in K;injection K as<-;apply Mut;now rewrite Eq.
Qed.
Definition YgsK {F}(s:state 64 F)bs pl rows n bo arr tx log builder fence first old fresh warm b len:=YS bs pl rows n bo arr tx log builder fence first b len \/exists q,List.In q((old++fresh)++warm) /\YgsD s tx old warm q/\YZ q b len.
Lemma YgsL {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm tab:Ygq s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->Yj s tx 24=Word tab ->exists r,Yx r=tab/\Ybd s hp r/\
Yaw(YgsK s bs pl rows n bo arr tx log builder fence first old fresh warm)r.
Proof.
intros Lay Slot.
set(spec:=Build_record_table 24 52 56 32).
assert(Tin:List.In spec tx_rows)by(right;right;left;reflexivity).
assert(Mut:~List.In(record_offset spec)[8;40])by(cbn;intuition discriminate).
change(Yj s tx(record_offset spec)=Word tab)in Slot.
pose proof Lay as(_&_&_&_&_&_&_&_&_&_&_&Tx&_&Gr&ND&_).
destruct(Ybn s tx _ _ spec Tx Tin)as(pre&item&post&Fresh& ((_&Sl) &_)).
rewrite Slot in Sl;injection Sl as ->.
assert(I:List.In item((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Fresh;apply in_elt).
exists item;split;[reflexivity|split;[exact(proj1(proj1 Gr item I))|]].
intros b len c k[Own|(q&J&Peer&Seg)]Hit;[exact(proj2(proj1 Gr item I)b len c k Own Hit)|].
refine(proj2 Gr item q I J _ b len c k Seg Hit).
pose proof ND as Nd;rewrite map_app in Nd;apply NoDup_app_remove_r in Nd;rewrite map_app in Nd;apply NoDup_app_remove_l in Nd.
assert(Ne:List.In q(old++pre++post++warm) ->Yx item<>Yx q).
{ assert(L:(old++fresh)++warm=(old++pre)++item::(post++warm))by(rewrite Fresh;repeat rewrite<-app_assoc;reflexivity).
rewrite L,map_app in ND;cbn[map]in ND.
intros In E;apply(List.NoDup_remove_2(map Yx(old++pre))(map Yx(post++warm))(Yx item)ND).
rewrite<-map_app,E;apply in_map;rewrite<-app_assoc;exact In. }
destruct Peer as[O|[W|(i&Off&Same)]].
+apply Ne;apply in_or_app;now left.
+apply Ne;repeat(apply in_or_app;right);exact W.
+intros SameAddr;apply(YgsJ s tx fresh spec(Yx item)i Tx Nd Tin Mut Slot Off);now rewrite SameAddr.
Qed.
Lemma YgsM {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm a:Ygq s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->YgsE s bs tx msg old fresh warm a ->exists b len,YgsK s bs pl rows n bo arr tx log builder fence first old fresh warm b len/\
88<=w2n b/\24<=len/\w2n b+len<=w2n hp/\YB b len a.
Proof.
intros Lay D;pose proof Lay as(_&_&_&_&_&FM&MF&_&_&_&_&_&_&Gr&_&Bounds).
destruct D as[B|[T|[M|(q&b&len&J&Peer&Seg&C)]]].
- assert(O:YS bs pl rows n bo arr tx log builder fence first bs 80)by(left;left;left;auto).
exists bs,80;destruct(Bounds _ _ O)as(L&K&U);exact(conj(or_introl O)(conj L(conj K(conj U B)))).
- assert(O:YS bs pl rows n bo arr tx log builder fence first tx 72)by(left;right;auto).
exists tx,72;destruct(Bounds _ _ O)as(L&K&U);exact(conj(or_introl O)(conj L(conj K(conj U T)))).
- assert(O:YS bs pl rows n bo arr tx log builder fence first fence(w2n first-w2n fence))by(right;auto).
exists fence,(w2n first-w2n fence);destruct(Bounds _ _ O)as(L&K&U).
refine(conj(or_introl O)(conj L(conj K(conj U _))));unfold YB in*;lia.
- pose proof(proj1(proj1 Gr q J))as(L&W&Wide&Rep).
destruct(Ycw s hp _ _ _ _ Rep L Wide b len Seg)as(Lb&Ln&Eb).
exists b,len;split;[right;exists q;auto|exact(conj Lb(conj Ln(conj Eb C)))].
Qed.
End Qbj3.
Module Qbj4.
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
Import QaA QbMi QbZ9 Qp6 Qwc Qb8V Qb6 Qbia Qbfe QbN0 Qar QY QT QdI QZ QaD Qd6 QQ Qa6 QN Qaq Qaz Qbv Qae Qbj3 QbNI QbgW QbZB QU QJ Qab QXo Qeb Qqz Qr8 Qac QaQ QzI QyJ Qas QnQ Qbq QaW Qbff Qbj0.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Theorem clear_mark {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address:let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@Yg8 F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in
mapped s ->G s ->Live s ->w2n log+YJ<=w2n tx ->Yak bs tx ->Ya s(strlit "k")(YE bs) ->evaluate(YdZ 24 "k",s)=(None,t) ->YQf head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s t/\
Yj t tx 32=Yj s tx 32/\YEF s t bs tx msg fence first.
Proof.
intros G Live M Gs(prior& (rn&L&Facts) &Pf)After Order K Run.
pose proof Facts as(_&_&_&_&R&_).
pose proof R as(hp&old&fresh&warm&Lay).
pose proof Lay as(H&Al&Lim&_&TF&FM&Top&Fit&_&Ts&_&Tx&_).
set(builder:=BuilderKeyBuffer buf).
assert(Rows:Ybw s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)L)by(exists prior;split;[exists rn;exact Facts|exact Pf]).
destruct(Yfym head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first(n2w 0)address(w2n packet+96)L
M After Order Gs Rows K Run)as(Gt&next& (count&Post) &Bound).
pose proof(YgnK head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first(n2w 0)address(w2n packet+96)L
M After Order Gs Rows K Run)as Res.
set(spec:=Build_record_table 24 52 56 32).
assert(Member:List.In spec tx_rows)by(right;right;left;reflexivity).
destruct(Ybn s tx _ _ spec Tx Member)as(pre&item&post&Parts& (Slot&_)).
set(key:=YE bs).
destruct(Ylk s t 24 "k" tx(Yx item)key(proj1 M)Ts Slot K Run)as(en&fin&ret&T&Key&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Hen:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact H).
destruct(YgsL s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm _ Lay(proj2 Slot))as(r&Addr&Ready&Apart).
rewrite<-Addr in T.
pose proof(YBu s en hp r Entry Ready)as Re.
destruct(YoX en fin hp ret Me Hen Al Lim Body)as(Keys&top&P&_&Grow).
assert(Ptr:Yo t top)by(change(Yo(Yl t)top);rewrite Exit;exact P).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(Keep:forall a,YgsE s bs tx msg old fresh warm a ->memory t a=memory s a).
{ intros a A.
destruct(YgsM s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm a Lay A)as(b&len&Rg&Low&Sz&End&C).
change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry.
apply(YHg en fin hp r key(n2w 1)ret a Re Hen Lim Me T Key V Body).
exists b,len;exact(conj Low(conj Sz(conj End(conj(proj1(Yfk _ r)Apart b len Rg)C)))). }
pose proof(w2n_lt hp)as Dim.
split;[|split].
2: { unfold Yj;apply Keep;right;left;unfold YB;rewrite Yq by lia;lia. }
2: { refine(YgsA s t bs tx msg fence first hp spec r H Member _ Ready _).
- rewrite Addr;exact(proj2 Slot).
- intros b len Lo Sz Roof Lb Clear a C.
change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry.
apply(YHg en fin hp r key(n2w 1)ret a Re Hen Lim Me T Key V Body).
exists b,len;split;[exact Lo|split;[exact Sz|split;[exact Roof|split;[|exact C]]]].
apply(proj1(Yfk(fun b' len'=>b'=b/\len'=len)r));[|auto].
intros b' len' c k[-> ->];exact(Clear c k). }
refine(conj Gt(conj _(conj _(conj Res(conj _ _))))).
- exists next;split;[exists count,L;exact Post|exact Bound].
- apply YLs;refine(YoD s en t(YmE s en Entry)(YoD en fin t _(YmE fin t Exit))).
split;[exact(YLl en fin hp r key(n2w 1)ret Re Hen Lim Me T Key V Body)|].
split;[intros k I;apply Keys;cbn[Yw1 map List.In];cbn[List.In]in I;tauto|].
split;[exact(proj1(evaluate_invariants _ _ _ _ Body))|].
intros low(h&Ph&Rg);unfold Yo in Hen;rewrite Hen in Ph;injection Ph as<-.
exists top;split;[exact P|lia].
- split;[unfold Yj;apply Keep;right;right;left;unfold YB;rewrite Yq by lia;lia|].
intro Links;exact(proj2(proj2(YgVH s t bs pl rows n bo arr tx log builder msg fence first key R(proj2(proj1(proj2 Gs)))Links(proj2 Order)M K Run))).
- intros Reads;split.
+exact(YgsI s t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm Lay Ptr(proj1 Grow)D B Reads Keep).
+intros i I;unfold Yj;apply Keep;right;right;left;unfold YB;destruct I as[->| ->];rewrite Yq by lia;lia.
Qed.
End Qbj4.
Module Qbj5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import QbMs QbMt QzE QIS QxL Qb0L QaI Qb97 QzO Qxm QJ Qaf QT QN Qcp QeQ Qa3 Qaq Qas QaxZ QQ QY QU QQw Qao SiteTracker Qae QaD QkZ QaxH QaxL Qsq QCX.
Import QvR QQe Qab QZ Qbf QgU.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Lemma YgsN {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp r:mapped s ->Yao s bs pl rows n bo arr tx log builder msg fence first ->Yo s hp ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Ya s(strlit "t")(Yx r) ->YaP s hp r ->w2n log+YJ<=w2n(Yx r) ->YAz(Yi guestFn_jdel)s log.
Proof.
intros M R H J Cap Before After T Tr Floor;split;intros en At.
- pose proof(proj1(Yfy3 true false s en(proj1 M)At))as Impossible;discriminate Impossible.
- destruct(Yfy3 true true s en(proj1 M)At)as(_&site&y&args&ls&rt&L&Call&Enter& ->).
destruct(YeXR s y bs pl rows n bo arr tx log builder msg fence first(Yx r)hp site args M R H Before After J Cap T L Call)as(_&Ty&Frame&My).
destruct(targ(QbMs.journal_body true)s site y(Yfxz true)args(proj2 journal_targs)L Call)as(rest& ->).
pose proof(YeVw y(Yfxz true)(strlit "t")rest _ ls rt ltac:(cbn;tauto)(proj1 My)Enter)as Tc.
exists hp,r;split;[|split;[unfold Ya in*;rewrite Tc;exact Ty|exact Floor]].
apply(YhF y(set_locals ls(dec_clock y))hp r eq_refl eq_refl eq_refl).
apply(Yeq s y hp r Tr(YbD _ _ _ _(Yac _ _ _ _ L))
(QQw.reached_byte_order _ _ _ _(Yac _ _ _ _ L))).
intros b len a Seg W;pose proof(YB0 s hp r b len Tr Seg)as(_&_&End).
pose proof(YIQ s hp log r Tr Floor _ _ b len(conj eq_refl eq_refl)Seg)as Gap.
unfold YV in Gap;unfold YB in W;apply Frame;lia.
Qed.
Lemma YgsO {F}(s:state 64 F)addr bs pl rows n bo arr tx floor log kbuf address builder msg fence first:mapped s ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n tx+72<=w2n address ->Ya s(strlit "t")address ->Ya s(strlit "key")addr ->YrV s bs pl rows n bo arr tx floor log kbuf address builder msg fence first ->Yf5N tx log kbuf address s.
Proof.
intros M Before After High T K(_&_&_&_&_& (h&old&past&_&_&Id&D0&_) &_&Tables&_).
exists addr;split;[exact T|split;[exact K|]].
intros hp r prior D;pose proof D as(_&Slot&_&_&H&_&J&Cap& (Tr&Floor&_) &_).
pose proof(proj2(proj1(proj2 D0)))as OldWord;rewrite(proj2 Slot)in OldWord;injection OldWord as E.
assert(Ar:Yx r=address)by congruence.
split;[now rewrite Ar|].
eapply(YgsN s bs pl rows n bo arr tx log builder msg fence first hp r);try eassumption.
now rewrite Ar.
Qed.
End Qbj5.
Module Qbj6.
Import lemmas.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaA QY QT Qag QU Qbj5 QbF Qcq QQf QOK Qb0K Qb0L Qb0G QLX Qsq QazR Qxq Qcm QaD Qb06 QEX QDL Qo0 QQ Qab Qbs QJ Qb9 Qkt QiN QajH Ql5 Qbh QN Qaq Qas QzO Qae QeQ Qcp Qad.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Theorem YgsP {F} root(start s t:state 64 F)addr ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo:let P:=fun x:state 64 F=>YjM x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo in
mapped start ->88<=w2n tx ->88<=w2n log ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->reached root start(Yi guestFn_jdel)s ->evaluate(Yi guestFn_jdel,s)=(Some(panSem.Return ret),t) ->Ya s(strlit "t")address ->Ya s(strlit "key")addr ->P s ->w2n tx+72<=w2n address ->P t.
Proof.
intros P Ms Tx Low Before After At Run T K Live High.
pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(YgsO s addr bs pl rows n bo arr tx floor log kbuf address builder msg fence first
M Before After High T K(YetM s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo Live))as(_&_&_&Ext).
destruct Live as(prior& (rn&L&N&Cap&D&Tg&R&O&E&Cv) &Floor).
pose proof R as(hp&old&fresh&warm&Lay).
pose proof Lay as(H&Al&Lim&BsTx&TxF&FM&MF&FH&_&_&_&_&_&_&_&Bnd).
destruct(E hp old fresh warm Lay)as(Gr&Ne).
destruct D as(h0&outer&rws&Reg&Grow&Id&Dir&Ptr&Keys&Inner).
pose proof Dir as(Ts&Slot&_&_&H0&_&Jl&Jc&Sd&_).
pose proof(Yc3 s hp h0 H H0)as ->.
destruct(Ext hp outer rws Dir)as(TxO&Ord).
pose proof Sd as(TrO&LogO&_).
set(owns:=YS bs pl rows n bo arr tx log builder fence first)in*.
set(items:=(old++fresh)++warm)in*.
set(G:=L++items)in*.
assert(Io:List.In outer items)by exact(Yedm s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm 32 outer Lay
ltac:(cbn;tauto)(proj2 Slot)(proj1 TrO)).
assert(IoG:List.In outer G)by(apply in_or_app;right;exact Io).
assert(Fit1:w2n rn+1<dimword 64)by(change YbH with 524288 in Cap;change(dimword 64)with 18446744073709551616;lia).
assert(Tout:Ya s(strlit "t")(Yx outer))by(rewrite Id;exact T).
assert(TgO:YsE s log(w2n rn)(Ywg s tx(Yx outer)rws)).
{ rewrite Id;apply(YedW s tx log address prior rws);[intros p0 Rp;apply Reg;exact Rp|exact Tg]. }
destruct(YedD s t bs pl rows n bo arr tx log builder msg fence first hp outer rws kbuf addr ret rn
R Before After TxO M Tout K Dir N Cap TgO Ptr Keys Inner Low Ord Run)as(top&c&Ht&Le&Nt&Capt&_&Dir' &Tgt&Ptrt&Keyst&Innert).
set(Region:=fun b len=>(b=bs/\len=80) \/(b=tx/\len=72) \/(b=fence/\len=w2n first-w2n fence) \/exists q,List.In q G/\Yx q<>Yx outer/\YZ q b len).
assert(Ol:owns log YJ)by(unfold owns,YS,Yah,Ydo,Ybq,journal_output_regions;left;left;right;right;right;left;right;split;reflexivity).
assert(Otx:owns tx 72)by(unfold owns,YS,Yah,Ydo,Ybq;left;right;split;reflexivity).
assert(Rq:forall q,List.In q G ->forall c0 k,YZ q c0 k ->88<=w2n c0/\24<=k/\w2n c0+k<=w2n hp).
{ intros q I c0 k Sg;destruct(proj1(proj1 Gr q I))as(Bq&Wq&Wide&Rep);exact(Ycw s hp _ _ _ _ Rep Bq Wide c0 k Sg). }
assert(Below:forall b len x,Region b len ->YB b len x ->w2n x+8<=w2n hp/\~(w2n log<=w2n x<w2n log+YJ)).
{ intros b len x Rg Cx;destruct Rg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(q&I&_&Sg)]]].
- destruct(Bnd bs 80 ltac:(unfold owns,YS,Yah,Ydo,Ybq;left;left;left;split;reflexivity))as(_&_&B3).
unfold YB in Cx;split;lia.
- destruct(Bnd tx 72 Otx)as(_&_&B3);unfold YB in Cx;split;lia.
- destruct(Bnd fence(w2n first-w2n fence)ltac:(unfold owns,YS,Yah,Ydo,Ybq;right;split;reflexivity))as(_&_&B3).
unfold YB in Cx;split;lia.
- destruct(Rq q I b len Sg)as(_&_&B3).
pose proof(proj2(proj1 Gr q I)log YJ b len Ol Sg)as Sp.
unfold YB,YV in*;split;lia. }
assert(OutO:forall b len x,Region b len ->YB b len x ->~YD2 outer x).
{ intros b len x Rg Cx(b' &n' &Sg&C').
destruct Rg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(q&I&Nq&Sq)]]].
- pose proof(proj2(proj1 Gr outer IoG)bs 80 b' n' ltac:(unfold owns,YS,Yah,Ydo,Ybq;left;left;left;split;reflexivity)Sg)as Sp.
unfold YB,YV in*;lia.
- pose proof(proj2(proj1 Gr outer IoG)tx 72 b' n' Otx Sg)as Sp;unfold YB,YV in*;lia.
- pose proof(proj2(proj1 Gr outer IoG)fence(w2n first-w2n fence)b' n' ltac:(unfold owns,YS,Yah,Ydo,Ybq;right;split;reflexivity)Sg)as Sp.
unfold YB,YV in*;lia.
- pose proof(proj2 Gr outer q IoG I(fun E0=>Nq(eq_sym E0))b len b' n' Sq Sg)as Sp;unfold YB,YV in*;lia. }
destruct(Yedl s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Lay)as(f16&f24&f32&f48&f64&I16&I24&I32&I48&I64&S16&S24&S32&S48&S64&NDa).
assert(Eo32:Yx outer=Yx f32)by(pose proof(proj2 Slot)as Sl;rewrite S32 in Sl;injection Sl as E0;exact(eq_sym E0)).
set(Q:=fun u:state 64 F=>Yt2 u tx log/\(forall b len x,Region b len ->YB b len x ->memory u x=memory s x) /\
exists stop,Yo u stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yz/\YaP u stop outer).
assert(QEq:forall x y:state 64 F,memory y=memory x ->globals y=globals x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y).
{ intros x y Mm Gg Dd Bb(Ox&Kx&stop&Px&Ax&Sx&Trx);split;[exact(YeZr x y tx log Mm Gg Dd Bb Ox)|split].
- intros b len a Rg Ca;rewrite Mm;exact(Kx b len a Rg Ca).
- exists stop;split;[unfold Yo;rewrite Gg;exact Px|split;[exact Ax|split;[exact Sx|exact(YhF x y stop outer Mm Dd Bb Trx)]]]. }
assert(Qs:Q s)by(split;[exact O|split;[intros b len x _ _;reflexivity|exists hp;exact(conj H(conj Al(conj(conj(N.le_refl _)Lim)TrO)))]]).
destruct(Yedo Q root start s t bs pl rows n bo arr tx log builder msg fence first hp rn address addr ret Ms R O H Al Jl Jc N Fit1 T K At Run Before After QEq Qs)as(Ot&Kt&stop&Pt&At' &Span&Trt).
{ intros en u v Ncap OldEn DEn BEn(top0&H0e&A0e&S0e)Ren OHen Cen Men Tn Kn Run2 Cu.
assert(Tre:YaP en top0 outer).
{ apply(YXg en hp top0 outer);[|exact(proj1 S0e)].
apply(Yeq s en hp outer TrO DEn BEn).
intros b len cell Sg C;pose proof(YiS s hp outer b len TrO Sg)as Bl.
apply OldEn;[unfold YB in C;lia|].
pose proof(YIQ s hp log outer TrO LogO log YJ b len(conj eq_refl eq_refl)Sg)as Sp;unfold YV,YB in*;lia. }
assert(Tn':Ya en(strlit "t")(Yx outer))by(rewrite Id;exact Tn).
assert(TxTop:w2n tx+72<=w2n top0)by lia.
assert(LogTop:w2n log+YJ<=w2n top0)by lia.
assert(Cc:w2n(rn+n2w 1)%w<=YbH).
{ rewrite<-(n2w_w2n rn)at 1;rewrite word_add_n2w,w2n_n2w,N.mod_small;[lia|change(dimword 64)with 18446744073709551616;change YbH with 524288 in Ncap;lia]. }
assert(TxCell:forall off,off+8<=72 ->Yj en tx off=Yj s tx off).
{ intros off Lo;unfold Yj.
assert(TxHp:w2n tx+72<=w2n hp)by lia.
assert(Wa:w2n(tx+n2w off)%w=w2n tx+off)by(apply w2n_add_small;pose proof(w2n_lt hp);lia).
apply OldEn;rewrite Wa;lia. }
assert(Own:forall off r0,List.In off[16;48;64] ->Yj en tx off=Word(Yx r0) ->YaP en top0 r0 ->Yaw(YZ r0)outer).
{ intros off r0 Iof Gc Tr0.
assert(Ex:exists f,List.In f fresh/\Yj s tx off=Word(Yx f) /\Yx f<>Yx outer).
{ rewrite Eo32;cbn[List.In]in Iof;destruct Iof as[<-|[<-|[<-|[]]]];[exists f16|exists f48|exists f64];
(split;[assumption|split;[assumption|]]);intro E0;rewrite E0 in NDa;inversion NDa as[|x1 l1 N1 NDb];subst;inversion NDb as[|x2 l2 N2 NDc];subst;inversion NDc as[|x3 l3 N3 NDd];subst;inversion NDd as[|x4 l4 N4 NDe];subst;cbn in*;tauto. }
destruct Ex as(f&If&Sf&Nf).
assert(IfG:List.In f G)by(apply in_or_app;right;apply in_or_app;left;apply in_or_app;right;exact If).
destruct(O hp rn H N off Iof)as(r&Sr&Trw&Apl&_).
assert(Erf:r=f).
{ rewrite Sf in Sr;injection Sr as E0;exact(Ya8 s hp hp r f(proj1 Trw)(proj1(proj1 Gr f IfG))(eq_sym E0)). }
subst r.
assert(Trf:YaP en top0 f).
{ apply(YXg en hp top0 f);[|exact(proj1 S0e)].
apply(Yeq s en hp f Trw DEn BEn).
intros b len cell Sg C;pose proof(YiS s hp f b len Trw Sg)as Bl.
apply OldEn;[unfold YB in C;lia|].
pose proof(Apl log YJ b len(conj eq_refl eq_refl)Sg)as Sp;unfold YV,YB in*;lia. }
rewrite TxCell in Gc by(cbn in Iof;destruct Iof as[<-|[<-|[<-|[]]]];lia).
rewrite Sf in Gc;injection Gc as Ea.
rewrite(Ya8 en top0 top0 r0 f(proj1 Tr0)(proj1 Trf)(eq_sym Ea)).
exact(proj2 Gr outer f IoG IfG(fun E0=>Nf(eq_sym E0))). }
assert(ApTx:Yaw(fun b n0=>b=tx/\n0=72)outer)by(intros b n0 c0 k[-> ->]Sg;exact(proj2(proj1 Gr outer IoG)tx 72 c0 k Otx Sg)).
split;[|split].
- exact(Yea3 en u tx log(rn+n2w 1)%w top0 outer addr v true OHen H0e A0e(proj2 S0e)Cen Men(proj1 Tre)Tn' Kn(fun Hf=>ltac:(discriminate Hf))Tx TxTop Low LogTop Cc
ApTx(YIQ s hp log outer TrO LogO)Own Run2 Cu).
- pose proof(YvN en u outer top0 v(proj1 Tre)(proj1 Men)Tn' Run2)as Wd.
intros b len x Rg Cx;rewrite(Wd x(OutO b len x Rg Cx)).
destruct(Below b len x Rg Cx)as(B1&B2);exact(OldEn x B1 B2).
- destruct(Yd60 en u top0 outer v(proj1 Tre)(proj2 Tre)(proj1 Men)Tn' Run2)as(Ct&Lt).
exists top0;split;[unfold Yo in*;rewrite(delete_global_read en u(strlit "heap_ptr")v ltac:(cbn;tauto)(proj1 Men)Run2);exact H0e|].
split;[exact A0e|split;[exact S0e|]].
destruct(proj1 Tre)as(Bq&Wq&Wide&_);split;[exact(conj Bq(conj Wq(conj Wide Ct)))|exact Lt]. }
pose proof Dir' as(Ts' &_&_&Atp&Htp&Ltp&_).
pose proof(Yc3 t stop top Pt Htp)as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byt&_).
assert(Gbs:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs")).
{ pose proof jdel_bs_keeps as Ck;apply andb_true_iff in Ck as[Closed Checked].
exact(Qag.Yar _ _ Closed(_,s)(proj1 M)Checked _ _ Run). }
assert(Gts:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))by(rewrite Ts,Ts';reflexivity).
destruct(YecE s t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L outer outer top Lay Gr Ne Io Pt At' Span Gbs Gts Dom Byt Kt
eq_refl eq_refl eq_refl(proj1 Trt)(fun X A _=>A))as(Rt&Et).
exists prior;split;[|exact Floor];exists c,L;refine(conj Nt(conj Capt(conj _(conj _(conj Rt(conj Ot(conj Et Cv))))))).
- exists top,outer,rws;split;[exact Reg|split;[lia|split;[exact Id|split;[exact Dir'|split;[exact Ptrt|split;[exact Keyst|exact Innert]]]]]].
- rewrite<-Id;apply(YedW t tx log(Yx outer)rws prior);[intros p0 Rp;apply Reg;exact Rp|exact Tgt].
Qed.
End Qbj6.
Module Qbj7.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaA QIx Qbj6 Qbib Qbab QbUG Qp6 Qwc Qb8V Qb8W Qb6 Qqz Qbia Qbfe Qb8J Qb8H Qar QY QT Q2P Qa2 QU Qsq QZ QaD QQ Qab QJ Qac Qb9 QiI Qb2y Qkt QbL4 QiN QajH Ql5 QN Qaq Qas QG QzO QaQ Qae QaW QeQ Qcp Qbff Qbj0.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Theorem YgsQ {F}(start head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab key ret:let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@Yg8 F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in
mapped start ->G s ->Live s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->Yj s tx 32=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->reached QG.entry_call start(Yi guestFn_jdel)s ->evaluate(Yi guestFn_jdel,s)=(Some(panSem.Return ret),t) ->YQf head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s t/\
Yj t tx 32=Yj s tx 32/\YEF s t bs tx msg fence first.
Proof.
intros G Live Ms Gs Ls.
pose proof Ls as(prior& (rn&L&N&C&D&Tg&R&O&E&Cv) &Pf).
intros PL Before After Bo Arr Floor Slot T K At Run.
set(builder:=BuilderKeyBuffer buf).
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(Own:base log YJ)by(left;left;right;right;right;left;right;split;reflexivity).
pose proof(proj2(proj1(proj2 Gs)))as Fields.
pose proof R as(hp&old&fresh&warm&Lay).
pose proof Lay as(H&Al&Lim&_&TF&FM&Top&Fit&_&_&_&_&_&Gr&_&Bounds).
pose proof(Bounds bs 80 ltac:(left;left;left;auto))as(Low&_).
set(spec:=Build_record_table 32 20 24 8).
assert(Member:List.In spec tx_rows)by(cbn;auto 10).
pose proof(Fields spec tab Member Slot)as Gap.
pose proof D as(h0&outer&rws&_&_&Id& (_&Sl&_&_&H0&_&J&Cap& (Tr&LogO&_) &_) &_).
pose proof(Yc3 s hp h0 H H0)as Eq;subst h0.
pose proof(proj2 Sl)as S0;rewrite Slot in S0;injection S0 as Eq;subst tab.
assert(Bound:w2n tx+72<=w2n address)by congruence.
assert(FitLog:w2n log+YJ<=dimword 64)by(pose proof(w2n_lt tx);lia).
pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
destruct(Yfse QG.entry_call start s t hp log(Yx outer)key rn ret M H Lim FitLog J Cap T K N At Run)as[Same|(en&fin&rv&next&AtE&Ev&Ft&Te&Ke&Aln&Span&Ge&De&Be&Jf)].
{ split;[exact(Ygrf head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address PL Before After ltac:(lia)Arr ltac:(lia)s t M Gs Ls Same Dom Byte)|].
split;[|intros owns Rt b len Own0 Lb a Cell0;now rewrite(f_equal fst Same:memory t=memory s)].
exact(f_equal(fun m=>m(tx+n2w 32)%w)(f_equal fst Same)). }
assert(Lt:Live t).
{ rewrite Id in T.
exact(YgsP QG.entry_call start s t key ret bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)Ms ltac:(lia)ltac:(lia)Before After At Run T K Ls Bound). }
pose proof(path_mapped _ _ _ _ Ms AtE)as Me.
pose proof(YgKV head s en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp next _
M Gs H Aln Span PL Before After Bo Arr Floor Ge De Be Jf)as Gen.
assert(Hen:Yo en next).
{ unfold Yo;rewrite Ge,!FLOOKUP_UPDATE;destruct(decide _)as[E0|_];[discriminate E0|];destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]. }
assert(Se:Yj en tx 32=Word(Yx outer)).
{ unfold Yj;rewrite Jf;[exact Slot|left;rewrite Yq by(pose proof(w2n_lt hp);lia);lia|rewrite Yq by(pose proof(w2n_lt hp);lia);lia]. }
assert(Rs:YaP en next outer).
{ apply(YXg en hp next outer);[|exact(proj1 Span)].
apply(Yeq s en hp outer Tr De Be).
intros b len a Seg C0.
pose proof(YiS s hp outer b len Tr Seg).
pose proof(YIQ s hp log outer Tr LogO log YJ b len(conj eq_refl eq_refl)Seg).
apply Jf;unfold YB,YV in*;lia. }
assert(Target:exists h q,Yo en h/\Yx q=Yx outer/\YaP en h q)by(exists next,outer;auto).
pose proof(Yf2d head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first spec _ rv Me Gen Member
ltac:(cbn;intuition discriminate)Se Target Te Ev)as Gfin.
assert(Pres:Yb8 s en bs tx msg fence first).
{ intros extra Rt.
set(both:=fun b len=>extra b len \/base b len).
pose proof(YqH s bs tx msg fence first extra base Rt R)as Both.
apply(YdY en bs tx msg fence first both extra(fun b len I=>or_introl I)).
refine(YVB s en bs tx msg fence first hp next both log Both H Hen Aln Span Before After(or_intror Own)_ _ De Be(fun a Bound0=>Jf a(or_introl Bound0))).
all:rewrite Ge,!FLOOKUP_UPDATE;reflexivity. }
pose proof(Pres base R)as Pen.
pose proof(Yf2u en fin bs pl rows n bo arr tx log builder msg fence first spec _ rv Me Pen Member Se Target Te Ev)as Del.
destruct(Yf3N s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm prior L(Yx outer)Lay E Cv ltac:(left;exists 32;split;[cbn;tauto|exact Slot]))as(r&Addr&Ready&Apart).
assert(r=outer)by(exact(Ya8 s hp hp r outer Ready(proj1 Tr)Addr));subst r.
pose proof(YvN en fin outer next rv(proj1 Rs)(proj1 Me)Te Ev)as W.
assert(Keep:forall a,Yf3H s bs tx msg old fresh warm a ->memory t a=memory s a).
{ intros a A.
destruct(Yf3O s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm a Lay A)as(b&len&Rg&Lb&Sz&End&Ca).
change(memory(Yl t)a=memory s a);rewrite Ft;change(memory fin a=memory s a).
transitivity(memory en a).
- apply W;intros(c&k&Hit&Aw).
pose proof(Apart b len c k Rg Hit);unfold YB,YV in*;lia.
- apply Jf;[left;unfold YB in Ca;lia|].
destruct A as[B|[X|[Y|(u&c&k&J0&Peer&Seg&Cont)]]];try(unfold YB in*;lia).
pose proof(proj2(proj1 Gr u J0)log YJ c k Own Seg).
unfold YB,YV in*;lia. }
assert(P:Yo t next).
{ change(Yo(Yl t)next);rewrite Ft;change(Yo fin next).
unfold Yo;rewrite(delete_global_read en fin(strlit "heap_ptr")rv ltac:(cbn;tauto)(proj1 Me)Ev);exact Hen. }
pose proof(w2n_lt hp)as Dim.
split;[|split].
2: { unfold Yj;apply Keep;right;left;unfold YB;rewrite Yq by lia;lia. }
2: { apply(YgsA s t bs tx msg fence first hp spec outer H Member Slot(proj1 Tr)).
intros b len LoSaved SzSaved RoofSaved LbSaved ClearSaved a CSaved.
change(memory(Yl t)a=memory s a);rewrite Ft;change(memory fin a=memory s a).
transitivity(memory en a).
- apply W;intros(c&k&HitSaved&AwSaved);pose proof(ClearSaved c k HitSaved);unfold YB,YV in*;lia.
- apply Jf;unfold YB in CSaved;[left;lia|lia]. }
refine(conj(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop fin t Ft Gfin)
(conj Lt(conj _(conj _(conj _ _))))).
- apply YLs;split.
+intros a Hi;change(memory(Yl t)a=memory s a);rewrite Ft;change(memory fin a=memory s a).
rewrite W;[apply Jf;[right;lia|lia]|].
intros(c&len&Seg&C0);pose proof(YiS en next outer c len Rs Seg);unfold YB in C0;lia.
+split.
*intros k I;change(FLOOKUP(globals(Yl t))k=FLOOKUP(globals s)k);rewrite Ft.
transitivity(FLOOKUP(globals en)k).
-- exact(YbI k _(Ybx k 10)(Yi guestFn_htab_del)ltac:(destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity)en fin _(proj1 Me)Ev).
-- rewrite Ge,!FLOOKUP_UPDATE;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];repeat destruct(decide _);congruence.
*split;[exact Dom|].
intros low(h&Ph&Rg);unfold Yo in H;rewrite H in Ph;injection Ph as<-.
exists next;split;[exact P|lia].
- exact(YeO s fin t bs tx msg fence first(YeO s en fin bs tx msg fence first Pres Del)
(Ya4 fin t bs tx msg fence first Ft)).
- refine(YgG s en t tx msg(YgXN s en bs pl rows n bo arr tx log builder msg fence first hp next R Pen H After De Be Jf)_).
refine(YgG en fin t tx msg _(Ygw fin t tx msg Ft)).
exact(YgXM en fin bs pl rows n bo arr tx log builder msg fence first spec _ rv Pen(Del base Pen)Member ltac:(intros sp[->| ->];cbn;lia)Se Me Te(or_intror Ev)).
- intros Reads;split.
+exact(Yf3L s t bs pl rows n bo arr tx log builder msg fence first hp next old fresh warm Lay P(proj1 Span)Dom Byte Reads Keep).
+intros i I;unfold Yj;apply Keep;right;right;left;unfold YB;destruct I as[->| ->];rewrite Yq by lia;lia.
Qed.
End Qbj7.
Module Qbj8.
Import Qcz QdD Qan Qb87.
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
Import QY Qp6 QbiQ Qwc QbiR Qbia Qbfe QT QU Qan Qap Qm5 QaD Qcd QQ Qa6 Qai QJ Qaa QN QG QdX Qbib Qbis QIx Qb6 Qbit Qbiw Qbix Qbj2 Qbj4 Qbj7 Qbff Qhe.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation root:=(Yi guestFn_set_code).
Theorem YgsR input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec ptr len key st pad frontier ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@Yg8 HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in
let main:=Yi guestFn_process_unchecked_system_transaction in
let Step:=YQf head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address in
let Progress:=Ygrc head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address in
mapped start ->reached QG.entry_call start main sys ->reached main sys root s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->G s ->Live s ->YBx s child rec bs tx msg ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->Yak bs tx ->
(YcL bs key \/Ycb s bs tx msg fence first key) ->YH child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->Ya s(strlit "code")ptr ->Ya s(strlit "code_len")len ->Ya s(strlit "addr")key ->Yb5 s st pad frontier ->w2n frontier<=w2n pl/\w2n frontier<=w2n YG ->evaluate(root,s)=(Some(panSem.Return ret),t) ->Step s t/\YEF s t bs tx msg fence first.
Proof.
intros D start G Live main Step Progress Map Sys Path U P Time Gs Ls Child PL Before After Output Array Floor Sponge Nibble OriginHead Order
Sep Fr Rlo Gap Code Len Addr Scratch Low Body.
refine(Ygs7 input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec ptr len key st pad frontier ret
D Map Sys Path U P Time Gs Ls Child PL Before After Output Array Floor Sponge Nibble OriginHead Order Sep Fr Rlo Gap Code Len Addr Scratch Low Body _).
intros x y v Site M Gx Lx _ Run.
refine(YgsC input ctxt s0 k head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address v
D M(Yn _ _ _ _ _ _ Sys Site)Gx Lx PL Before After ltac:(lia)Array ltac:(lia)Order Run _ _).
- intros a b Ma Ga La K Ev.
exact(clear_mark head a b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address Ma Ga La After Order K Ev).
- intros a b r tab q Hit _ Ga La Sl T K Ev.
exact(YgsQ start head a b bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab q r
Map Ga La PL Before After Output Array Floor Sl T K Hit Ev).
Qed.
End Qbj8.
Module Qbj9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbJ9 QT Qan Qcd QQ Qab QJ Qyk QN QG Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Parameters.
Import lemmas.
Import extra.
Import SourceSemantics.
Lemma YgsS {F}(start s t:state 64 F)ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yi guestFn_set_code)s ->evaluate(Yi guestFn_set_code,s)=(Some(panSem.Return ret),t) ->Yb5 s Yc9 Yc8 YG.
Proof.
intros Ms Base Path Run.
pose proof(path_mapped _ _ _ _ Ms Path)as M.
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _ Path Run)as(vs&body&ls&rt&val&z&last&Args&Look&_&Al&At&Tail& ->).
change(Some[ValWord(n2w 32)]=Some vs)in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "alloc")=Some([(strlit "n",One)],(Yi guestFn_alloc,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Al with evaluate(_,?en)=_=>destruct(YdU en z(n2w 32)val(proj1 M)eq_refl Al)as(p&P&Grow&Limit& -> &Mem&G)end.
lazymatch type of Tail with evaluate(Seq ?q ?rest,?x)=_=>set(c:=x)in*;pose proof(proj2(YfnG start c q Ms Base eq_refl(reached_child _ _ _ _ _ _ At(seq_left_run q rest c))))as Sc end.
unfold Yb5 in Sc;unfold c in Sc;cbn[set_var set_locals globals]in Sc.
rewrite G in Sc;cbn[set_locals dec_clock globals]in Sc;rewrite !FLOOKUP_UPDATE in Sc;exact Sc.
Qed.
End Qbj9.
Module QbjA.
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
Import QIx Qbg3 QbiV Qp6 Qwc QbTl Q5v Qb6 Qqz QbiY Qar QY QT QU Qcv Qb4H QZ Qap QaF QaD QQ QJ Qah QaR QN Qae Qbo Qad QbiZ.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Section Install.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@Yg8 F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Hypothesis PL:w2n pl+64<=w2n bs.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YJ<=w2n tx.
Hypothesis Output:w2n log<=w2n bo.
Hypothesis Array:w2n bo+88<=w2n arr.
Hypothesis Floor:w2n log<=floor.
Theorem YgsT(s en mid:state 64 F)child message:mapped en ->YF en child ->YH child ->G en ->Live en ->returned_deposit s en mid child message ->exists x y rv hp len key,reached finish_body s(Yi guestFn_set_code)x/\
table_heap_frame en x hp(Yab hp(len+n2w 8)%w) /\mapped x/\G x/\Live x/\YF x child/\
Yo x(Yab hp(len+n2w 8)%w) /\
Ya x(strlit "code")hp/\Ya x(strlit "code_len")len/\Ya x(strlit "addr")key/\
Yj x message 32=panSem.Word key/\w2n len<=65536/\w2n hp+w2n len<=w2n Yz/\
Yb8 en x bs tx msg fence first/\Yfx en x tx msg/\YqX en x bs tx msg/\
Ygm6 en x child/\Yj x child 160=panSem.Word(n2w 0) /\
evaluate(Yi guestFn_set_code,x)=(Some(panSem.Return rv),y) /\
Yy mid=Yy y/\memaddrs mid=memaddrs y/\be mid=be y.
Proof.
intros M A Fr Ge Le Ret.
pose proof(proj1(proj1 Ge))as(hp&os&fs&ws&H&Al&Cap&_).
destruct(YgrX s en mid child message hp M A H Cap Ret)as(c&x&y&rv&len&key&At&Mc&Mx&Fee&Size&Small&Code&Len&Addr&Cell&Bound&Heap&Gl&High&Body&Back).
pose proof(YZr en c x child _ _ Fr Fee Heap)as Step.
destruct(YgrY head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address PL Before After Output Array Floor en x _ _ M Ge Le Step(eq_trans Gl(f_equal(fun g=>g|+ (strlit "heap_ptr",ValWord(Yab hp(len+n2w 8)%w))) (proj1 Fee))))as(Gx&Lx).
destruct(YgrS en x bs pl rows n bo arr tx log builder msg fence first _ _ Step(Yqh en bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Ge))))as(P&C&R).
destruct(YgrT en c x child _ Fee Gl High)as(Safe&W).
assert(Ax:YF x child)by(unfold YF;rewrite(proj2 Safe)by(cbn;tauto);exact A).
assert(Zero:Yj x child 160=panSem.Word(n2w 0)).
{ unfold Yj;rewrite W;[exact(proj1 Ret)| |].
all:destruct Fr as(L&Roof&_);assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity).
- rewrite Yq by lia;lia.
- intros i I Eq;apply(f_equal w2n)in Eq;cbn in I;rewrite !Yq in Eq by lia;lia. }
exists x,y,rv,hp,len,key.
split;[exact At|split;[exact Step|]].
exact((conj Mx(conj Gx(conj Lx(conj Ax(conj(table_heap_after _ _ _ _ Step)
(conj Code(conj Len(conj Addr(conj Cell(conj Small(conj Bound(conj P(conj C(conj R(conj Safe(conj Zero(conj Body Back)))))))))))))))))).
Qed.
End Install.
End QbjA.
Module QbjB.
Import Qcz QdD.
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
Import QY Qp6 QbiQ Qwc QbiR Qbia Qbfe QT QU Qan Qap Qm5 QaD Qcd QQ Qa6 Qai QJ Qaa QN QG QdX Qbib Qbis QIx Qbit Qbiw Qbix Qbj2 Qbj4 Qbj7 QZ Qbj8 Qbj9 QbiZ Qbg3 QbiV QbW5 Q5v Q23 Qqz Qcv QaF Qce Qah Qab QbjA QaS Qbo Qae Qad Qbff Q7h Qee Qb6 Qhe.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Theorem YgsU input ctxt s0 k lower sys head s en mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec message sp:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@Yg8 HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in
let main:=Yi guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys finish_body s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->mapped en ->G en ->Live en ->YBx en child rec bs tx msg ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->Yak bs tx ->YcB bs tx msg fence first en child ->Yj en child 112=panSem.Word message ->YH child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n rec ->returned_deposit s en mid child message ->YEF en mid bs tx msg fence first/\memaddrs mid=memaddrs en/\(forall low,YaJ low(globals en) ->YaJ low(globals mid)) /\
G mid/\Live mid/\YBx mid child rec bs tx msg/\Yj mid child 160=panSem.Word(n2w 0) /\
Yb8 en mid bs tx msg fence first/\Yfx en mid tx msg/\YqX en mid bs tx msg/\
(forall a,w2n rec<=w2n a ->Yglv child a ->memory mid a=memory en a) /\
(forall name,List.In name[strlit "ev";strlit "cur_cont";strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "evm_empty"] ->FLOOKUP(globals mid)name=FLOOKUP(globals en)name).
Proof.
intros D start G Live main Map Base Sys Path U P Time M Ge Le Child PL Before After Output Array Floor Sponge Nibble OriginHead Order
Loc Msg Fr Rlo Gap Sp Low Ret.
destruct Child as((A&Cur& (ew&Empty) &Stack) &Buf&Links&Reads).
destruct(YgsT head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
PL Before After ltac:(lia)Array ltac:(lia)s en mid child message M A Fr Ge Le Ret)as(x&y&rv&hp&len&key&At&Heap&Mx&Gx&Lx&Ax&H&Code&Len&Addr&Cell&_&_&Res&Calls&R&Safe&Zero&Body&Back&Dom&Byte).
assert(Sep:Ycv bs tx msg fence first x key).
{ destruct Loc as(pm&addr&Ptr&Field&Held&Where).
rewrite Msg in Ptr;injection Ptr as<-.
assert(E:Yj x message 32=Yj en message 32).
{ destruct Where as[->|Above];[exact(proj1 Calls)|].
unfold Yj;apply(proj1 Safe);[pose proof(proj1 Fr);lia|exact(YLh _ _ Fr(or_intror Above))]. }
rewrite E,Field in Cell;injection Cell as<-.
destruct Held as[K|K];[now left|right;exact(Yca en x bs tx msg fence first addr Res K)]. }
pose proof(Yn _ _ _ _ _ _ Path At)as Hit.
pose proof(YgsS start x y rv Map Base(Yn _ _ _ _ _ _ Sys Hit)Body)as Scratch.
destruct(R Reads)as(Rx&Cells).
assert(Cx:YBx x child rec bs tx msg).
{ split;[split;[exact Ax|split;[rewrite(proj2 Safe)by(cbn;tauto);exact Cur|split]]|split].
- exists ew;rewrite(proj2 Safe)by(cbn;tauto);exact Empty.
- exact(YgmF en x child child Safe Fr(or_introl eq_refl)Stack).
- exact(recovery_buffer en x child child Safe Fr(or_introl eq_refl)Buf).
- split;[exact(Y8s en x child child Safe Fr(or_introl eq_refl)msg Cells Links)|exact Rx]. }
pose proof(YgsR input ctxt s0 k lower sys head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec hp len key
Yc9 Yc8 YG rv D Map Sys Hit U P Time Gx Lx Cx PL Before After Output Array Floor Sponge Nibble OriginHead Order
Sep Fr Rlo Gap Code Len Addr Scratch(conj Sponge(N.le_refl _))Body)as(Effect&Wxy).
pose proof Effect as(Gy&Ly&_).
pose proof(Ygrf head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address PL Before After ltac:(lia)Array ltac:(lia)y mid(YQ _ _ _ _ Body Mx)Gy Ly Back Dom Byte)as End.
destruct(Ygra head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x y mid Effect End)as(Gm&Lm&Prot&Pr&Ca&Rep).
pose proof(YgrN x mid child rec bs tx msg Fr Prot Rep Cx)as Cm.
destruct(Prot sp ltac:(rewrite(proj2 Safe)by(cbn;tauto);exact Sp))as(W&K&Dt&Grow).
split.
{ refine(Ygkd en x mid bs tx msg fence first Res _ _).
- apply(Ygke en x bs tx msg fence first hp(table_heap_before _ _ _ _ Heap)).
intros a _;exact(table_older_words _ _ _ _ Heap a).
- intros owns Rt b size Own L a C;rewrite(f_equal fst Back:memory mid=memory y).
exact(Wxy owns Rt b size Own L a C). }
destruct Heap as[H0 H1 Al Span _ _ Dx _ _].
split;[exact(eq_trans Dt Dx)|split].
{ intros low(h&Ph&Rg);apply Grow.
unfold Yo in H0;rewrite H0 in Ph;injection Ph as<-.
exists(Yab hp(len+n2w 8)%w);split;[exact H1|lia]. }
refine(conj Gm(conj Lm(conj Cm(conj _(conj(YeO en x mid bs tx msg fence first Res Pr)
(conj(YgG en x mid tx msg Calls Ca)(conj(YzP en x mid bs tx msg R Rep)(conj _ _)))))))).
- unfold Yj;rewrite W;[exact Zero| |];destruct Fr as(_&Roof&_);assert(B:scratchEnd<dimword 64)by(vm_compute;reflexivity);rewrite Yq by lia;lia.
- intros a B Out;rewrite(W a ltac:(lia)ltac:(lia));exact(proj1 Safe a ltac:(lia)Out).
- intros name I;rewrite(K name I);exact(proj2 Safe name I).
Qed.
End QbjB.
Module QbjC.
Import Qcz QdD.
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
Import HostMemory.
Import asm.
Import extra.
Import Qqn QIx Qbg4 QbjB Q23 Qp6 QbW5 Qwc Qbfy QbQE Q7h Qqz Qbfx Qbfv QU6 QbiR Qbfe Qar QY QT QU Qcv Qpz Qan QZ QaF QaD QQ QNY Qa6 Qab Qai QJ Qac Qby Qaa QN QG QdX QaS Qbff Qee Qb6 Qhe Qjr Qbg3.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Theorem YgsV input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@Yg8 HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in
let main:=Yi guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys finish_body s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->Yak bs tx ->YcB bs tx msg fence first s child ->Yj s child 112=panSem.Word message ->Yuw s child rec ->YCr bs pl rows n bo arr tx log buf msg fence first s ->YrH before s child rec parent prev(n2w 2)message rest ->YPW head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s z child rec parent prev message result ->exists mid u last,(exists sn,reached finish_body s Ycs sn/\Yl sn=Yl s/\
Ya sn(strlit "kind")(n2w 2) /\Ya sn(strlit "child")child/\Ya sn(strlit "msg")message/\
evaluate(Ycs,sn)=(None,mid) /\returned_deposit s sn mid child message) /\
YEF s mid bs tx msg fence first/\
memaddrs mid=memaddrs s/\(forall low,YaJ low(globals s) ->YaJ low(globals mid)) /\
G mid/\Live mid/\YBx mid child rec bs tx msg/\Yj mid child 160=panSem.Word(n2w 0) /\
mapped mid/\Yfx s mid tx msg/\YqX s mid bs tx msg/\
(forall a,w2n rec<=w2n a ->Yglv child a ->memory mid a=memory s a) /\
(forall name,List.In name[strlit "ev";strlit "cur_cont";strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "evm_empty"] ->FLOOKUP(globals mid)name=FLOOKUP(globals s)name) /\
reached finish_body s Yd5 u/\
Ya u(strlit "child")child/\Ya u(strlit "kind")(n2w 2) /\Ya u(strlit "msg")message/\
Yl u=Yl(Yfn mid parent prev) /\
evaluate(Yd5,u)=(Some result,last) /\Yl last=Yl z/\
Ya u(strlit "child_mark")(Yaa(memory s)rec 48) /\
Ya u(strlit "child_mem_mark")(Yaa(memory s)rec 56) /\
YIo s u parent prev bs tx msg fence first.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Loc Msg(_&_&sp&_&_&Sp&Low&_)
(J&ev&r&p&pr&kind&m&Stack&_)
(_&_&_&Fc&Rlo&Rhi&Above&Fp&Top&A&Cur&Link)
(en&mid&Site&Frame&Kind&Ch&Ms&Pre&Le&Ge&Ret&Next).
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys Path))as M.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Frame;exact M).
pose proof(f_equal(@memory _ _)Frame:memory en=memory s)as Mem.
pose proof(f_equal(@globals _ _)Frame:globals en=globals s)as Gl.
pose proof Stack as(Ev&Rc0&_);unfold YF in Ev,A;rewrite A in Ev;injection Ev as<-.
rewrite Cur in Rc0;injection Rc0 as<-.
pose proof(YQ3 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first J)as Reads.
assert(Child:YBx s child rec bs tx msg).
{ split;[exact Stack|split;[|split;[|exact Reads]]].
- destruct J as(_&_& (e&rr&_&_& (E&_) &B)).
unfold YF in E;rewrite A in E;injection E as<-;exact B.
- destruct J as(_& (e&rr&a&b&_&_&_& (E&_) &_&_&Links) &_).
unfold YF in E;rewrite A in E;injection E as<-;exact Links. }
pose proof(YgrN s en child rec bs tx msg Fc(YLs s en(YmE s en Frame))
(YyV s en bs tx msg Frame)Child)as Ce.
assert(Loce:YcB bs tx msg fence first en child)by exact(YfP bs tx msg fence first s en child Frame Loc).
destruct(YgsU input ctxt s0 k lower sys head s en mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec message sp
D Map Base Sys Path Unp P Time Me Ge Le Ce PL Before After Output Array Floor Sponge Nibble OriginHead Order Loce
ltac:(unfold Yj;rewrite Mem;exact Msg)Fc Rlo Rhi ltac:(rewrite Gl;exact Sp)Low Ret)as(Kept&Dm&Grow&Gm&Lm&Cm&Zero&Pres&Records&Replay&High&Keys).
assert(Hi:forall a,w2n rec<=w2n a ->(w2n a<w2n child \/w2n child+280<=w2n a) ->memory mid a=memory s a).
{ intros a H L;rewrite<-Mem;exact(High a H(YLh child a Fc L)). }
destruct Fp as(Lp&Roof&_).
assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity).
assert(R8:Yj mid rec 8=panSem.Word prev).
{ rewrite<-(proj1(proj2 Link));unfold Yj;apply Hi;rewrite Yq by lia;lia. }
destruct(Next R8)as(u&last&At&Ev&Rc&Cu&Ku&Mu&U&Dispatch&End&Mark&Buffer).
exists mid,u,last.
split. { exists en;do 6(split;[assumption|]);exact Ret. }
split.
{ refine(Ygkd s en mid bs tx msg fence first(Ya4 _ _ _ _ _ _ _ Frame)_ Kept).
intros owns Rt b size Own L a C;now rewrite Mem. }
split;[exact(eq_trans Dm(f_equal(@memaddrs _ _)Frame))|].
split;[rewrite Gl in Grow;exact Grow|].
refine(conj Gm(conj Lm(conj Cm(conj Zero(conj(YQ _ _ _ _ Pre Me)
(conj(YgG s en mid tx msg(Ygw s en tx msg Frame)Records)
(conj(YzP s en mid bs tx msg(YyV s en bs tx msg Frame)Replay)
(conj _(conj _(conj At(conj Cu(conj Ku(conj Mu(conj U(conj Dispatch(conj End(conj Mark(conj Buffer _)))))))))))))))))).
{ intros a B Out;rewrite(High a B Out);exact(f_equal(fun z=>z a)Mem). }
{ intros name I;rewrite(Keys name I),Gl;reflexivity. }
assert(Mu0:memory u=memory mid)by exact(f_equal(@memory _ _)U).
refine(conj Ev(conj Rc(conj _(conj _(conj _ _))))).
- intros a([(i&Small& ->)|HighA] &_);rewrite Mu0;apply Hi;try rewrite Yq by lia;lia.
- refine(YeO s en u _ _ _ _ _(Ya4 _ _ _ _ _ _ _ Frame)_).
refine(YeO en mid u _ _ _ _ _ Pres _).
exact(YeO _ _ _ _ _ _ _ _(proj1(YglW mid parent prev bs tx msg fence first))
(Ya4 _ _ _ _ _ _ _ U)).
- intros i I;unfold Yj;rewrite Mu0,<-Mem;destruct I as[<-|I];[exact(proj1 Records)|].
exact(proj2(Replay(proj1(YyV s en bs tx msg Frame Reads)))i ltac:(cbn in I;lia)).
- intros i I;unfold Yj;rewrite Mu0;apply Hi;rewrite Yq by lia;lia.
Qed.
End QbjC.
Module QbjD.
Import Qcz QdD.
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
Import HostMemory.
Import asm.
Import extra.
Import Qqn QIx QbiN Qbg6 QbiO Qbg4 Qbg3 Qp6 QbiP QbjC QbW5 Qwc Qbfy QbQE Q7h QHf Qbaz Qbfx Q8Z QbiF QbiE QU6 QbP Qar QY QT Qcv Qan QZ QaF QnW QaD QQ QJE QNY Qa6 Qs5 Qai QJ Qac QaS QoF Qkk QaR QN Qaq Qdv QG QdX Qbff Qee Qb6 Qhe.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Theorem normal_finish input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@Yg8 HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in
let main:=Yi guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys finish_body s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->Yak bs tx ->YcB bs tx msg fence first s child ->Yj s child 112=panSem.Word message ->Yuw s child rec ->YCr bs pl rows n bo arr tx log buf msg fence first s ->YrH before s child rec parent prev(n2w 2)message rest ->YPW head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s z child rec parent prev message result ->Ylj s parent prev ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->YgmO s bs tx msg fence first parent prev z.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Loc Msg
Exclusion Parked Return Normal Bank Pl Bo Flow.
destruct(YgsV input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest
D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Loc Msg Exclusion Parked Return Normal)as(mid&u&last&_&LowCells&Domain&Grow&Gm&Lm& (St&Bm&Links&Reads) &Zero&Mid&Records&Replay&High&Keys&At&Cu&Ku&Mu&U&Dispatch&End&Mark&Buffer&Initial).
destruct Parked as(Joint&ev&r&p&pr&tag&m&Stack&Link&Above&Saved&Fr&Low&Gap&Parent&Buf&SO&Chain&Pk&Logs&FloorL&Rlog).
destruct Return as(_&_&_&Fc&Rlo&Rhi&Ahead&Fp&Top&A&R&EnLink).
pose proof Stack as(Ev0&Cur0& (ew&Empty) &Stack0);unfold YF in Ev0,A;rewrite A in Ev0;injection Ev0 as<-.
rewrite R in Cur0;injection Cur0 as<-.
destruct Link as(P0&P8&_).
pose proof EnLink as(L0&L8&_).
rewrite L0 in P0;injection P0 as<-;rewrite L8 in P8;injection P8 as<-.
assert(Hi:forall a,scratchStart<=w2n a ->w2n child+280<=w2n a ->memory mid a=memory s a)by(intros a H L;exact(High a ltac:(lia)(YLh child a Fc(or_intror L)))).
set(builder:=BuilderKeyBuffer buf)in*.
pose proof(Yqh mid bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gm)))as Tables.
pose proof(Yg7e mid child rec bs pl rows n bo arr tx log builder msg fence first Tables(proj1(proj1(proj2 Gm)))Reads Fc Rlo Rhi St Bm Links)as Jm.
assert(Um:mapped u)by(change(mapped(Yl u));rewrite U;exact Mid).
assert(Mem:memory u=memory mid)by exact(f_equal(@memory _ _)U).
assert(Slot:forall i,i<=232 ->Yj mid parent i=Yj s parent i).
{ intros i L;unfold Yj;apply Hi;destruct Fr as(H&EndP&_);rewrite Yq by(assert(DimBound:scratchEnd<dimword 64)by(vm_compute;reflexivity);lia);lia. }
assert(Placed:YUw mid parent).
{ apply(Ydgk s mid parent);[intros i I;apply Slot;cbn in I;lia|exact Saved]. }
pose proof(YPZ mid child rec parent prev bs pl rows n bo arr tx log builder msg fence first
St ltac:(lia)Placed(proj1 Jm))as Idx.
assert(Limit:w2n msg+176<=scratchStart).
{ destruct(proj1(proj1(proj1 Joint)))as(h&o&f&w&_&_&Cap&_&_&_&MF&FH&_).
change(w2n h<=scratchStart)in Cap;lia. }
assert(Eu:FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord ew)).
{ rewrite(f_equal(@globals _ _)U:globals u=globals(Yfn mid parent prev)).
unfold Yfn;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE,Keys by(cbn;tauto);exact Empty. }
assert(Fu:Yj u child 160=panSem.Word(n2w 0)).
{ unfold Yj;rewrite Mem;exact Zero. }
refine(YgmP s bs tx msg fence first parent prev last z(eq_sym End)_).
refine(proj1(YgrL s bs tx msg fence first parent prev Low Gap Limit u last child ew result
Um Ku Cu Eu Fu Fr(proj1 Initial)_ Flow Dispatch)).
intros x y o Eq Name _ Arm Ok.
pose proof(eq_trans Eq U)as X.
assert(Mx:mapped x)by(change(mapped(Yl x));rewrite Eq;exact Um).
assert(MemX:memory x=memory mid)by exact(f_equal(@memory _ _)X).
assert(Ix:Yee x parent prev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YjZ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Idx). }
assert(Rx:Ylj x parent prev).
{ apply(Yzo s x parent prev);[|exact Bank].
intros i I;unfold Yj;rewrite MemX;apply Slot;cbn in I;lia. }
assert(Dom:memaddrs x=memaddrs mid)by exact(f_equal(@memaddrs _ _)X).
assert(Byte:be x=be mid)by exact(f_equal(@be _ _)X).
assert(Names:forall name,List.In name(Yag true::YiF) ->FLOOKUP(globals x)name=FLOOKUP(globals mid)name).
{ intros name InK;rewrite(f_equal(@globals _ _)X:globals x=globals(Yfn mid parent prev)).
unfold Yfn;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold YiF,Yl2 in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity. }
assert(Gx:G x).
{ eapply Yvb;[exact Mid|exact Dom|exact Byte|intros;apply Names;now right|apply Names;now left|intros;now rewrite MemX|exact Gm]. }
pose proof(Ygld s u x _ _ _ _ _ _ _ Eq Initial)as Ix0.
assert(GrowX:forall low,YaJ low(globals s) ->YaJ low(globals x)).
{ intros low Bound;destruct(Grow low Bound)as(h&H&B);exists h;rewrite Names by(right;now left);auto. }
destruct(YgrK s x bs tx msg fence first parent prev Fr(eq_trans Dom Domain)GrowX(proj1(proj2(proj2(proj2 Ix0))))Chain Pk Rlog
ltac:(intros a H;rewrite MemX;apply Hi;lia)ltac:(intros b len Rel a C W;rewrite MemX;destruct Chain as(owns&Rt&Seg);destruct(Seg parent prev(or_introl eq_refl)b len Rel)as(O&Lb);exact(LowCells owns Rt b len O Lb a C)))as(Cx&Px&Lx).
pose proof Tables as(h&os&fs&ws&_&_&_&_&_&FM&_).
destruct(Yg0s x bs pl rows n bo arr tx log builder msg fence first parent prev Fr Px FM ltac:(lia)Lx)as(Own&Fl).
destruct(YgrJ head x y child parent prev o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Mx Fr Low Gap Above Name Ix Rx Pl Bo Gx Cx Px Own Fl Arm Ok)as((Exit&Calls&Watch) &Room).
pose proof(proj1(YgYA tx msg mid x(YgYB bs pl rows n bo arr tx log builder msg fence first mid Tables)Dom Byte ltac:(apply Names;right;now left)ltac:(intros;now rewrite MemX)))as Kx.
refine(conj(conj(Ygr9 s x y _ _ _ _ _ _ _ Ix0 Exit)
(conj(YgG s mid y tx msg Records(YgG mid x y tx msg Kx Calls))_))Room).
intros a W;rewrite(Watch a W),MemX;apply Hi;destruct Fr as(L&Roof&_);destruct W as[->|H];try rewrite Yq by(assert(DimBound:scratchEnd<dimword 64)by(vm_compute;reflexivity);lia);lia.
Qed.
End QbjD.
Module QbjE.
Import Qcz QdD.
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
Import HostMemory.
Import asm.
Import extra.
Import QIx Qbg6 Qbg4 Qp6 QbjD QbW5 Qwc Qbfy Qqz Q8Z QU6 Qdb QY QT Qcv Qan QZ QaF QaD QQ Qa6 Qai QJ QN QG QdX Qad Qee Qb6 Qhe.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Theorem YgsW input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@Yg8 HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in
let main:=Yi guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys finish_body s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->Yak bs tx ->YbS start before ->Yka before s ->Yfx before s tx msg ->Yb8 before s bs tx msg fence first ->YcB bs tx msg fence first before child ->Yj before child 112=panSem.Word message ->YCr bs pl rows n bo arr tx log buf msg fence first s ->YrH before s child rec parent prev(n2w 2)message rest ->YPW head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s z child rec parent prev message result ->Ylj s parent prev ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->YgmO s bs tx msg fence first parent prev z.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order
Bank Protection Calls Pass Loc Msg Parked Return Normal Room Pl Bo Flow.
pose proof Return as((Ev&Cur&_) &_&_&Fr&_).
destruct Bank as(e&r&tail&root&stack& ((A&C&_) &Ex&_) &_).
unfold YF in A;rewrite Ev in A;injection A as<-.
rewrite Cur in C;injection C as<-.
destruct Protection as(High&Keys&_).
assert(WordKeep:forall i,i<=232 ->Yj s child i=Yj before child i).
{ intros i Small;unfold Yj;apply High.
destruct Fr as(Lo&Hi&_);change(w2n Yz)with scratchStart.
assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite Yq by lia;lia. }
assert(LocS:YcB bs tx msg fence first s child).
{ refine(Ygj8 bs tx msg fence first before s child _ _(WordKeep 112 ltac:(lia))Loc).
- intros owns R;exists owns;exact(conj(Pass owns R)(fun _ _ I=>I)).
- split;[exact(proj1 Calls)|intros a Bound;apply High].
change(w2n Yz)with scratchStart;pose proof(proj1 Fr);lia. }
refine(normal_finish input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest
D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order LocS(eq_trans(WordKeep 112 ltac:(lia))Msg)_ Parked Return Normal Room Pl Bo Flow).
destruct Ex as(b&cap&top&B&K&T&H).
exists b,cap,top;rewrite !WordKeep by lia;rewrite Keys by(cbn;tauto);auto.
Qed.
End QbjE.
Module QbjF.
Import Qcz QdD.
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
Import QIx QbiH Qbg4 Qwc Qbfy Qbfx QbiG QbiI Qbfv Q8Z QbiF QbiE QbiL Qbg5 QU6 Q96 Qty QbP Qar QY Qhr Qcv QmY FrameIterationWork QfQ QaF QbK QnW QQ QJE QbQz QNY QVl QJ Qac QoF QeN QN Qdv Qd3.
Import Qbg6 Qbb3 QbQv QbbB QT Qab QbjE QbXP Qdb Qan QcZ QbV QaD Qa6 Qai Qaa QG QdX Qee Qb6 Qhe.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YgsX input ctxt s0 fuel lower sys head(before after:S)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys YU before ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->Yak bs tx ->YbS start before ->(forall ev,YF before ev ->YcB bs tx msg fence first before ev) ->YgmR bs pl rows n bo arr tx log buf address msg fence first head cell dir floor packet stop before after ->YgYh before.
Proof.
intros Decl start main Map Base Sys Path Unp Pairs Time PL Before After Output Array Height Sponge Nibble OriginHead Order
Banked Located(x&ep&s&t&result&child&rec&parent&previous&kind&message&rest&Site&X&Epi&Same&Visit&Run&Flow&Head&Links&Back&Bank&M&Pl&Bo&Hit&Protection&Calls&Pass& (Gs&Transition) &Ready&Lost).
pose proof Head as(C&L&_&_&_&_&Ahead&_&_&A&R&EnLink).
destruct(classic(kind=n2w 2))as[->|Kind].
{ specialize(Transition eq_refl).
exists child,rec,parent,previous,message,rest;split;[exact C|split;[exact L|]].
intro Matched;apply Lost.
refine(YgsW input ctxt s0 fuel lower sys head before s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent previous message result rest
Decl Map Base Sys(Yn _ _ _ _ _ _ Path Hit)Unp Pairs Time PL Before After Output Array Height Sponge Nibble OriginHead Order
Banked Protection Calls Pass(Located child(proj1 C))Matched Ready Head _ Bank Pl Bo Flow).
apply NNPP;intro Fail;apply Lost.
exact(YgrC before s t head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
child rec parent previous message result rest M Bank Ready Head Flow Transition Fail). }
exfalso;apply Lost.
assert(Regular:Y9q bs pl rows n bo arr tx log buf msg fence first s).
{ destruct Ready as(J&e&r&p&pr&k&m&St&Lk&Other).
pose proof St as(_&Cur&_);rewrite R in Cur;injection Cur as<-.
pose proof(proj1(proj2(proj2 Lk)))as Tag;rewrite(proj1(proj2(proj2 EnLink)))in Tag;injection Tag as<-.
split;[exact J|exists e,rec,p,pr,kind,m;exact(conj St(conj Lk(conj Kind Other)))]. }
destruct(YgYO head s t result bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
M Gs Pl Bo Regular Flow Run)as(Step&HighWords).
enough(SavedEnd:YIo s t parent previous bs tx msg fence first).
{ exact(conj SavedEnd(conj Step(HighWords parent(proj1 SavedEnd)))). }
set(builder:=BuilderKeyBuffer buf)in*.
set(G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
destruct Ready as(Joint&e&r&p0&prev&k&m&Stack&Link&Above&Saved&Fr&Low&Gap&Parent&Buf&SO&Chain&Pk&Logs&Floor&Rlog).
pose proof Stack as(Ev0&Cur0&_);unfold YF in Ev0,A;rewrite A in Ev0;injection Ev0 as<-.
rewrite R in Cur0;injection Cur0 as<-.
destruct Link as(P0&P8&P16&P40).
pose proof EnLink as(L0&L8&L16&L40).
rewrite L0 in P0;injection P0 as<-;rewrite L8 in P8;injection P8 as<-.
rewrite L16 in P16;injection P16 as<-;rewrite L40 in P40;injection P40 as<-.
assert(OK:result<>Error)by(destruct Flow as[(v& ->)|(v& ->)];discriminate).
destruct(YgAL s t child rec parent previous kind message result OK(proj1(proj2 Stack))(proj1 Stack)EnLink Kind Run)as(u&last&At&Ev&Cur&Ch&Ki&Ms&Frame&Dispatch&End&Code&Dom&Mark&MemMark&Off&Size&_).
assert(Mu:mapped u)by(unfold mapped;rewrite Code,Dom;exact M).
assert(Mem:memory u=memory s)by exact(f_equal(@memory _ _)Frame).
assert(Byte:be u=be s)by exact(f_equal(@be _ _)Frame).
assert(View:(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s))by(now rewrite Mem,Dom,Byte).
assert(Keys:forall k,List.In k(Yag true::YiF) ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k InK;rewrite(f_equal(@globals _ _)Frame:globals u=globals(Yfn s parent previous)).
unfold Yfn;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold YiF,Yl2 in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity. }
assert(Gu:G u).
{ eapply Yvb;[exact M|exact Dom|exact Byte|intros;apply Keys;now right|apply Keys;now left|intros;now rewrite Mem|exact Gs]. }
assert(Iu:Yee u parent previous bs pl rows n bo arr tx log builder msg fence first).
{ exact(YjZ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame(YPZ s child rec parent previous bs pl rows n bo arr tx log builder msg fence first Stack ltac:(lia)Saved(proj1 Joint))). }
assert(Bu:Yad u parent).
{ apply(YiV s u parent);[rewrite(f_equal(@globals _ _)Frame:globals u=globals(Yfn s parent previous));unfold Yfn;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|intros;unfold Yj;rewrite Mem;reflexivity|exact Buf]. }
assert(Cu:Ycr u bs tx msg fence first[(parent,previous)]).
{ eapply YfIg;[exact Chain| |exact Dom|exact Byte| |intros;now rewrite Mem|intros;now rewrite Mem].
- intros p r[E|[]];injection E as<- <-;exact Pk.
- intros k InK;apply Keys;right;exact InK. }
assert(Pu:Ycu u parent previous).
{ apply(Yns s u parent previous Pk Dom);[|intros;now rewrite Mem].
intros low(h&H&B);exists h;rewrite Keys by(right;now left);auto. }
assert(Fu:YuC u parent fence)by(unfold YuC,Yj;rewrite Mem;exact Floor).
pose proof(Y6Y u child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu(YT3 s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)Fu)as Sites.
pose proof Fr as(_&Roof&_);change(w2n parent+280<=2965299200)in Roof.
assert(Limit:w2n msg+176<=scratchStart).
{ destruct(proj1(proj1(proj1 Joint)))as(h&o&f&w&_&_&Cap&_&_&_&MF&FH&_).
change(w2n h<=scratchStart)in Cap;lia. }
assert(BankU:Ylj u parent previous).
{ apply(Yzo s u parent previous);[intros;unfold Yj;now rewrite Mem|exact Bank]. }
assert(Initial:YIo s u parent previous bs tx msg fence first).
{ refine(conj Ev(conj Cur(conj _(conj _(conj _ _))))).
- intros a H;now rewrite Mem.
- exact(YeO s(Yfn s parent previous)u _ _ _ _ _(proj1(YglW s parent previous bs tx msg fence first))
(Ya4 _ _ _ _ _ _ _ Frame)).
- intros;unfold Yj;now rewrite Mem.
- intros;unfold Yj;now rewrite Mem. }
refine(Ygld s last t _ _ _ _ _ _ _(eq_sym End)_).
refine(YgmN s bs tx msg fence first parent previous Low Gap Limit finish_body s u last kind result Mu Ki Kind At Fr Ev
ltac:(change(dimword 64)with 18446744073709551616;lia)_ Flow Dispatch).
intros p v o Which LocalSite Arm Ok;split.
2:{ intro Eq;subst o;exact(YgrD head s u v child parent previous rec p bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Joint(proj1 Stack)Fr Low Gap Parent Mu Ch Iu Bu SO View Pl Bo Gu Above Sites Off Size Which Arm Ahead Buf). }
assert(Zero:Yj u parent 216=Word(n2w 0))by(unfold Yj;rewrite Mem;exact(proj1 SO)).
refine(Ygr9 s u v _ _ _ _ _ _ _ Initial _).
destruct Which as[->| ->].
- exact(YgrB s u v child parent previous o bs pl rows n bo arr tx log buf msg fence first
Joint(proj1 Stack)Fr Low Gap Parent Mu Ch Iu Bu BankU Zero View Arm Ok).
- exact(YgrI head u v child parent previous o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Mu Fr Low Gap Above Ch Iu BankU Zero Pl Bo Gu Cu Pu(YT3 s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)Fu Arm Ok).
Qed.
End QbjF.
Module QbjG.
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
Import QaA QIx Qp6 QbWb Qar QY QdY QU QSK Qb4H QaD Qds QtH QkZ QQ Qac QJ7 QN.
Open Scope N_scope.
Local Opaque Yh evaluate.
Section RestoreRecords.
Context {F:Type}(bs pl rows n bo arr tx log buf msg fence first address:word 64)(lo:N).
Let builder:=BuilderKeyBuffer buf.
Let Live:=@Yg8 F bs pl rows n bo arr tx log buf address msg fence first lo.
Theorem YgsY(x ep:state 64 F):mapped x ->Live x ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->evaluate(QdY.epilogue_call,x)=(None,ep) ->Yfx x ep tx msg.
Proof.
intros M Lx Before After Low Ord Run.
destruct(Y9Q x ep(proj1 M)Run)as[Fr|(e&last&sw&Fe&Snap&ArgSnap&W&Stop&Fl)].
- exact(Ygw x ep tx msg Fr).
- refine(YgG x last ep tx msg _(Ygw last ep tx msg Fl)).
assert(Me:mapped e)by(change(mapped(Yl e));rewrite Fe;exact M).
destruct(YxU bs pl rows n bo arr tx log buf address msg fence first lo x e Fe Lx)as(prior& (rn&L&N&Cap&Dir&Hist&Rt&O&Ext&Cv) &Floor).
assert(Regs:YS bs pl rows n bo arr tx log builder fence first log YJ).
{ left;left;right;right;right;left;right;split;reflexivity. }
enough(Post:mapped last/\Yfx x last tx msg)by exact(proj2 Post).
clear Stop Fl.
induction W as[|w wv r u Wi IH Guard Nz Tick B Rr];[exact(conj Me(Ygw x e tx msg Fe))|].
destruct IH as(Mw&Records).
pose proof(YetR e w tx first log(n2w 0)address prior rn bs pl rows n bo arr builder msg fence first L
Me ltac:(lia)Ord Low Cap N Dir Hist Regs Before After Rt O Ext Cv Wi)as LiveW.
pose proof LiveW as(count&Lw&Count&CapW& (hp&outer&members&_&_&Outer& (_&OuterSlot&_&_&_&_&Jl&_) &_) &Targets&_).
assert(Rn:r=None).
{ destruct Rr as[->| ->];[reflexivity|exfalso;pose proof(YfT journal_body eq_refl _ _ _ B)as Flow;cbn in Flow;contradiction]. }
subst r.
split;[exact(YQ _ _ _ _ B Mw)|].
destruct(YapI w wv Guard Nz)as(snap&m&_&Found&Pos).
rewrite Count in Found;injection Found as<-.
destruct(YeLd(dec_clock w)u log count(proj1 Mw)Jl Count ltac:(lia)B)as(en&fin&rv&T&K&FrEn&FrU&Branch).
assert(Lt:w2n(count-n2w 1)%w<w2n count)by(rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n count);lia);change(w2n count-1<w2n count);lia).
destruct(Targets _ Lt)as(tab&key&old&Tab&Key&Val0&Known).
change(FLOOKUP(locals en)(strlit "t")=Some(Val(Yj w(Yg2 log(count-n2w 1)%w)0)))in T.
change(FLOOKUP(locals en)(strlit "key")=Some(Val(Yj w(Yg2 log(count-n2w 1)%w)8)))in K.
rewrite Tab in T;rewrite Key in K.
assert(Men:mapped en)by(change(mapped(Yl en));rewrite FrEn;exact Mw).
refine(YgG x w u tx msg Records _).
refine(YgG w fin u tx msg _(Ygw fin u tx msg FrU)).
refine(YgOj w en fin bs pl rows n bo arr tx log address builder msg fence first prior tab count key rv
LiveW FrEn Men _ T K _).
+assert(Mem:memory en=memory w)by exact(f_equal(@memory _ _)FrEn).
destruct Known as[(off&I&_&Sl)|[Eq|Rg]].
*left;exists off;split;[cbn in I|-*;tauto|unfold Yj;rewrite Mem;exact Sl].
*left;exists 32;split;[cbn;auto|unfold Yj;rewrite Mem,Eq,<-Outer;exact(proj2 OuterSlot)].
*now right.
+destruct Branch as[(At&Eval)|(At&Eval&Value)];[now left|right].
exists old;split;[unfold Ya;rewrite Value;change(Yj(dec_clock w))with(Yj w);now rewrite Val0|exact Eval].
Qed.
End RestoreRecords.
End QbjG.
Module QbjH.
Import Base Classical.
Import words.
Import panSem panProps.
Import HostMemory.
Import Qbb5 QbWV QbWW QbW5 QbXP Qty QY FrameIterationWork Qba QaF Qbx Qa1 Qcg QaI.
Import QbbB.
Open Scope N_scope.
Local Opaque evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YgsZ(head:S)msg bs tx fence first(Filter:S->S->Prop)cut(C G:S->Prop):Prop:=exists x y,Qbx.driver_prefix head x/\Yam Yap x=true/\
evaluate(YU,dec_clock x)=(None,y) /\Yam Yap y=true/\
cut<=clock y/\clock y<clock x/\C x/\G x/\C y/\G y/\
YvC(dec_clock x)msg bs/\Yf9(dec_clock x)tx/\
YoW bs tx msg fence first(dec_clock x) /\Yxm(dec_clock x) /\
~Yxm(dec_clock y) /\Filter(dec_clock x)y.
 
Lemma Ygsa(head:S)msg bs tx(FT FM FS FC:S->S->Prop)cut(C G:S->Prop)pl rows n bo arr log builder fence first:Yxm(dec_clock(Yc0 head)) ->YoW bs tx msg fence first(dec_clock(Yc0 head)) ->YvC head msg bs ->Yf9 head tx ->
(forall x,Qbx.driver_prefix head x ->cut<=clock x ->C x/\G x) ->
(forall x,Qbx.driver_prefix head x ->Yam Yap x=true ->cut<=clock x ->Yao x bs pl rows n bo arr tx log builder msg fence first) ->
(forall x y,Qbx.driver_prefix head x ->Yam Yap x=true ->cut<=clock x ->evaluate(YU,dec_clock x)=(None,y) ->Yam Yap y=true ->cut<=clock y ->YvC(dec_clock x)msg bs ->Yf9(dec_clock x)tx ->YoW bs tx msg fence first(dec_clock x) ->Yxm(dec_clock x) ->~YvC y msg bs ->FT(dec_clock x)y) ->
(forall x y,Qbx.driver_prefix head x ->Yam Yap x=true ->cut<=clock x ->evaluate(YU,dec_clock x)=(None,y) ->Yam Yap y=true ->cut<=clock y ->YvC(dec_clock x)msg bs ->Yf9(dec_clock x)tx ->YoW bs tx msg fence first(dec_clock x) ->Yxm(dec_clock x) ->~Yf9 y tx ->YgOY(dec_clock x)y tx ->FM(dec_clock x)y) ->
(forall x y,Qbx.driver_prefix head x ->Yam Yap x=true ->cut<=clock x ->evaluate(YU,dec_clock x)=(None,y) ->Yam Yap y=true ->cut<=clock y ->YvC(dec_clock x)msg bs ->Yf9(dec_clock x)tx ->YoW bs tx msg fence first(dec_clock x) ->Yxm(dec_clock x) ->~YoW bs tx msg fence first(dec_clock y) ->FS(dec_clock x)y) ->
(forall x y,Qbx.driver_prefix head x ->Yam Yap x=true ->cut<=clock x ->evaluate(YU,dec_clock x)=(None,y) ->Yam Yap y=true ->cut<=clock y ->YvC(dec_clock x)msg bs ->Yf9(dec_clock x)tx ->YoW bs tx msg fence first(dec_clock x) ->Yxm(dec_clock x) ->~Yxm(dec_clock y) ->FC(dec_clock x)y) ->forall u,Qbx.driver_prefix head u ->Yam Yap u=true ->cut<=clock u ->
~(YvC u msg bs/\Yf9 u tx/\YoW bs tx msg fence first(dec_clock u) /\Yxm(dec_clock u)) ->YgsZ head msg bs tx fence first FC cut C G \/YgYQ bs tx msg fence first head FS cut C G \/YgR4 head msg bs FT cut C G \/YgOa head tx FM cut C G.
Proof.
intros Init Base Seed Links States Tables CheckT CheckM CheckS CheckC u Prefix;induction Prefix as[|x y Trace IH On Run];intros Next Bound Missing.
- exfalso;apply Missing;split;[exact Seed|split;[exact(Y5T head(Yc0 head)tx eq_refl eq_refl eq_refl Links)|exact(conj Base Init)]].
- pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
destruct(YeL x On)as(w&_&_&Pos).
destruct(classic(YvC x msg bs/\Yf9 x tx/\YoW bs tx msg fence first(dec_clock x) /\Yxm(dec_clock x)))as[(Loc&Good&Saved&Matched)|No];[|exact(IH On ltac:(lia)No)].
pose proof(Qbx.prefix_next head x y Trace On Run)as To.
destruct(States x Trace ltac:(lia))as(Cx&Gx);destruct(States y To Bound)as(Cy&Gy).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(Y5T x(dec_clock x)tx eq_refl eq_refl eq_refl)in Good.
assert(Less:clock y<clock x)by lia.
destruct(classic(Yxm(dec_clock y)))as[Linked|BadLink].
2:{ left;exists x,y;refine(conj Trace(conj On(conj Run(conj Next(conj Bound(conj Less(conj Cx(conj Gx(conj Cy(conj Gy(conj Loc(conj Good(conj Saved(conj Matched(conj BadLink _))))))))))))))).
exact(CheckC x y Trace On ltac:(lia)Run Next Bound Loc Good Saved Matched BadLink). }
right;destruct(classic(YoW bs tx msg fence first(dec_clock y)))as[Sy|BadSaved].
2:{ left;destruct(YgYR bs tx msg fence first y BadSaved)as(rec&p&Edge&Lost).
pose proof(CheckS x y Trace On ltac:(lia)Run Next Bound Loc Good Saved Matched BadSaved)as Filter.
exists x,y,rec,p;exact(conj Trace(conj On(conj Run(conj Next(conj Bound(conj Less(conj Cx(conj Gx(conj Cy(conj Gy(conj Loc(conj Good(conj Saved(conj Filter(conj Edge Lost))))))))))))))). }
right;destruct(classic(YvC y msg bs))as[Here|Lost].
+right;assert(Bad:~Yf9 y tx)by(intro K;exact(Missing(conj Here(conj K(conj Sy Linked))))).
exists x,y;refine(conj Trace(conj On(conj Run(conj Next(conj Bound(conj Less(conj Cx(conj Gx(conj Cy(conj Gy(conj Good(conj Bad _)))))))))))).
pose proof(YgOZ(dec_clock x)y tx Good(YgOW y _ _ _ _ _ _ _ _ _ _ _ _(Tables y To Next Bound)Bad)Dom Byte)as Damage.
exact(conj Damage(CheckM x y Trace On ltac:(lia)Run Next Bound Loc Good Saved Matched Bad Damage)).
+left.
assert(Fail:exists ev,YF y ev/\~Yyi y ev msg bs).
{ apply NNPP;intro None;apply Lost;intros ev Active;apply NNPP;intro Bad;apply None;exists ev;auto. }
destruct Fail as(ev&Active&Bad).
exists x,y,ev;refine(conj Trace(conj On(conj Run(conj Next(conj Bound(conj Less(conj Cx(conj Gx(conj Cy(conj Gy(conj Loc(conj Active(conj Bad _))))))))))))).
split;[exact(CheckT x y Trace On ltac:(lia)Run Next Bound Loc Good Saved Matched Lost)|].
destruct(classic(YF x ev))as[A|N];[right|now left].
destruct(classic(Yj y ev 112=Yj x ev 112))as[Same|N];[right|now left].
destruct(Loc ev A)as(pm&addr&Slot&Field&Key&Place).
exists pm;split;[exact Slot|intro Eq;apply Bad].
exists pm,addr;exact(conj(eq_trans Same Slot)(conj(eq_trans Eq Field)(conj Key Place))).
Qed.
End QbjH.
Module QbjI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QNO QbXy QkL QbW4 Qij QGo Q0x QbY7 QbMY QDN Qar QT Qag Qe5 Qf5 QaJ QaF QaD Qgv QQ Qbk Qxn Qac Qah QoF QN Qgx Qae.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Local Opaque dispatcher.
Lemma Ygsb {F}(s pre y z u:state 64 F)ev bs pl rows n bo arr tx log buf address msg fence first lo exn:w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->mapped pre ->Yl z=Yl pre ->FLOOKUP(locals z)(strlit "err")=Some exn ->evaluate(Yv0,z)=(None,u) ->Yl y=Yl u ->YgSz s pre ev bs pl rows n bo arr tx log buf address msg fence first lo y.
Proof.
intros Before After M Z Err Call Y rec addr Fr Gap Clear Away Hand(Reg&Stack&Apart&Az).
assert(Mz:mapped z)by(change(mapped(Yl z));rewrite Z;exact M).
destruct(Yhz z u exn(proj1 Mz)Err Call)as(err&ls&last&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock z))in*.
assert(E:Yl entry=Yl pre)by exact Z.
assert(Fin:Yl y=Yl last)by exact(eq_trans Y End).
pose proof(cellP_data pre entry ev rec addr(memory s addr)(f_equal(@Yy _)E)
(conj Stack(conj Apart Az)))as(Sx&_&Ax).
pose proof Sx as((Ev&Cur&Empty&Pl) &Bank&_).
assert(Lo:scratchStart<=w2n rec).
{ destruct Pl as(b&sp&c&fp&top&_&_&_&_&_&_&_&T&_&Low&Ord&_).
destruct Bank as(b1&c1&t1&_&_&T1&Tr&_);rewrite T in T1;injection T1 as<-;lia. }
destruct(YnS entry last ev rec err v[strlit "ev"]ltac:(vm_compute;reflexivity)Mz Empty Ev Cur Fr Gap Arg Body)as(GEv&Keep).
destruct(YtI entry last ev rec err v Mz Empty Ev Fr Cur Lo Gap Arg Body)as(Keys&Words).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Be&_).
split;[|split;[|split;[|split]]].
- refine(YuG s last y _ _ _ _ _ Fin _).
refine(Yqf s entry last _ _ _ _ _(YuG s pre entry _ _ _ _ _ E Reg)_).
intros owns O;exists owns;split;[|auto].
pose proof O as(hp&_&_&_&Hp&Al&Max&_).
refine(Ytw entry last _ _ _ _ _ owns hp hp O _).
constructor;[exact Hp|unfold Yo;rewrite Keys by(apply in_or_app;left;cbn;tauto);exact Hp|exact Al|exact(conj(N.le_refl _)Max)|apply Keys;apply in_or_app;left;cbn;tauto|apply Keys;apply in_or_app;left;cbn;tauto|exact Dom|exact Be|].
intros loc EndA;apply Words;change(w2n hp<=scratchStart)in Max;lia.
- rewrite(f_equal(@memory 64 _)Fin:memory y=memory last),(Keep addr Hand);exact Ax.
- unfold YF;rewrite(f_equal(@globals 64 _)Fin:globals y=globals last),GEv by(cbn;auto);exact Ev.
- intros L Rows.
apply(YcN last y bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo L Before After Fin).
apply(Yfx9 bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo L Before After entry last YmF _(YcN pre entry _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After E Rows)Body).
+intros key In;apply Keys;apply in_or_app;now left.
+intros key In;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt")).
refine(Yar key allow _(YmF,entry)(proj1 Mz)_ _ _ Body);destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity.
+intros a Bound;apply Words;lia.
- intros ws item kb Cache.
refine(YcK last y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fin _).
refine(YxV ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first entry last _ _ Dom Be _(YcK pre entry _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E Cache)).
+intros key I;apply Keys;apply in_or_app;now left.
+exact(Yar _ _(proj1 ws_pointer_after_init) (Yi guestFn_frame_exception,entry)(proj1 Mz)eq_refl _ _ Body).
+intros q Bound;apply Words;lia.
Qed.
Lemma Ygsc {F}(s pre t y:state 64 F)ev bs pl rows n bo arr tx log buf address msg fence first lo:w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YrS pre t ev ->YgSz s t ev bs pl rows n bo arr tx log buf address msg fence first lo y ->YgSz s pre ev bs pl rows n bo arr tx log buf address msg fence first lo y.
Proof.
intros Before After Tail Post rec a Fr Gap Cls Away Hand Q.
destruct(Tail s bs tx msg fence first rec a Fr Gap Cls Away Q)as(W&Path).
destruct(Post rec a Fr Gap Cls Away Hand W)as(Reg&Eq&Ev&Rows&Cache).
refine(conj Reg(conj Eq(conj Ev(conj _ _)))).
- intros L Input;exact(Rows L(YHc pre t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path Input)).
- intros ws item kb Input;exact(Cache ws item kb(YHb pre t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path Input)).
Qed.
End QbjI.
Module QbjJ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCV QbXv QbXw QbY7 QNO QbXy QbXz QbY0 QTS QSP Qyq Qar Qx7 QT Qkh Qd2 Qes QZ Qap QbU Qbp QbK QaD Qgv Qbn QpP QdE Qk3 QQ QbO Qfb Qs5 Qab Qao QJ Qac Qah QN QG Qau Qxo Qf1 QYF QbRO QAs.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Ywp s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(YuH s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(Yu7 s bs pl rows n bo arr tx log buf address msg fence first lo).
Definition Ygsd(h:S)f0 ev:Prop:=exists u a site f args x p ls rt val z,YH ev/\w2n u+104<=w2n ev/\
Yex ev u a/\YeF ev u a/\cellP s ev u a(memory s a) /\
(f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of" \/f=strlit "get_account" \/f=strlit "is_account_alive") /\YN site f args/\
reached(before_mark Yb0(Yi f0))h site x/\Ctx ev u a x/\
QJ.entry_call x f args p ls rt/\evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) /\
(f=strlit "warm_address" ->~YFh(set_locals ls(dec_clock x))ev) /\
(f=strlit "warm_address" ->site=delegated_warm/\args=[Var Local(strlit "code_address")]) /\~Ctx ev u a z.
Lemma Ygse start h pre f0 r ev root stack rec tail l kb:
(f0=guestFn_op_call \/f0=guestFn_op_callcode) ->reached QG.entry_call start(Yi f0)h ->Yl h=Yl s ->evaluate(before_mark Yb0(Yi f0),h)=(r,pre) ->YaX r ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->mapped start ->Yad s ev ->Y8 s ->mapped s ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YjS s bs pl rows n bo arr tx log builder msg fence first ev ->
~YC3 s pre ev bs pl rows n bo arr tx log buf address msg fence first lo ->Ygsd h f0 ev.
Proof.
intros Kind Hit H Run Flow Before After M0 Buffer Arena M N X(ws&item&L0&Work&PW&Placed&Loc&Prefix&Gap0&Live)Init Bad.
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite H;exact M).
assert(Refund:forall x z,refund_path x z ->Data x ->Data z).
{ intros x z Path(R&C);split.
- intros L Input;exact(YHc x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q k Input;exact(YHb x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q k Input)). }
assert(Move:forall x z,Ypa x z ev ->Links ev x ->Links ev z).
{ intros x z(Heap&Slots&_) (DataX&aa&ak&Linked).
split;[exact(Refund x z(refund_memory x z Heap)DataX)|].
destruct Heap as(G&Dom&Byte&Low);exists aa,ak.
exact(YyR x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G)Dom Byte Low Slots). }
apply NNPP;intro None0;apply Bad.
assert(Every:forall u a,YH ev ->w2n u+104<=w2n ev ->Yex ev u a ->YeF ev u a ->cellP s ev u a(memory s a) ->LiveAt ev u a pre).
{ intros u a Fr Gap Cls Hand Cell.
enough(Ctx ev u a pre)as((Wa&Da&_) &_)by exact(conj Wa Da).
refine(YgSY s bs tx msg fence first ev u a Fr Gap Cls Hand(Links ev)Move h pre f0 r Kind Mh _ _ Run Flow).
- intros site f args Name Here x p ls rt v z Visit I0 Enter Body Good.
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
{ destruct(YgQ Yb0 _ _ _ _ _ _ _ _ Hit Visit Here)as(site' &Root&Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as(J&Bf&Ga);split.
- destruct(YXc start x z s ev u bs pl rows n bo arr tx log buf address msg fence first lo a site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2(proj2 J))(conj(proj1 J)(proj1(proj2 J))))as(Links&Wa&Da).
exact(conj Wa(conj Da Links)).
- exact(proj2(YFA start x z x site' ev u args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(conj(conj(proj1(proj2(proj1 J)))(fun _ _=>eq_refl))(conj Bf Ga))Enter Body Good)). }
assert(Fns:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of" \/f=strlit "get_account" \/f=strlit "is_account_alive").
{ destruct Name as[Name|Name];[apply Ymj in Name;cbn in Name|];intuition congruence. }
apply NNPP;intro Lost;apply None0.
assert(Cold:f=strlit "warm_address" ->~YFh(set_locals ls(dec_clock x))ev).
{ intros ->Key;apply Lost.
exact(Y4q s bs pl rows n bo arr tx log buf address msg fence first lo x z ev u a args p ls rt v(path_mapped _ _ _ _ Mh Visit)Fr Gap Cls Before After I0 Enter Body Good Key). }
assert(Site:f=strlit "warm_address" ->site=delegated_warm/\args=[Var Local(strlit "code_address")]).
{ intros ->.
assert(Handler:exists op,(op=241 \/op=242) /\YaA op=f0).
{ destruct Kind as[->| ->];[exists 241;split;[now left|reflexivity]|exists 242;split;[now right|reflexivity]]. }
destruct Handler as(op&Op&Fn);rewrite<-Fn in Visit.
refine(YgTO op h x site args Op Mh Visit Here _).
destruct(wmark(YgV op)site)eqn:Mk;[|reflexivity].
exfalso;apply(Cold eq_refl);apply(Y6t x ev ls Fr(proj2(proj2 I0))).
exact(YgTN op h ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr(YJT bs pl rows n bo arr tx log buf msg fence first s h ev rec H Arena(proj1 X)Init)site x args p ls rt Visit Here Mk Enter). }
destruct v as[[| | | |val|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Free:YeH f=true)by(destruct Fns as[->|[->|[->|[->| ->]]]];vm_compute;reflexivity).
exact(YjE(p,set_locals ls(dec_clock x))(proj1 Mx)(Yr4 x _ args p ls rt(proj1 Mx)Enter Free)_ _ Body ex eq_refl). }
exists u,a,site,f,args,x,p,ls,rt,val,z.
repeat first[assumption|split].
- split.
2:{ exact(proj2(rjbL_data s s h ev u(f_equal(@Yy _)H)
(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+split;[apply(Refund s h(YBX s h H));split;auto|].
exact(YOb s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init). }
split;[intros u a Fr Gap Cls Hand Cell;exact(proj1(Every u a Fr Gap Cls Hand Cell))|].
destruct(YaN _ _ _ N)as((Fr&Gap&_) &_).
destruct(proj1 Prefix)as(hp&Hp&_&Hi&_).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(High:scratchStart<=w2n(ev+n2w 88)%w).
{ change(scratchStart<=w2n ev)in Pf;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Own:Yed s ev(ev+n2w 88)%w).
{ destruct(proj1(proj1(proj2 X)))as(tab&keys&nodes&ord&max&size&stride&Name&_).
left;exists tab;split;[exact Name|now left]. }
destruct(Y6j s root stack ev rec tail l hp _ N X Hp Hi Own High)as(Cls&_&Cell).
destruct(YEw s root stack ev rec tail l hp N X Hp Hi _ Own High)as(_&Hand&_).
exact(proj2(Every rec _ Fr Gap Cls Hand Cell)).
Qed.
End Loss.
End QbjJ.
Module QbjK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbdp Qbdr QTF QbVu QbVz Qx7 QT QaJ Qbp QaF QQ Qbk Qai QfZ QJ Qac Qah Qaa QN QG Qks Qau QbW2 QbW1 QaN Q7E QbW0.
Open Scope N_scope.
Local Opaque evaluate Yh dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Definition Ygsf(f:decl 64) (h t:S) (r:option(result 64))ev:Prop:=exists pre en mid value u target,r=Some(panSem.Return value) /\
evaluate(before_mark Yb0(Yi f),h)=(None,pre) /\
caller_path Yb0 target u(Yi f)h/\Yy pre=Yy u/\YEx u en/\
Yy en=Yy pre/\YF en ev/\
reached(Yi f)h Ybo en/\
evaluate(Ybo,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) /\
Yl t=Yl mid/\Y8 en/\YgNe en/\~YgNj h pre ev.
Lemma Ygsg input ctxt s0 k lower d u f h t r ev:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA d ->evaluate(YA,d)=(None,u) ->lower<=clock u ->
(f=guestFn_op_call \/f=guestFn_op_callcode) ->mapped h ->YF h ev ->reached YA d(Yi f)h ->
((exists v,r=Some(panSem.Return v) /\YHF t) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->Ygg1 f h t r ev(fun _=>False) ->Ygsf f h t r ev.
Proof.
intros D start U P Site Run Time Kind M Ev Local Exit Path.
assert(Flow:(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)).
{ destruct Exit as[(v&E&_)|E];[left;now exists v|now right]. }
assert(Ga:forall en,reached(Yi f)h Ybo en ->Y8 en).
{ intros en Reach.
pose proof(Yn _ _ _ _ _ _ Local Reach)as At.
refine(Ywe input ctxt s0 k lower en D U P(Yn _ _ _ _ _ _ Site At)_).
pose proof(Ywm _ _ _ _ At)as Le;rewrite Run in Le;exact(N.le_trans _ _ _ Time Le). }
destruct(YggH f h t r ev Kind M Flow Ga Path)as(pre&m&Exec& (target&Path0) &Data& (en&mid&value& -> &Reach&A&En&Gen&End&Addr) &Geo).
destruct Exit as[(v&_&Bad)|(ex&E)];[|discriminate E].
destruct(Geo en Reach En)as(rec&Fr&Gap&Ar).
exists pre,en,mid,value,m,target;refine(conj eq_refl(conj Exec(conj Path0(conj Data(conj Addr _)))));refine(conj(eq_trans En(eq_sym Data))(conj A(conj Reach(conj Gen(conj End(conj(Ga en Reach)_)))))).
enough(YgNe en)as Loss.
{ split;[exact Loss|].
destruct Loss as(en' &msg&_&_&_&NoRows).
intro Rows;apply NoRows;exact(YgNi _ _ _ _ _ _ Exec Reach Data(eq_trans En(eq_sym Data))Addr(YgNl h pre m ev f target Kind M Fr Ev Path0 Rows)). }
apply(YgNg input ctxt s0 k lower d u en D U P Site Run Time(Yn _ _ _ _ _ _ Local Reach)).
apply NNPP;intro No.
refine(YgNb input ctxt s0 k en mid ev rec[]D(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ Local Reach))A(Ga en Reach)Ar(conj Fr(conj Gap _)) (or_intror No)Gen(YgNY t mid(f_equal(@Yy _)End)Bad)).
intros a I;inversion I.
Qed.
End QbjK.
Module QbjL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbjK QbW2 QbY7 Qyq Qty Qar Qx7 QT Qbp QgB Qbk QN Qea.
Open Scope N_scope.
Local Opaque evaluate Yh dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Section Paid.
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Definition paid_ready(h pre:S)ev:Prop:=YdR pre bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\
Yb1 pre tx/\Yf9 pre tx/\current_key h pre ev bs.
Lemma Ygsh start kb f(h pre t:S)r ev:storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->evaluate(before_mark Yb0(Yi f),h)=(None,pre) ->YC3 s pre ev bs pl rows n bo arr tx log buf address msg fence first lo ->Ygsf f h t r ev ->~paid_ready h pre ev.
Proof.
intros(ws&item&L&_&_&_&_&_&_&Rows)Exec(_&Carry&_)
(x&en&mid&value&u&target&_&Ex&_&_&_&_&_&_&_&_&_&_&Miss)
(Ix&Order&Links&Key).
rewrite Exec in Ex;injection Ex as<-.
destruct(Y4d pre bs pl rows n bo arr tx log buf address msg fence first lo L(Carry L Rows)Ix Order Links)as(Tables&J).
apply Miss;exists bs,pl,rows,n,bo,arr,tx,log,(BuilderKeyBuffer buf),msg,fence,first;auto.
Qed.
End Paid.
End QbjL.
Module QbjM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qhe QPh QbW0 QbfQ Qee QCu QY QT Qci QcR QaJ QaF Qvc QbS Qbk Qai QdG QAZ Qaf QJ Qaa QN QG Qks.
Open Scope N_scope.
Local Opaque evaluate Yh dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Theorem Ygsi input ctxt s0 k lower d u s:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA d ->evaluate(YA,d)=(None,u) ->lower<=clock u ->reached YA d Ybo s ->YgNe s ->YAb s ->False.
Proof.
intros D start U P Site Run Time R(en&msg&Context0&_)Rows.
pose proof Context0 as(entry&child&cr&a&final&out&Path&Ret&Local&Frame&Act&Cur&Fr&Lo&Gap&Full&At&Busy&Own&High&Order&Miss& (hp&Heap) &Jr&site&Here&Cm&Args&Cells).
pose proof(Yn _ _ _ _ _ _ R(Yn _ _ _ _ _ _ Path Local))as Nested.
pose proof(Yn _ _ _ _ _ _ Site Nested)as Pro.
destruct(evaluate(prologue,en))as[res fin]eqn:Whole.
pose proof(N.le_trans _ _ _ Time(Ya6 _ _ _ _ _ _ _ _ Nested Run Whole))as Cut.
apply Miss.
assert(Ev:YF en child)by(unfold YF;rewrite(f_equal globals Frame:globals en=globals entry);exact Act).
assert(Ptr:Yj en child 112=Word msg)by(unfold Yj;rewrite(f_equal memory Frame:memory en=memory entry);exact At).
destruct Rows as(bs&pl&rows&n&bo&arr&tx&log&builder&anchor&fence&first&sender&recipient&
(Tables&Ix&Fld&Links) &Log&From&To&A&B).
pose proof(Yse s en _ _ _ _ _ _ _ _ _ _ _ _ hp hp Tables Ix Fld Links Heap)as Live.
assert(Lift:forall key,Ycv bs tx anchor fence first s key ->Ycv bs tx anchor fence first en key).
{ intros key[K|K];[now left|right].
refine(Yca s en _ _ _ _ _ _ _ K).
intros X Y;exact(proj1(Yxy s en bs tx anchor fence first hp hp Heap X Y)). }
destruct(Args sender recipient From To)as(Send&Recv).
intros p caller args body ls rt Seen Call Enter outcome t Eval Flow.
destruct(Ygiw input ctxt s0 k lower en res fin child msg bs pl rows n bo arr tx log builder anchor fence first sender recipient
D U P Pro Whole Cut Ev Fr Ptr Live(eq_trans Jr Log)
(eq_trans(Cells 16 ltac:(lia))Send) (eq_trans(Cells 32 ltac:(lia))Recv)
(Lift sender A) (Lift recipient B)p caller args body ls rt Seen Call Enter outcome t Eval Flow)as(_&_&Keep).
refine(Keep a High _).
intros w y rv Hit Exit.
pose proof(YbN _ _ _ _ _ _ _ _ _ Seen Call Enter)as Move.
assert(C0:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YP _ _(YP _ _ C0 _ _ Pro)_ _ Seen)as Cx.
assert(E:body=Yi guestFn_move_ether)by(rewrite(Qci.entry_body caller _ _ _ _ _ Cx Enter);reflexivity).
rewrite E in Move.
pose proof(Yn _ _ _ _ _ _ Move Hit)as Read.
exact(Yfvi input ctxt s0 k en w y rv a lower D U P(N.le_trans _ _ _ Cut(Ya6 _ _ _ _ _ _ _ _ Read Whole Exit))Pro Read High Order Exit).
Qed.
End QbjM.
Module QbjN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbjK QbjM QbfI QbfQ QbY7 Qyq Qty Qar Qx7 QT QaJ Qap Qbp QaF QgB QQ Qai QJ Qaa QN QG Qea.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Section Paid.
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Definition Ygsj(h pre:S)ev:Prop:=YdR pre bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\
Yb1 pre tx/\Yf9 pre tx/\YgjQ h pre ev bs tx msg fence first.
Lemma Ygsk input ctxt s0 k lower d out kb f(h pre t:S)r ev:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA d ->evaluate(YA,d)=(None,out) ->lower<=clock out ->reached YA d(Yi f)h ->
(f=guestFn_op_call \/f=guestFn_op_callcode) ->mapped h ->YH ev ->YF h ev ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->evaluate(before_mark Yb0(Yi f),h)=(None,pre) ->YC3 s pre ev bs pl rows n bo arr tx log buf address msg fence first lo ->Ygsf f h t r ev ->~Ygsj h pre ev.
Proof.
intros D start U P Site Call Time Local K Mh Fr Eh(ws&item&L&_&_&_&_&_&_&Rows)Exec(_&Carry&_)
(x&en&mid&value&u&target&_&Ex&Path&Data&Addr&En&_&Reach&_&_&_&Gap&_)
(Ix&Order&Links&Key).
rewrite Exec in Ex;injection Ex as<-.
destruct(Y4d pre bs pl rows n bo arr tx log buf address msg fence first lo L(Carry L Rows)Ix Order Links)as(Tables&J).
refine(Ygsi input ctxt s0 k lower d out en D U P Site Call Time(Yn _ _ _ _ _ _ Local Reach)Gap _).
refine(Y3j _ _ _ _ _ _ Exec Reach Data En Addr _).
exact(YYv h pre u ev f target bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first K Mh Fr Eh Path Tables J Key).
Qed.
End Paid.
End QbjN.
Module QbjO.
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
Import Qjh QbI QaB QcI QGo Qjp Q1O Qbbe QT QU Qbig Qav Qan Qd6 QQ QbS Qc5 Qab Qai QbJ QJ Qb8 Qac Qfc QgG QnS Qaa QN Qaq Qqq QG Qae Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Parameters SourceSemantics.
Lemma Ygsl {F}(x y:state 64 F)ws item kb bs pl rows n bo arr tx log builder msg fence first hp stop:YbG x ws item kb bs pl rows n bo arr tx log builder msg fence first ->Yo x hp ->Yo y stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yz ->
(forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->memaddrs y=memaddrs x ->be y=be x ->(forall a,w2n a+8<=w2n hp ->memory y a=memory x a) ->YbG y ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros C H Ptr Al Bounds Keys D B Keep.
pose proof C as((h&H0&_&_&Low&Ready) &Apart&KeyBuf&top&old&fresh&warm&Layout&Sep).
pose proof Layout as(Ht&_&_&BT&TF&FM&MF&FH&_).
unfold Yo in H,H0,Ht;rewrite H in H0,Ht;injection H0 as<-;injection Ht as<-.
split.
+exists stop;refine(conj Ptr(conj Al(conj(proj2 Bounds)(conj Low _)))).
refine(Yiz x y hp stop ws item Ready(proj1 Bounds) (Keys(strlit "ws")ltac:(discriminate))D B _).
intros base len a R W;apply Keep.
pose proof(Yk3 x hp ws item Low Ready base len R);unfold YB in W;lia.
+split;[exact Apart|split;[exact KeyBuf|exists stop,old,fresh,warm;split;[|exact Sep]]].
refine(YqZ x y bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm
Layout Ptr Al Bounds(Keys(strlit "bs")ltac:(discriminate)) (Keys(strlit "ts")ltac:(discriminate))D B _).
intros a Cell;apply Keep;exact(Ytc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout a Cell).
Qed.
Local Abbreviation final_account:= (panLang.Return(Var Local(strlit "a"))).
Local Abbreviation empty_test:= (If Yqz Ygj panLang.Skip).
Theorem Ygsm input ctxt s0 k lower sys s t ws item kb bs pl rows n bo arr tx log builder msg fence first key ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=fun x=>YbG x ws item kb bs pl rows n bo arr tx log builder msg fence first in
let main:=Yi guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yi guestFn_get_account)s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->G s ->Yba start ws ->w2n YG<=w2n bs ->Ye6 s tx 8 20 key ->Ye6 s bs 72 20 key ->Ya s(strlit "addr")key ->evaluate(Yi guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->G t.
Proof.
intros D start G main Map Sys Path U P Tables Work Sponge Phase Block Addr Run Time.
pose proof(Qaa.Yn _ _ _ _ _ _ Sys Path)as Root.
pose proof(path_mapped _ _ _ _ Map Root)as Ms.
assert(Same:forall a b,Yl b=Yl a ->G a ->G b).
{ intros a b E;exact(YcK a b ws item kb bs pl rows n bo arr tx log builder msg fence first E). }
assert(Optional:forall en last v,reached(Yi guestFn_get_account)s(Yi guestFn_get_account_optional)en ->Yl en=Yl s ->
(forall m,Ya s(strlit "addr")m ->Ya en(strlit "addr")m) ->G en ->evaluate(Yi guestFn_get_account_optional,en)=(Some(panSem.Return v),last) ->G last).
{ intros en last v At E Ad GE Get.
pose proof(YnK s en tx 8 20 key E Phase)as Tx.
pose proof(YnK s en bs 72 20 key E Block)as Bs.
pose proof(Ya6 _ _ _ _ _ _ _ _ At Run Get)as Cut.
exact(YgaQ input ctxt s0 k sys en last v lower ws item kb bs pl rows n bo arr tx log builder msg fence first
D Sys(Qaa.Yn _ _ _ _ _ _ Path At)U P Get ltac:(lia)Work Sponge key Tx Bs(Ad _ Addr)GE). }
pose proof(reached_root(Yi guestFn_get_account)s)as Visit.
rewrite Yv1 in Visit,Run.
destruct(YeS _ _ _ _ _ _ _ _ _ _ Visit Run)as(vs&body&ls&rt&value&mid&last&Args&Lookup&Read&Get&Post&Tail&Frame&_).
pose proof Lookup as Look0;rewrite(proj1 Ms)in Look0.
destruct(Yd2 _ _ _ _ _ _ _ _ optional_decl_k Look0)as(m0& -> &Lm& ->).
assert(Tm:G mid).
{ apply(Optional _ mid value Read eq_refl);[|exact(Same s(set_locals ls(dec_clock s))eq_refl Tables)|exact Get].
intros m Hm;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Hm;change(FLOOKUP(locals s)(strlit "addr"))with(eval s(loc "addr"))in Hm.
rewrite Hm in Args;injection Args as Em;subst m0;unfold Ya;cbn[set_locals locals];exact Lm. }
set(b:=set_var(strlit "a")value(set_locals(locals s)mid))in*.
assert(Tb:G b)by exact(Same mid b eq_refl Tm).
destruct(YaD empty_test final_account b last ret eq_refl Tail)as(u&Test&End).
apply(Same u t(eq_trans Frame(YjL _ _ _ _ End))).
destruct(Yqs _ _ _ _ Test)as[(bit&Cond&Nonzero&Empty)| ->];[|exact Tb].
assert(At:reached(Yi guestFn_get_account)s Ygj b).
{ refine(reached_child _ _ empty_test b _ _(reached_child _ _ _ _ _ _ Post(seq_left_run _ _ _))_).
pose proof(branch_run Yqz Ygj panLang.Skip b bit Cond)as Edge.
destruct(bool_decide(bit=n2w 0))eqn:Zero;[apply bool_decide_spec in Zero;contradiction|exact Edge]. }
pose proof Tb as(_&_&_&hp&os&fs&warm& (H&A&Hi&BT&TF&FM&MF&FH&_) &_).
pose proof(Qaa.Yn _ _ _ _ _ _ Root At)as Site.
destruct(Ygrl start b u hp Map(Yae _ _ _ D)Site H A Hi ltac:(lia)Empty)as(next&Alloc&Keys).
destruct Alloc as[_ Pt Al Span BG TG Dom By Keep].
exact(Ygsl b u ws item kb bs pl rows n bo arr tx log builder msg fence first hp next Tb H Pt Al Span(Ygaw b u(path_mapped _ _ _ _ Map Site)Empty)Dom By Keep).
Qed.
End QbjO.
Module QbjP.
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
Import Qjh QbI QaB Q1O Qbbl QDN QT QU Qbig Qav Qan Qr8 QaD QQ QbS Qc5 Qab Qai QbJ QJ Qac Qfc QgG QnS Qaa QN Qqq QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Local Abbreviation final_account:= (panLang.Return(Var Local(strlit "a"))).
Local Abbreviation empty_test:= (If Yqz Ygj panLang.Skip).
Theorem Ygsn input ctxt s0 k lower sys s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout key ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=fun x=>Ybw x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout in
let main:=Yi guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yi guestFn_get_account)s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->G s ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n YG<=w2n bs ->Ye6 s tx 8 20 key ->Ye6 s bs 72 20 key ->Ya s(strlit "addr")key ->evaluate(Yi guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->G t.
Proof.
intros D start G main Map Sys Path U P Tables B After Sponge Phase Block Addr Run Time.
pose proof(Qaa.Yn _ _ _ _ _ _ Sys Path)as Root.
pose proof(path_mapped _ _ _ _ Map Root)as Ms.
assert(Same:forall a b,Yl b=Yl a ->G a ->G b).
{ intros a b E;exact(YcN a b bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout B After E). }
assert(Optional:forall en last v,reached(Yi guestFn_get_account)s(Yi guestFn_get_account_optional)en ->Yl en=Yl s ->
(forall m,Ya s(strlit "addr")m ->Ya en(strlit "addr")m) ->G en ->evaluate(Yi guestFn_get_account_optional,en)=(Some(panSem.Return v),last) ->G last).
{ intros en last v At E Ad GE Get.
pose proof(YnK s en tx 8 20 key E Phase)as Tx.
pose proof(YnK s en bs 72 20 key E Block)as Bs.
pose proof(Ya6 _ _ _ _ _ _ _ _ At Run Get)as Cut.
exact(YgaZ input ctxt s0 k en last v lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout
D(Qaa.Yn _ _ _ _ _ _ Root At)U P Get ltac:(lia)Sponge B After key Tx Bs(Ad _ Addr)GE). }
pose proof(reached_root(Yi guestFn_get_account)s)as Visit.
rewrite Yv1 in Visit,Run.
destruct(YeS _ _ _ _ _ _ _ _ _ _ Visit Run)as(vs&body&ls&rt&value&mid&last&Args&Lookup&Read&Get&Post&Tail&Frame&_).
pose proof Lookup as Look0;rewrite(proj1 Ms)in Look0.
destruct(Yd2 _ _ _ _ _ _ _ _ optional_decl_k Look0)as(m0& -> &Lm& ->).
assert(Tm:G mid).
{ apply(Optional _ mid value Read eq_refl);[|exact(Same s(set_locals ls(dec_clock s))eq_refl Tables)|exact Get].
intros m Hm;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Hm;change(FLOOKUP(locals s)(strlit "addr"))with(eval s(loc "addr"))in Hm.
rewrite Hm in Args;injection Args as Em;subst m0;unfold Ya;cbn[set_locals locals];exact Lm. }
set(b:=set_var(strlit "a")value(set_locals(locals s)mid))in*.
assert(Tb:G b)by exact(Same mid b eq_refl Tm).
destruct(YaD empty_test final_account b last ret eq_refl Tail)as(u&Test&End).
apply(Same u t(eq_trans Frame(YjL _ _ _ _ End))).
destruct(Yqs _ _ _ _ Test)as[(bit&Cond&Nonzero&Empty)| ->];[|exact Tb].
assert(At:reached(Yi guestFn_get_account)s Ygj b).
{ refine(reached_child _ _ empty_test b _ _(reached_child _ _ _ _ _ _ Post(seq_left_run _ _ _))_).
pose proof(branch_run Yqz Ygj panLang.Skip b bit Cond)as Edge.
destruct(bool_decide(bit=n2w 0))eqn:Zero;[apply bool_decide_spec in Zero;contradiction|exact Edge]. }
pose proof Tb as(_& (_&_&_&_&_& (hp&os&fs&ws&H&A&Hi&BT&TF&FM&MF&FH&_) &_) &_).
pose proof(Qaa.Yn _ _ _ _ _ _ Root At)as Site.
destruct(Ygrl start b u hp Map(Yae _ _ _ D)Site H A Hi ltac:(lia)Empty)as(next&Alloc&Keys).
exact(YwG b u hp next bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout Tb Alloc(fun k I=>Ygaw b u(path_mapped _ _ _ _ Map Site)Empty k
ltac:(destruct I as[<-|[<-|[<-|[]]]];discriminate))B After).
Qed.
End QbjP.
Module QbjQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import ListNotations.
Import Qjh Q1y QbEt QkL QbW4 QbMX QGo Q0x Qjp Qhe QbVB QHV QbgP Qee QbjO QbjP Qbfg QbgQ QDN QY QT Qkd Qan Qr8 QZ Qaj QnW QaD QgB QaU Qqv QdE QdV QQ Qvv Qa6 QbO Qfq Qab Qai QJ QaV Qb8 Qaa QN QkC QG QEL Qea.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Parameters SourceSemantics.
Theorem Ygso input ctxt s0 k sys h t r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target floor kbuf address lo items ws item kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let body:=Yi guestFn_op_selfbalance in
reached QG.entry_call start main sys ->reached main sys body h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yak bs tx ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->nested_frames root stack((ev,rec)::tail) ->
(w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w) ->Yj h ev 112=Word cm ->Yj h cm 32=Word target ->Ycv bs tx msg fence first h target ->Yb1 h tx ->Yba start ws ->let P:=fun s=>YbG s ws item kb bs pl rows n bo arr tx log builder msg fence first/\
Ybw s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items/\
YeT h s bs tx msg fence first/\rj_inv h ev rec tail l bs tx msg fence first s/\
Yet s bs pl rows n bo arr tx log builder msg fence first/\
exists a b,Ydc s bs pl rows n bo arr tx log builder msg fence first ev a b in
P h ->evaluate(body,h)=(r,t) ->Yaf r ->P t.
Proof.
intros D start main body Sys At U V Time Floor Order Before After N Lim C Target TK Fields Work P Live Run End.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR _ _ _ D)]).
pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
destruct(YaN _ _ _ N)as((Fr&Gap&_) &_).
pose proof Live as(_&_&_&J0&Ix0&_).
refine(YgnD body h h t ev cm target r P(reached_root _ _)
(path_mapped _ _ _ _ M Root)Fr Lim C Target _ _ _ _ Live Run End).
- intros x(_&_&_&J&_);exact(proj1(proj1(proj1(proj1 J)))).
- intros x y F(Cc&Rows&Rec&J&Ix&a&b&L).
pose proof(proj1(proj1(proj1 J)))as St.
split;[exact(YcK x y ws item kb bs pl rows n bo arr tx log builder msg fence first F Cc)|].
split;[exact(YcN x y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After F Rows)|].
split;[exact(YuG h x y _ _ _ _ _ F Rec)|].
exact(conj(Yjq x y h root stack ev rec tail l bs tx msg fence first N F J)
(conj(proj2(YjZ x y ev rec bs pl rows n bo arr tx log builder msg fence first F(conj St Ix)))
(ex_intro _ a(ex_intro _ b(proj2(Yik x y ev rec bs pl rows n bo arr tx log builder msg fence first a b F(conj St L))))))).
- intros stmt x y o fuel Check Mx(Cc&Rows&Rec&J&Ix&a&b&L)Call Flow.
pose proof(proj1(proj1(proj1 J)))as St.
split;[exact(Yfx7 ws item kb bs pl rows n bo arr tx log builder msg fence first stmt x y ev rec fuel o Check Mx Fr St Call Flow Cc)|].
split;[exact(YfgJ stmt x y ev rec fuel o bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Check Mx Fr St Call Flow Before After Rows)|].
split;[exact(YgNp stmt h x y ev rec fuel o _ _ _ _ _ Check Mx Fr St Call Flow Rec)|].
exact(conj(Ytp x y h root stack ev rec tail l bs tx msg fence first stmt fuel o Check Mx N J Call Flow)
(conj(proj2(YqR stmt x y ev rec fuel o bs pl rows n bo arr tx log builder msg fence first Check Mx Fr(conj St Ix)Call Flow))
(ex_intro _ a(ex_intro _ b(proj2(Ysr stmt x y ev rec fuel o bs pl rows n bo arr tx log builder msg fence first a b Check Mx Fr(conj St L)Call Flow)))))).
- intros en z v Site(mid&Fee&Eq)Key(Cc&Rows&Rec&J&Ix&a&b&L)Get.
pose proof(Yn _ _ _ _ _ _ At Site)as Visit.
pose proof(YaO _ _ _ _ Visit)as T;rewrite Get in T;cbn[snd]in T.
destruct(YeX en ev rec(proj1(proj1 J)))as(sp&Sp&Low&Cap).
destruct TK as[Sep|TK].
{ assert(Mode:Yd6 en bs tx target).
{ destruct Sep as[Lo|Hi];[exact(YoS en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left]. }
destruct(Yf5 en bs tx target(proj2(proj2(proj1 Ix)))Mode)as(Kp&Kb).
split;[exact(Yfx5 input ctxt s0 k sys en z v lower ws item kb bs pl rows n bo arr tx log builder msg fence first
D Sys Visit U V Get(N.le_trans _ _ _ Time T)Work Floor target Kp Kb Key Cc)|].
split;[exact(YgLt input ctxt s0 k en z v lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items
D(Yn _ _ _ _ _ _ Sys Visit)U V Get(N.le_trans _ _ _ Time T)Floor Before After target Kp Kb Key Rows)|].
destruct(Y6T input ctxt s0 k en z v lower ev rec bs pl rows n bo arr tx log builder msg fence first D(Yn _ _ _ _ _ _ Sys Visit)U V Get(N.le_trans _ _ _ Time T) (proj1(proj1 J)) (proj1 L)Floor target Kp Kb Key)as(Reg&High).
split;[exact(Yqf h en z _ _ _ _ _ Rec Reg)|].
split;[exact(YNN input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D(Yn _ _ _ _ _ _ Sys Visit)U V Get(N.le_trans _ _ _ Time T)N J(proj1 L)Floor target Kp Kb Key Sp Low Cap)|].
destruct(Yfb2 input ctxt s0 k sys en z target v ev sp lower bs pl rows n bo arr tx log builder msg fence first a b D
Sys Visit U V Time Floor Order Ix Key Mode Fr L Sp ltac:(lia)Get)as(I&Lz).
split;[exact I|now exists a,b]. }
assert(FieldsE:Yb1 en tx).
{ apply(YhK h en tx Fields).
intros spec I;pose proof(YCz spec I)as Small.
pose proof(proj1(proj1 Ix0))as(hp&_&_&_&_&_&Max&_&Tf&Fm&Mf&Fh&_).
change(w2n hp<=scratchStart)in Max.
unfold Yj;rewrite(f_equal(@memory 64 _)Eq:memory en=memory mid).
apply(proj2(proj2(Ytj YtF h mid ev rec 2%nat None eq_refl(path_mapped _ _ _ _ M Root)Fr(proj1(proj1(proj1 J0)))Fee Logic.I))).
rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
pose proof(YR6 h en bs tx msg fence first target Rec TK)as KeyE.
destruct(Ylf en bs tx msg fence first target KeyE(proj2(proj2(proj1 Ix))))as(Kp&Kb).
destruct(Ygkf input ctxt s0 k sys en z target v ev sp lower bs pl rows n bo arr tx log builder msg fence first a b
D Sys Visit U V Time Floor Order Ix Key Kp Kb FieldsE Fr L Sp ltac:(lia)Get)as(Iz&Linked&_&Protected&Pass&Marks&Words).
pose proof(YgnC en z h root stack ev rec tail l bs tx msg fence first sp N J Sp Low Cap Protected Pass Words)as Jz.
split;[exact(Ygsm input ctxt s0 k lower sys en z ws item kb bs pl rows n bo arr tx log builder msg fence first target v
D M Sys Visit U V Cc Work Floor Kp Kb Key Get ltac:(lia))|].
split;[exact(Ygsn input ctxt s0 k lower sys en z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items target v
D M Sys Visit U V Rows Before After Floor Kp Kb Key Get ltac:(lia))|].
split;[refine(Yqf h en z _ _ _ _ _ Rec _);intros owns O;exists owns;exact(conj(Pass owns O)(fun _ _ I=>I))|].
exact(conj Jz(conj Iz Linked)).
Qed.
End QbjQ.
Module QbjR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjt QkL QbW4 QGo QbVb Qjp QbjQ Qee QbMY QDN QY QT Qan Qr8 QaJ Qaj QaD QaU Qqv QdE QQ Qa6 QbO Qfq Qab Qai Qce QJ Qb8 Qac Qaa QN QG Qea.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Parameters SourceSemantics.
Theorem Ygsp input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target a b floor kbuf address lo items ws item kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let body:=Yi guestFn_op_selfbalance in
reached QG.entry_call start main sys ->reached main sys YA s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yak bs tx ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->nested_frames root stack((ev,rec)::tail) ->
(w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w) ->Yj s ev 112=Word cm ->Yj s cm 32=Word target ->Ycv bs tx msg fence first s target ->Yb1 s tx ->scratchStart<=w2n rec ->rj_inv s ev rec tail l bs tx msg fence first s ->Yet s bs pl rows n bo arr tx log builder msg fence first ->Ydc s bs pl rows n bo arr tx log builder msg fence first ev a b ->Yba start ws ->YbG s ws item kb bs pl rows n bo arr tx log builder msg fence first ->Ybw s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->eval s Yaq=Some(ValWord(n2w 71)) ->evaluate(YA,s)=(None,t) ->YbG t ws item kb bs pl rows n bo arr tx log builder msg fence first/\
Ybw t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items.
Proof.
intros D start main body Sys At U V Time Floor Order Before After N Lim C Target TK Fields Lo J Ix L Work Prefix Rows Fetch Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys At))as Ms.
destruct(YaN _ _ _ N)as((Fr&Gap&_) &_).
pose proof(proj1(proj1(proj1 J)))as St.
assert(Both:forall h y r,reached main sys(Yi guestFn_op_selfbalance)h ->Yl h=Yl s ->evaluate(Yi guestFn_op_selfbalance,h)=(r,y) ->Yaf r ->Ya5 y ev rec/\YbG y ws item kb bs pl rows n bo arr tx log builder msg fence first/\
Ybw y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items).
{
intros h y r Site Eq Run Good.
destruct(Ygc s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq(conj N(conj J(conj(conj St L)Ix))))as(_& (X&R&_) & (_&Lh) &Ih).
pose proof(YcN s h bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Eq Rows)as Bh.
assert(Mem:memory h=memory s)by exact(f_equal(@memory 64 _)Eq).
assert(Ch:Yj h ev 112=Word cm)by(unfold Yj;rewrite Mem;exact C).
assert(Th:Yj h cm 32=Word target)by(unfold Yj;rewrite Mem;exact Target).
assert(RegH:YeT s h bs tx msg fence first).
{ refine(YuG s s h _ _ _ _ _ Eq _);intros owns T;exists owns;auto. }
assert(FieldsH:Yb1 h tx).
{ apply(YhK s h tx Fields);intros;unfold Yj;now rewrite Mem. }
pose proof(YcK s h ws item kb bs pl rows n bo arr tx log builder msg fence first Eq Prefix)as Cache.
assert(Id:YeT h h bs tx msg fence first)by(intros owns Q;exists owns;auto).
destruct(Ygso input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target floor kbuf address lo items ws item kb
D Sys Site U V Time Floor Order Before After N Lim Ch Th(Ylu bs tx msg fence first s h target RegH TK)FieldsH Work(conj Cache(conj Bh(conj Id(conj(conj X(conj R(fun a _=>eq_refl)))(conj Ih(ex_intro _ a(ex_intro _ b Lh)))))))Run Good)as(Cy&By&_&Jy&_).
exact(conj(proj1(proj1(proj1 Jy)))(conj Cy By)). }
split.
- refine(YgMc main sys s t 71 ev rec ws item kb bs pl rows n bo arr tx log builder msg fence first(or_introl eq_refl)At Fetch Ms Fr Lo Gap _ Call).
intros h y r S E R G;destruct(Both h y r S E R G)as(A&C0&_);exact(conj A C0).
- refine(YfxB main sys s t root stack ev rec tail 71 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items(or_introl eq_refl)At Fetch Ms N Lo Before After _ Call).
intros h y r S E R G;destruct(Both h y r S E R G)as(A&_&B);exact(conj B A).
Qed.
End QbjR.
Module QbjS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QkL Qjp QIx QCV QbNr QbY6 QfM Q6P QbbE QbRc QbXw Q8Y QbjR Qbfq QbgO Qbaa QbgS Qyq Qar QO6 QT Qd2 Qj2 Qes Qan Qr8 QbQG Qn9 QaJ QZ QfQ QaF Qwo QaD Qgv Qqv QdE QbO Qfq Qs5 Qai QJ QeN Qaa QaR QN QG Qea.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Parameters SourceSemantics.
Theorem Ygsq input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb root stack ev rec tail l aa ak:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
reached QG.entry_call start main sys ->reached main sys YA s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yb1 s tx ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Ycr s bs tx msg fence first((ev,rec)::tail) ->scratchStart<=w2n rec ->Yet s bs pl rows n bo arr tx log builder msg fence first ->Ydc s bs pl rows n bo arr tx log builder msg fence first ev aa ak ->eval s Yaq=Some(ValWord(n2w 71)) ->evaluate(YA,s)=(None,t) ->YeA bs tx msg fence first s ->YfB s bs pl rows n bo arr tx log buf address msg fence first lo ->YfB t bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros D start main builder Root Site U P Time Floor Fields Before After(ws&item&L0&Work&PW&Placed&Loc&Prefix&Gap0&LiveRows)N X C Lo Ix L Fetch Call Saved((Res&Pack) &NoOverlap&Capacity).
destruct(YaN _ _ _ N)as((Fr&Gap&_) &_).
pose proof(proj1(proj1 X))as(Ev&Cur&_).
assert(J:rj_inv s ev rec tail l bs tx msg fence first s)by exact(conj X(conj C(fun _ _=>eq_refl))).
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(Yfw input ctxt s0 k s bs tx D(Yn _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
pose proof(proj1 Saved ev Ev)as PlaceEv.
destruct PlaceEv as(cm&target&Ptr&Tgt&TK&Place).
assert(Lim:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Place as[->|High];[left|now right].
change(w2n hp<=scratchStart)in Hi;lia. }
assert(W:forall a,(YSU ev rec a \/Yex ev rec a) ->YeF ev rec a ->cellP s ev rec a(memory s a) ->Yfx s t tx msg/\YdA s t ev rec/\YeT s t bs tx msg fence first/\memory t a=memory s a).
{ intros a Clear Hand Cell;destruct TK as[Sep|Resident].
- split.
+refine(proj2(proj1(YgXL input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak
D Root Site U P Time Floor Order N _ Lo J Ix L Fetch Call _(or_introl eq_refl)))).
exists cm,target;exact(conj Ptr(conj Tgt(conj Sep Place))).
+exact(YgnB input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target aa ak a
D Root Site U P Time Floor Order N Lim Ptr Tgt Sep Lo J Ix L Fetch Call Clear Hand Cell).
- exact(YgnF input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target aa ak a
D Root Site U P Time Floor Order N Lim Ptr Tgt Resident Fields Lo J Ix L Fetch Call Clear Hand Cell). }
destruct(Ykg s ev rec 112 Fr Gap(proj1 X)eq_refl)as(Cls0&Hand0&Unt0&Rx0&Cell0).
assert(Clear0:Yex ev rec(ev+n2w 112)%w).
{ refine(conj Cls0(conj Unt0(conj Rx0 _))).
pose proof(proj1(proj2 Fr))as HiE;change(w2n ev+280<=2965299200)in HiE.
split;intro Q;apply(f_equal w2n)in Q;rewrite !Yq in Q by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(W _(or_intror Clear0)Hand0 Cell0)as(_& (((Et&_) &_) &_) &_).
assert(Id:forall e,YF t e ->e=ev).
{ intros e Ae;unfold YF in Ae,Et;rewrite Et in Ae;now injection Ae. }
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
pose proof(proj1(proj1(proj2 X)))as Full.
assert(Keep:forall x,Yed s ev x ->scratchStart<=w2n x ->YeT s t bs tx msg fence first/\memory t x=memory s x).
{ intros x Own High.
destruct(YEw s root stack ev rec tail l hp N X Hp Hi x Own High)as(Cls&Hand&Unt&Rx&Cell).
assert(Skip:x<>(ev+n2w 32)%w/\x<>(ev+n2w 40)%w).
{ destruct(YyH s ev rec hp x(YeM s ev rec Full)Fr Hp Own)as[H|H];[change(w2n hp<=scratchStart)in Hi;lia|].
destruct H as[H|[->| ->]];split;intro Q;apply(f_equal(@w2n 64))in Q;rewrite !Off in Q by lia;lia. }
exact(proj2(proj2(W x(or_intror(conj Cls(conj Unt(conj Rx Skip))))Hand Cell))). }
pose proof(Y8b s t ev rec Fr Full(fun x A H=>proj2(Keep x A H)))as Stable.
assert(Transfer:YeT s t bs tx msg fence first).
{ destruct Full as(tab&keys&nodes&ord&max&size&stride&Name&_).
refine(proj1(Keep(ev+n2w 88)%w _ _)).
- left;exists tab;split;[exact Name|now left].
- rewrite Off by lia;lia. }
assert(Both:forall items,Ybw s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ->YbG t ws item kb bs pl rows n bo arr tx log builder msg fence first/\
Ybw t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items).
{ intros items Rows;exact(Ygsp input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target aa ak first(n2w 0)address lo items ws item kb
D Root Site U P Time Floor Order Before After N Lim Ptr Tgt TK Fields Lo J Ix L Work Prefix Rows Fetch Call). }
pose proof(proj1(Both L0 LiveRows))as Ct.
split;[split|split].
4:{ exact(Yg0x s t ev rec Ev Id Capacity Fr Full(fun x A H=>proj2(Keep x A H))). }
- intros e Ae header data cap Slot Data Size Small Heap;rewrite(Id e Ae)in Slot.
assert(Alloc:YcJ t ev data(8*cap)).
{ right;exists header,cap;auto 8. }
pose proof(Stable _ _ Alloc)as Old.
assert(Owned:exists owns,Y7 s bs tx msg fence first owns/\owns data(8*cap)).
{ destruct Old as[Del|(q&c&S&D0&Z&Low&High&Eq)].
- destruct C as(owns&Rt&O);exists owns;exact(conj Rt(proj1(O ev rec(or_introl eq_refl)_ _ Del))).
- rewrite Eq;exact(proj2(Res ev Ev q data c S D0 Z Low High)). }
destruct Owned as(owns&Rt&Own).
destruct(Transfer owns Rt)as(more&T&Add).
split;[|exists more;exact(conj T(Add _ _ Own))].
destruct Old as[Del|(q&c&S&D0&Z&Low&High&Eq)].
+destruct C as(other&Ro&O);exact(proj2(O ev rec(or_introl eq_refl)_ _ Del)).
+exact(proj1(Res ev Ev q data c S D0 Z Low High)).
- intros e Ae;rewrite(Id e Ae).
destruct(YK9 s s ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo(Pack ev Ev))as(items&Rows&Apart).
refine(Y3O t ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items _ _).
+exact(proj2(Both items Rows)).
+intros r I b len c z Alloc Seg;exact(Apart r I b len c z(Stable b len Alloc)Seg).
- intros e Ae(w&q&b&len&c&z&Cache&Alloc&Seg&Rest);rewrite(Id e Ae)in Alloc.
destruct(live_cache_unique t ws item w q(proj1 Ct)Cache)as(Ew&Eq);subst w q.
apply(NoOverlap ev Ev);exists ws,item,b,len,c,z;exact(conj(proj1 Prefix)(conj(Stable b len Alloc)(conj Seg Rest))).
Qed.
End QbjS.
Module QbjT.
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
Import QcI QfM QbVq QbT1 QHf QbNb Qn9 QeN QaR Qas Qae.
Open Scope N_scope.
Import ListNotations.
Lemma Ygsr {F}(s:state 64 F)bs tx msg fence first ev rec tail hp:Yo s hp ->Ycr s bs tx msg fence first((ev,rec)::tail) ->YjO s bs tx msg fence first ev ->forall b len,YcJ s ev b len ->w2n msg+176<=w2n b/\88<=w2n b/\24<=len/\w2n b+len<=w2n hp.
Proof.
intros Ptr(owns&R&Del)Log b len P.
assert(Bounds:forall X,Y7 s bs tx msg fence first X ->X b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros X(h&_&_&_&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fit)I.
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-;exact(Fit b len I). }
destruct P as[D|(l&c&Slot&Data&Size&Small&Low& ->)].
- destruct(Del ev rec(or_introl eq_refl)b len D)as(I&Above).
exact(conj Above(Bounds owns R I)).
- destruct(Log l b c Slot Data Size Small Low)as(Above&X&T&I).
exact(conj Above(Bounds X T I)).
Qed.
Lemma Ygss {F}(s t:state 64 F)bs pl tx msg fence first ev rec tail hp ws item next:Yo s hp ->Ycr s bs tx msg fence first((ev,rec)::tail) ->YjO s bs tx msg fence first ev ->YaC s ws item ->Yks pl bs msg item ->~YgN5 s ev msg ->cache_carry hp item next ->YaC t ws next ->
(forall b len,YcJ t ev b len ->YcJ s ev b len) ->
~YgN5 t ev msg.
Proof.
intros H Chain Log Old Loc Clear Carry New Back.
pose proof(Ygsr s bs tx msg fence first ev rec tail hp H Chain Log)as Bounds.
pose proof Chain as(_& (_&_&_&_&_&_&_&BT&TF&FM&_) &_).
assert(Away:Yaw(YcJ s ev)item).
{ intros b len c k P Seg.
pose proof(proj1(Bounds b len P))as Low.
destruct(Loc c k Seg)as[(_&End)|High];[right;lia|].
apply NNPP;intro Bad;apply Clear;exists ws,item,b,len,c,k;auto 8. }
pose proof(Carry _ Away(fun b len P=>proj2(Bounds b len P)))as Kept.
intros(w&q&b&len&c&k&Other&Alloc&Seg&_&_&Bad).
destruct(live_cache_unique t ws next w q New Other)as(_& ->).
exact(Bad(Kept b len c k(Back b len Alloc)Seg)).
Qed.
End QbjT.
Module QbjU.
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
Import QbNC QGo Qjp QbMi QhH QbMh Qxl Qwc QbT1 QbT8 Q9Q Qbgk Qbgf Qqz QbNb QDN QbNG QbNJ QbN0 QbNI QbEl QbNO QbEj Qar QT QBQ QU Qbc QdI FirstDirectRows Qvl Qan Qr8 Qh2 QaD QlU QQ Qa6 Qab Qai Q2M QfZ QJ Qb8 Qac Qaa QN SiteTracker QG Qaz Qbv QFs Qae QdX Qay.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Theorem Ygst {F}(head c t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items addr v ws cache kb:let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>Ybw x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
w2n pl+64<=w2n ws ->88<=w2n pl ->Ycf c ws bs ->mapped c ->Ya c(strlit "addr")addr ->FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->Yak bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->YbG c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Ygz c bs addr ->G c ->R c ->evaluate(Yfz,c)=(Some(panSem.Return v),t) ->exists mid last,lreach Yfz c YBs mid/\
evaluate(YBs,mid)=(Some(panSem.Return v),last) /\Yl t=Yl last/\
Ycf mid ws bs/\
Ya mid(strlit "addr")addr/\Ygz mid bs addr/\YbG mid ws cache kb bs pl rows n bo arr tx log builder msg fence first/\G mid/\R mid.
Proof.
intros builder G R PW Base Placed M Addr Sk Order PL Gap After O BA Low Cache Key Gc Rc Run.
pose proof(proj1 M)as C.
pose proof(proj1 Order)as BL.
assert(Before:w2n bs+80<=w2n log)by lia.
cbn[Yfz Yi guestFn_get_storage body]in Run.
destruct(YwB Yfz c c t _ _ _ _ _ v(lr0 _ _)Run)as(b&ls&rt&val&z1&last&En&Run1&L&Tail& ->).
pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _ C En YDa)as ->.
set(c1:=set_locals ls(dec_clock c))in*.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(YE bs)))by exact Sk.
assert(Fit:w2n(YE bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(YED c1 z1 _ val C Sk1 Fit Run1)as ->.
destruct(Yjw c1 z1 _ _ C Sk1 Fit Run1)as(G1&U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1&_&B1&_).
set(x1:=set_var(strlit "k")(ValWord(YE bs))(set_locals(locals c)z1))in*.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(mid&Mark&End).
assert(Mx:mapped x1)by exact(YQ _ _ _ _ Run1 M).
assert(Gx:G x1).
{ apply(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z1 x1 eq_refl).
exact(YX0 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c1 z1 M(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c c1 eq_refl Gc)PL BL Gap ltac:(lia)O BA Low G1 D1 B1 U1). }
pose proof(YDw c1 z1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items BL Gap After G1 D1 B1 U1(YcN c c1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rc))as Rz.
pose proof(YcN z1 x1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rz)as Rx.
exists mid,last;split;[exact(lrs _ _ _ _ _ _ L(l_seqr _ _ _ _ Mark))|split;[exact End|split;[reflexivity|split]]].
- apply(Yhe c mid ws bs cache kb pl rows n bo arr tx log builder msg fence first Cache Placed).
intros a La U;rewrite(YgIl head x1 mid bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items
Mx After Order Gx Rx(YaS _ _ _)Mark a ltac:(lia)U).
change(memory z1 a=memory c1 a);apply U1;left;lia.
- split.
+destruct(YbE _ _ x1 mid None Mark Logic.I)as(vs&p2&ls2&rt2&v2&u2&_&_&_&_& ->).
change(Ya x1(strlit "addr")addr);apply Yat;[discriminate|exact Addr].
+split.
{ pose proof(Yj0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc)as Rc0.
pose proof(YhM c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rc0 eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(YHe c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
pose proof(YgnZ c1 z1 bs pl rows n bo arr tx log builder msg fence first addr Rc1 Order G1 D1 B1 U1(YhU c c1 bs addr eq_refl Key))as Kz.
exact(Ygnb x1 mid bs pl rows n bo arr tx log builder msg fence first addr(YE bs)
(YhM z1 x1 _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl)
(YhU z1 x1 bs addr eq_refl Kz) (YQ _ _ _ _ Run1 M) (YaS _ _ _)Mark). }
split.
*pose proof(Y2T c1 z1 ws cache kb bs pl rows n bo arr tx log builder msg fence first(YcK c c1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cache)Order G1 D1 B1 U1)as Cz.
exact(Yfyo head x1 mid bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ws cache kb Gx(YcK z1 x1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cz)Order Mx(YaS _ _ _)Mark).
*refine(Yfym head x1 mid bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items
Mx After Order Gx Rx(YaS _ _ _)Mark).
Qed.
Theorem Ygsu input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items addr v ws item kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>Ybw x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys Yfz c ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n YG<=w2n pl ->Ybc start pl ->Yba start ws ->Ya c(strlit "addr")addr ->FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->Yak bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->Ygz c bs addr ->YbG c ws item kb bs pl rows n bo arr tx log builder msg fence first ->YgC bs pl bo tx log msg fence items item ->88<=w2n kb ->w2n kb+32<=w2n pl ->w2n pl+64<=w2n ws ->Ycf c ws bs ->Yks pl bs msg item ->G c ->R c ->evaluate(Yfz,c)=(Some(panSem.Return v),t) ->lower<=clock t ->Ycf t ws bs/\exists next,YbG t ws next kb bs pl rows n bo arr tx log builder msg fence first/\
YgC bs pl bo tx log msg fence items next/\Yks pl bs msg next/\
forall base:word 64,(forall x,reached Yfz c Ycq x ->exists h,Yo x h/\w2n base<=w2n h) ->cache_carry base item next.
Proof.
intros D start main builder G R Map Sys At U P Sponge NibOrder Work Addr Sk Order PL Gap After O BA Low Key Cache Sep K88 Kpl PW Placed Loc Gc Rc Run Time.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys At))as M.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
assert(Move:forall x y,Yl y=Yl x ->G x/\R x ->G y/\R y).
{ intros x y Eq(Gx&Rx);split.
- exact(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx).
- exact(YcN x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Rx). }
destruct(Ygst head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws item kb
PW ltac:(lia)Placed M Addr Sk Order PL Gap After O BA Low Cache Key Gc Rc Run)as(mid&last&Lmid&EndRun&Close&Pm&A&Km&Cm&Gm&Rm).
pose proof(Yac _ _ _ _ Lmid)as Mid.
destruct(Yfzl Yfz c mid last addr v Mid(proj1(path_mapped _ _ _ _ M Mid))A EndRun)as[Frame|(mark&marked&before&done_&value&AtMark&Entry&K&Write&Next&Ab&AtWitness&Read&Exit)].
- pose proof(eq_trans Close Frame)as E.
split;[exact(Yoi mid t ws bs E Pm)|].
exists item;exact(conj(YcK mid t ws item kb bs pl rows n bo arr tx log builder msg fence first E Cm)(conj Sep(conj Loc(fun _ _ _ A _=>A)))).
- destruct(Move mid mark Entry(conj Gm Rm))as(Gk&Rk).
pose proof(Ygnw head mark marked bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr value(path_mapped _ _ _ _ M AtMark)After(YhU mid mark bs addr Entry Km)Gk Rk K Write)as(Slab&W).
destruct(Move marked before Next W)as(Gb&Rb).
pose proof(Y2b mark marked bs pl rows n bo arr tx log builder msg fence first ws item kb addr value(YcK mid mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cm)
(YhU mid mark bs addr Entry Km) (path_mapped _ _ _ _ M AtMark)K Write)as Ck.
pose proof(YcK marked before ws item kb bs pl rows n bo arr tx log builder msg fence first Next Ck)as Cb.
assert(Bound:clock(snd(evaluate(Yfz,c)))<=clock(snd(evaluate(Ycq,before)))).
{ clear -AtWitness;induction AtWitness;[reflexivity|].
eapply N.le_trans;[exact IHAtWitness|exact(YEn _ _ _ _ H)]. }
rewrite Run,Read in Bound;change(clock t<=clock done_)in Bound.
assert(End:lower<=clock done_)by lia.
assert(Keep:forall ptr,88<=w2n ptr ->w2n ptr+8<=w2n bs ->memory before ptr=memory mid ptr).
{ intros ptr L H;rewrite(f_equal(@memory 64 _)Next:memory before=memory marked), (Slab ptr L H).
rewrite(f_equal(@memory 64 _)Entry:memory mark=memory mid);reflexivity. }
pose proof(Yn _ _ _ _ _ _ At AtWitness)as Visit.
pose proof Work as(_&_&_&nib&Nib&_).
pose proof(Ykk input ctxt s0 k sys Ycq before D Sys Visit)as Eq.
pose proof(Yhe mid before ws bs item kb pl rows n bo arr tx log builder msg fence first Cm Pm(fun a L H=>Keep a ltac:(lia)H))as Pb.
destruct(YgIY input ctxt s0 k sys head before done_ bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items nib lower v ws item kb D Sys Visit U P Gb Rb PL Before After O BA Low Sponge(eq_trans Eq Nib) (NibOrder nib Nib)Gap K88 Kpl Work PW Pb Loc Cb Sep Read End)as(Pd&next&Cn&Sn&Locations&Carry).
pose proof(eq_trans Close Exit)as E.
split;[exact(Yoi done_ t ws bs E Pd)|].
exists next;refine(conj(YcK done_ t ws next kb bs pl rows n bo arr tx log builder msg fence first E Cn)(conj Sn(conj Locations _))).
intros base BoundAt X Apart Bounds.
destruct(BoundAt before AtWitness)as(h&Ptr&LowH).
apply(Carry h Ptr X Apart).
intros b len I;specialize(Bounds b len I);lia.
Qed.
End QbjU.
Module QbjV.
Import QlU Qb9H Qcz QdD.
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
Import QiX Qei Qbe Qij QbMV QGo Q0x Qjp QbMi QhH QbZ8 Qwd QB3 QOZ Qxl QbN2 Qwc QB0 QbT1 Q9Q QbjU Qbgj Qbgm Qqz QbMY QbN3 QbN6 QbMS QbNb QbHr QbNF QbTA QDN QbNG QbHn QbNW QbMR QbHy QbHz QbHx QiA Qar QY QT Qag Qa2 QU QUe Qfa QRq QayV QayU Qan Qr8 QaJ Qap Qwo QaD Qaww QaU QdE QQ QbS Qa6 QB2 Qfb Qab Qai QdT Qce Qaf Qc2 Qao QJ QaV Qb8 Qah Qb53 Qaa Q8D QN SiteTracker Qdv QG QEL Qaz Qbv Qae QdX Qad.
Import Qj2.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Theorem Ygsv input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>Ybw s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yi guestFn_op_sload)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n YG<=w2n pl ->Ybc start pl ->Yba start ws ->Ydc h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yak bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(Yi guestFn_op_sload)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
(Yrg ev cm kb \/ (w2n cm+40<=scratchStart/\(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32))) ->Yj h ev 112=Word cm ->Yj h cm 32=Word target ->Ygz h bs target ->YbG h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->YgC bs pl bo tx log msg fence items cache ->w2n pl+64<=w2n ws ->Ycf h ws bs ->Yks pl bs msg cache ->G h ->R h ->lreach(Yi guestFn_op_sload)h site x ->YN site(strlit "get_storage")args ->QJ.entry_call x(strlit "get_storage")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->Ycf t ws bs/\exists next,YbG t ws next kb bs pl rows n bo arr tx log builder msg fence first/\
YgC bs pl bo tx log msg fence items next/\Yks pl bs msg next/\
(forall base,Yo h base ->cache_carry base cache next).
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Slot Ptr Cell Key Cache Sep PW Placed Loc Gh Rh At Here En Run Time.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys Hit))as M.
destruct(Ygns head h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b site args ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))Order PL Gap After O BA Low All Gh Rh Cache At Here)as(Gx&Rx&Cx&Keys&Shape&Slab).
subst site.
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yz)with scratchStart in Lim;lia).
assert(T:Ya x(strlit "target")target).
{ destruct Slot as[Safe|(Top&Away)].
- exact(YgVE h x ev cm target kb M Fr Ev Kb Fit Safe Ptr Cell At).
- exact(Yfyf h x ev cm target kb M Fr Ev Kb Fit Top Away Ptr Cell At). }
destruct(Yfyg x target args p ls rt(Yc2 _ _ _ _(proj1 M)At)T Here En)as(-> &Addr).
set(c:=set_locals ls(dec_clock x))in*.
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Body.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose proof(Yhe h c ws bs cache kb pl rows n bo arr tx log builder msg fence first Cache Placed(fun a L H=>Slab a ltac:(lia)H))as Pc.
destruct(Ygsu input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws cache kb D Map Sys(Yn _ _ _ _ _ _ Hit Body)U P Sponge Nib Work Addr(All _ _ At)Order PL Gap After O BA Low(YhU x c bs target eq_refl(Keys target Key))
(YcK x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)Sep K88 ltac:(lia)PW Pc Loc(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)
(YcN x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)Run Time)as(PlacedOut&nextOut&CacheOut&GapOut&LocOut&Carry).
split;[exact PlacedOut|exists nextOut;split;[exact CacheOut|split;[exact GapOut|split;[exact LocOut|]]]].
intros base Hbase;apply(Carry base).
intros u Path.
pose proof(proj1 Cache)as(cursor&Pcursor&_&Bound&_).
unfold Yo in Hbase,Pcursor;rewrite Hbase in Pcursor;injection Pcursor as<-.
destruct(YgIq h u base(proj1 M)Hbase Bound(Yn _ _ _ _ _ _ Body Path))as(top&Pt&Growth&_).
exists top;auto.
Qed.
Local Example stack_ws:forallb(preserves_key(strlit "ws")7)Y28=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Ygsw input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target rec r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>Ybw s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yi guestFn_op_sload)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n YG<=w2n pl ->Ybc start pl ->Yba start ws ->Ydc h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yak bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,reached(Yi guestFn_op_sload)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
(Yrg ev cm kb \/ (w2n cm+40<=scratchStart/\(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32))) ->Yj h ev 112=Word cm ->Yj h cm 32=Word target ->Ygz h bs target ->YbG h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->YgC bs pl bo tx log msg fence items cache ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->w2n pl+64<=w2n ws ->Ycf h ws bs ->Yks pl bs msg cache ->G h ->R h ->w2n rec+104<=w2n ev ->YhG h ev rec ->YO7 h rec bs pl rows n bo arr tx log builder msg fence first ev ->evaluate(Yi guestFn_op_sload,h)=(r,t) ->Yaf r ->lower<=clock t ->G t/\R t/\YdA h t ev rec/\
Ycf t ws bs/\exists next,YbG t ws next kb bs pl rows n bo arr tx log builder msg fence first/\
YgC bs pl bo tx log msg fence items next/\Yks pl bs msg next/\
(forall base,Yo h base ->cache_carry base cache next).
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Slot Ptr Cell Key Cache Sep HeadNib PW Ph Loc Gh Rh Room Live Frames Run Good Time.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys Hit))as M.
destruct(Yfie h t bs pl rows n bo arr tx log builder msg fence first ev rec kb a b r
M Links Ev Fr Room Kb K88 ltac:(lia)All Order Frames Live Run Good)as(Bank&Meter&Sites).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(C:=fun(y:state 64 HostMemory)row=>YbG y ws row kb bs pl rows n bo arr tx log builder msg fence first).
set(LiveCache:=fun y=>Ycf y ws bs/\exists row,C y row/\
YgC bs pl bo tx log msg fence items row/\Yks pl bs msg row/\
(forall base,Yo h base ->cache_carry base cache row)).
set(Q:=fun y=>LiveCache y/\G y/\R y).
assert(Limit:w2n bs+80<=scratchStart).
{ pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
change(w2n Yz)with scratchStart in Lim;lia. }
assert(Move:forall x y,mapped x ->Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y).
{ intros x y Mx Eq Dom Byte((Px&row&Cx&Sx) &Gx&Rx).
split.
{ split.
- apply(Yhe x y ws bs row kb pl rows n bo arr tx log builder msg fence first Cx Px).
intros;now rewrite(f_equal fst Eq:memory y=memory x).
- exists row;split;[|exact Sx].
apply(YxV ws row kb bs pl rows n bo arr tx log builder msg fence first x y);try assumption.
+intros;now rewrite(f_equal snd Eq:globals y=globals x).
+now rewrite(f_equal snd Eq:globals y=globals x).
+intros;now rewrite(f_equal fst Eq:memory y=memory x). }
assert(Op:Yln x y).
{ refine(conj(f_equal snd Eq)(conj Dom(conj Byte _)));intros;now rewrite(f_equal fst Eq:memory y=memory x). }
exact(conj(YNB head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Op Gx)
(Yyr x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Op Rx)). }
assert(Post:Q t).
2:{ exact(conj(proj1(proj2 Post))(conj(proj2(proj2 Post))(conj Bank(proj1 Post)))). }
refine(Y06(Yi guestFn_op_sload)h Q Move YM9 _ M sload_checked r t(conj(conj Ph(ex_intro _ cache(conj Cache(conj Sep(conj Loc(fun _ _ _ A _=>A)))))) (conj Gh Rh))Run _).
2:{ destruct r;exact Good||contradiction. }
intros site f args Ch Here x body ls rt o z Visit(LiveX&Gx&Rx)En Body Flow.
pose proof(Yac _ _ _ _ Visit)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(Sites site x Visit)))as Current.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
unfold YM9 in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:Yzi f=true \/f=strlit "charge_gas").
{ unfold Ytd in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:YcH f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q&I&E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
destruct(YDF _ h x ev rec M Fr site f args Stack Here x body ls rt o z At(conj Current(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))En Body Flow)as(_&Keys&LowW).
split.
{ destruct LiveX as(Px&row&Cx&Sx).
split.
- apply(Yhe x z ws bs row kb pl rows n bo arr tx log builder msg fence first Cx Px).
intros;apply LowW;lia.
- exists row;split;[|exact Sx].
refine(YxV ws row kb bs pl rows n bo arr tx log builder msg fence first x z _ _ Dom Byte LowW Cx).
+intros k' I;apply Keys;apply in_or_app;right;apply in_or_app;now left.
+destruct En as(vs&_&Lookup&_);rewrite(proj1 Mx)in Lookup.
exact(Ybx _ 7 f((proj1(forallb_forall _ _))stack_ws f(YBf f Stack))vs body ls rt Lookup(set_locals ls(dec_clock x))z o(proj1 Mx)Body). }
split.
{ refine(Yvb head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z Mx Dom Byte _ _ LowW Gx).
- intros name In;apply Keys;apply in_or_app;now right.
- destruct En as(vs&_&Lookup&_);rewrite(proj1 Mx)in Lookup.
exact(Ybx _ 7 f((proj1(forallb_forall _ _))stack_storage_key f(YBf f Stack))vs body ls rt Lookup(set_locals ls(dec_clock x))z o(proj1 Mx)Body). }
pose proof Rx as(_& (_&_&_&_&_& (top&_&_&_&Hp&A&Lim&_) &_) &_).
refine(YwG x z top top bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Rx _ _ Before After).
+constructor;[exact Hp|unfold Yo;rewrite Keys by(cbn;tauto);exact Hp|exact A|exact(conj(N.le_refl _)Lim)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|].
intros addr End;apply LowW;exact(N.le_trans _ _ _ End Lim).
+intros key In;destruct En as(vs&_&Lookup&_).
rewrite(proj1 Mx)in Lookup.
pose proof((proj1(forallb_forall _ _))stack_helpers_keep_rollback_counters key In)as Check.
exact(Ybx key 7 f((proj1(forallb_forall _ _))Check f(YBf f Stack))vs body ls rt Lookup(set_locals ls(dec_clock x))z o(proj1 Mx)Body).
- destruct En as(vs&_&Lk&_);rewrite(proj1 Mx)in Lk.
exact(Move x z Mx(YbV 8 f Ch vs body ls rt Lk(set_locals ls(dec_clock x))z o(proj1 Mx)Body)Dom Byte(conj LiveX(conj Gx Rx))).
- apply bool_decide_spec in Ch;subst f.
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yz)with scratchStart in Lim;lia).
destruct(Ywr guestFn_op_sload h x z site args body ls rt o kb(or_introl eq_refl)(proj1 M)Kb Fit Visit Here En Body Flow)as(Gl&Words).
destruct(YfyN head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z
prior kbuf address lo items kb Mx Gx Rx KeyHead K88 Kpl Order PL Gap After O BA Low Gl Dom Byte(or_intror(or_introl Words)))as(Gz&Rz&_&Cp).
split;[|exact(conj Gz Rz)].
destruct LiveX as(Px&row&Cx&Sx).
split;[|exists row;exact(conj(Cp ws row Cx)Sx)].
apply(Yhe x z ws bs row kb pl rows n bo arr tx log builder msg fence first Cx Px).
intros;apply Words;right;lia.
- apply bool_decide_spec in Ch.
assert(Quiet:YeH f=true)by(destruct Ch as[->|[->| ->]];vm_compute;reflexivity).
destruct(YcD _ _ _ _ _ _ _ _(proj1 Mx)Quiet En Body Flow)as(v& ->).
destruct(classic(f=strlit "get_storage"))as[->|Other].
+pose proof(YeU _ _ _ _ _ _ _ _ _ At Here En)as Enter.
pose proof(Ya6 _ _ _ _ _ _ _ _ Enter Run Body)as Bound.
split.
exact(Ygsv input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args body ls rt v D Map Sys Hit U P Sponge Nib Work Links
Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low(fun q u L=>All q u(Yac _ _ _ _ L))Slot Ptr Cell Key Cache Sep PW Ph Loc Gh Rh Visit Here En Body ltac:(lia)).
pose proof(proj1 Links)as(hp0&_&_&_&_&_&Lim0&BT0&TF0&FM0&MF0&FH0&_).
exact(proj2(Ygo4 input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args body ls rt v D Map Sys Hit U P Sponge Nib Work Links
Ev Fr Kb K88 Kpl Order PL Gap After O BA Low(fun q u L=>All q u(Yac _ _ _ _ L))Slot Ptr Cell Key Cache Sep HeadNib KeyHead(YAL pl bs msg cache ltac:(lia)ltac:(lia)Loc)Gh Rh Visit Here En Body ltac:(lia))).
+assert(Allowed:YF4 f=true)by(destruct Ch as[->|[->|Bad]];[reflexivity|reflexivity|contradiction]).
destruct(Ygnr head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b site f args body ls rt v M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(reached_root _ _))Order PL Gap After O BA Low Visit Here Allowed En Body(proj1 Current) (All _ _ At)Gx Rx)as(_&Gz&Rz&W&_&Cp).
split;[|exact(conj Gz Rz)].
destruct LiveX as(Px&row&Cx&Sx).
split;[|exists row;exact(conj(Cp ws row Cx)Sx)].
apply(Yhe x z ws bs row kb pl rows n bo arr tx log builder msg fence first Cx Px).
intros;apply W;lia||assumption.
Qed.
Theorem Ygsx input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b ws kb cache items cm target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys YA s ->lower<=clock(snd(evaluate(main,sys))) ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n YG<=w2n pl ->Ybc start pl ->(exists p,reached main sys p head) ->(YLV start pl \/w2n kb+128<=w2n pl) ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->YH ev ->w2n rec+104<=w2n ev ->YhG s ev rec ->Ydc s bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals s)Yef=Some(ValWord kb) ->
(Yrg ev cm kb \/ (w2n cm+40<=scratchStart/\(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32))) ->Yj s ev 112=Word cm ->Yj s cm 32=Word target ->Ygz s bs target ->Yba start ws ->w2n pl+64<=w2n ws ->Ycf s ws bs ->Yks pl bs msg cache ->YbG s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->YgC bs pl bo tx log msg fence items cache ->Ybw s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ->G s ->eval s Yaq=Some(ValWord(n2w 84)) ->evaluate(YA,s)=(None,t) ->G t/\Ya5 t ev rec/\
Ybw t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items/\
Ycf t ws bs/\exists next,YbG t ws next kb bs pl rows n bo arr tx log builder msg fence first/\
YgC bs pl bo tx log msg fence items next/\Yks pl bs msg next/\
(forall base,Yo s base ->cache_carry base cache next).
Proof.
intros D start main builder G M Base Sys Path Time U P Sponge Nib HeadPath Early PL KeyGap After O BA LowFloor Fr Gap Live R Key0 Slot Ptr Cell Account Work PW Placed Loc Prefix Sep Rows Gs Fetch Run.
pose proof(Yn _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp&_&_&_&_&_&Top&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(Yfw input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(YHj input ctxt s0 k sys D Sys)as(bs0&Bs0&All).
destruct(All _ _ Path)as(Bs' &_);rewrite Bs in Bs';injection Bs' as<-.
assert(Fresh:reached QG.entry_call start Qc2.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite YFk;constructor]. }
destruct(YG2 start sys Qc2.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)as(kb0&Low&_&Init&Ksys&_).
destruct evm_startup_checks as(_&_&Stable&_).
destruct fresh_checks as(_&_&Keep).
assert(Key:FLOOKUP(globals s)Yef=Some(ValWord kb0)).
{ rewrite(proj2(Yal _ _ Stable _ _ _ _(YP _ _(proj1 M)_ _ Sys)Keep Path));exact Ksys. }
pose proof(path_mapped _ _ _ _ M Site)as Ms.
rewrite Key0 in Key;injection Key as<-.
destruct HeadPath as(phead&AtHead).
pose proof(Ykk input ctxt s0 k sys phead head D Sys AtHead)as OriginHead.
assert(KeyHead:FLOOKUP(globals head)Yef=Some(ValWord kb)).
{ rewrite(proj2(Yal _ _ Stable _ _ _ _(YP _ _(proj1 M)_ _ Sys)Keep AtHead));exact Ksys. }
assert(Kpl:w2n kb+128<=w2n pl)by(destruct Early as[BeforeKey|Bound];[exact(BeforeKey kb Init)|exact Bound]).
assert(K88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
 
set(Post:=Ycf t ws bs/\exists next,YbG t ws next kb bs pl rows n bo arr tx log builder msg fence first/\
YgC bs pl bo tx log msg fence items next/\Yks pl bs msg next/\
(forall base,Yo s base ->cache_carry base cache next)).
set(Q:=fun x:state 64 HostMemory.HostMemory=>G x/\ (memaddrs t=memaddrs x ->be t=be x ->
(forall name,List.In name Yl2 ->FLOOKUP(globals t)name=FLOOKUP(globals x)name) ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory x a) ->Post)).
assert(KeepQ:forall x y,YTB x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q x ->Q y).
{ intros x y Frame W(Gx&H);split.
{ destruct Frame as[Eq|(Mx&Dm&Byte&Keys&Idx)].
- exact(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx).
- exact(Yvb head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Dm Byte Keys Idx W Gx). }
intros Dm Byte Keys Words.
apply H;[rewrite Dm|rewrite Byte|intros name I;rewrite Keys by exact I|intros q L;rewrite Words by exact L;exact(W q L)];destruct Frame as[Eq|(_&D' &B' &K' &_)];try assumption.
- exact(f_equal(@memaddrs 64 _)Eq).
- exact(f_equal(@be 64 _)Eq).
- now rewrite(f_equal(@globals 64 _)Eq:globals y=globals x).
- apply K';apply in_or_app;now left. }
assert(Result:Ybw t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items/\Q t/\Ya5 t ev rec).
2:{ destruct Result as(Rt& (Gt&Qt) &St);exact(conj Gt(conj St(conj Rt(Qt eq_refl eq_refl(fun _ _=>eq_refl)(fun _ _=>eq_refl))))). }
refine(Y8e Q KeepQ main sys s t ev rec 84 bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items
ltac:(cbn;auto 9)Path Fetch Ms Fr Gap(YcE s ev rec(proj1 Live))Before After _ Run).
intros h y r Body Eq Eval Good.
change(reached main sys(Yi guestFn_op_sload)h)in Body.
change(evaluate(Yi guestFn_op_sload,h)=(r,y))in Eval.
pose proof(f_equal(@Yy _)Eq:Yy h=Yy s)as Data.
pose proof(Yol s h bs pl rows n bo arr tx log builder msg fence first ev a b Data(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)R)as Ready.
pose proof(Ys2 s h ev rec Data Live)as Stack.
pose proof(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h Eq Gs)as Gh.
pose proof(YcN s h bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items Before After Eq Rows)as Rh.
pose proof(YcK s h ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Prefix)as Ch.
assert(Kh:FLOOKUP(globals h)Yef=Some(ValWord kb))by(rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Key0).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Body))as Mh.
assert(Sk:forall p u,reached(Yi guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros p u At;exact(proj2(All p u(Yn _ _ _ _ _ _ Body At))). }
assert(Entry:Yfwx start h bs pl rows n bo arr tx log builder msg fence first).
{ intros site x args ls rt Visit Here En.
destruct(Ygns head h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b site args ws cache Mh Ready(proj1(proj1(proj1 Stack)))Fr Kh KeyHead K88 Kpl(Sk _ _(reached_root _ _))Order PL KeyGap After O BA LowFloor(fun q u L=>Sk q u(Yac _ _ _ _ L))Gh Rh Ch Visit Here)as(_&_&Cx&_).
split;[exact(Sk _ _(Yac _ _ _ _ Visit))|exists ws,cache;split;[exact Work|]].
split;[exact(proj1(proj2 Cx))|].
exact(Yfap _ ws cache kb bs pl rows n bo arr tx log builder msg fence first(YcK x(set_locals ls(dec_clock x))ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)). }
pose proof(Yfwz input ctxt s0 k sys h lower bs pl rows n bo arr tx log builder msg fence first D M Sys Body Time U P Order Entry)as Cache.
pose proof(Yfwe start _ rec lower M Base(Yn _ _ _ _ _ _ Sys Body)U P Cache)as Writers.
pose proof(Yfit start _ rec lower M Base(Yn _ _ _ _ _ _ Sys Body)
(N.le_trans _ _ _ Time(YaO _ _ _ _ Body))U P(fun x z v sp At Ptr Bound End T=>Yfiw input ctxt s0 k x(w2n rec)D(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ Sys Body)At)
(YcE s ev rec(proj1 Live))(Yfwb input ctxt s0 k sys x z sp lower v bs(w2n rec)D M Base Sys(Yn _ _ _ _ _ _ Body At)U P Bs0 ltac:(lia)Ptr T End(YcE s ev rec(proj1 Live))Bound(Writers x z v sp At Ptr Bound End T))))as Sites.
pose proof(Yfir input ctxt s0 k sys _ rec bs pl rows n bo arr tx log builder msg fence first ev
D M Sys Body Bs0 ltac:(lia)Sites)as Frames.
pose proof(N.le_trans _ _ _ Time(YaO _ _ _ _ Body))as End;rewrite Eval in End.
unfold Yj in Ptr,Cell;rewrite<-(f_equal(@memory 64 _)Eq:memory h=memory s)in Ptr,Cell.
destruct(Ygsw input ctxt s0 k lower sys head h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b ws cache cm target rec r D M Sys Body U P Sponge Nib Work Ready(proj1(proj1(proj1 Stack)))Fr Kh KeyHead K88 Kpl Order PL KeyGap After O BA LowFloor Sk Slot Ptr Cell(YhU s h bs target Eq Account)Ch Sep OriginHead PW(Yoi s h ws bs Eq Placed)Loc Gh Rh Gap Stack Frames Eval Good End)as(Gy&Ry&Bank&Py&next&Cy&Sn&Locations&Carry).
split;[exact Ry|split;[split;[exact Gy|]|exact(proj1(proj1 Bank))]].
intros Dm Byte Keys Words.
assert(Ws:FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals y)(strlit "ws")).
{ rewrite(Yar _ _(proj1 ws_pointer_after_init) (YA,s)(proj1 Ms)eq_refl _ _ Run).
pose proof(proj1 Prefix)as(_&_&_&_&_&Ws&_).
pose proof(proj1 Cy)as(_&_&_&_&_&Wy&_).
exact(eq_trans Ws(eq_sym Wy)). }
split.
- apply(Yhe y t ws bs next kb pl rows n bo arr tx log builder msg fence first Cy Py).
intros;apply Words;assert(Lim:w2n hp<=scratchStart)by exact Top;lia.
- exists next;split.
2:{ split;[exact Sn|split;[exact Locations|]].
intros base Hbase;apply(Carry base).
unfold Yo;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Hbase. }
exact(YxV ws next kb bs pl rows n bo arr tx log builder msg fence first y t Keys Ws Dm Byte Words Cy).
Qed.
End QbjV.
Module QbjW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy QkL QbjT QbNr QbY6 Q6P QB3 QbRc QbXw Qwc Q9Q Q8Y QbjV Qbgm QbNs Qq8 QbZo QbZp QbNG Qyq Qar QT QUe Qes Qan Qxq QbQG Qn9 Qcx QaJ QaF QaD QoT QQ QbO Qs5 Qai QJ QeN QaR QN QG Qaz QdX.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Parameters SourceSemantics.
Theorem Ygsy input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let Live:=fun x:state 64 HostMemory=>YjM x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
let main:=Yi guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys YA s ->lower<=clock(snd(evaluate(main,sys))) ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Ycr s bs tx msg fence first((ev,rec)::tail) ->Yd9 s ->YeQ bs pl rows n bo arr tx log builder msg fence first s ->w2n YG<=w2n pl ->Ybc start pl ->(exists p,reached main sys p head) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n(YE bs)+64<=w2n log ->w2n kb+128<=w2n pl ->eval s Yaq=Some(ValWord(n2w 84)) ->evaluate(YA,s)=(None,t) ->G s ->FLOOKUP(globals s)Yef=Some(ValWord kb) ->YeA bs tx msg fence first s ->YfB s bs pl rows n bo arr tx log buf address msg fence first lo ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfB t bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros D start G builder Live main M Base U P Sys Site Time N X C Copy(Ix& (child&r&a&b&Fr&Lo&Gap&St&L) &_)Sponge Nib HeadPath PL B After O BA Low KeyGap Early Fetch Call Before Key Target((Res&Pack) &Clear&Capacity)Layout.
pose proof Layout as(ws&cache&initial&Work&PW&Placed&Loc&Prefix&Sep0&Rows0).
pose proof(proj1(proj1 X))as(E&R&_).
pose proof St as(E' &R' &_).
unfold YF in E,E';rewrite E in E';injection E' as<-;rewrite R in R';injection R' as<-.
assert(Align:YhG s ev rec).
{ split;[exact(proj1 X)|].
specialize(Copy ev E);unfold Yyk in Copy;apply andb_true_iff in Copy as(A&_);apply N.eqb_eq in A.
eexists;exact(conj(Ybp s ev 32)A). }
destruct(YGL s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) (proj1 Ix) (proj1 Target ev E))as(cm&target&Ptr&Cell&SlotSafe&Account).
destruct(YK9 s s ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo(Pack ev E))as(L0&Live0&Safe).
destruct(Yg1J s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo initial L0 Rows0 Live0)as(items&Rows&Both).
assert(Sep:YgC bs pl bo tx log msg fence items cache).
{ intros base len c width J Seg;apply(Sep0 base len c width);[|exact Seg].
destruct J as[J|[J|[J|[J|[J|[J|[J|(row&Hit&S)]]]]]]];try tauto.
do 7 right;exists row;exact(conj(proj1(Both row Hit))S). }
pose proof(Ygo6 input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b ws kb cache items cm target D M Base Sys Site Time U P Sponge Nib(or_intror Early)PL KeyGap After O BA Low
Fr Gap Align L Key(or_introl SlotSafe)Ptr Cell Account
Work Prefix Sep Loc Rows Before Fetch Call)as KeptRegions.
assert(Transfer:YeT s t bs tx msg fence first).
{ intros X0 R0;exists X0;split;[exact(KeptRegions X0 R0)|auto]. }
destruct(Ygsx input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b ws kb cache items cm target D M Base Sys Site Time U P Sponge Nib HeadPath(or_intror Early)PL KeyGap After O BA Low
Fr Gap Align L Key(or_introl SlotSafe)Ptr Cell Account
Work PW Placed Loc Prefix Sep Rows Before Fetch Call)as(_&_&RowsT&Pt&next&Ct&GapT&LocT&Carry).
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&_).
pose proof(layout_head_cache start s bs pl rows n bo arr tx log buf address msg fence first lo kb Key Layout)as CacheHead.
destruct(YgFy input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first a b lower
D M Base Sys Site Fr Gap Align L Time U P CacheHead Fetch Call)as((((Et&_) &_) &_) &_).
assert(Id:forall e,YF t e ->e=ev).
{ intros e Ae;unfold YF in Ae,Et;rewrite Et in Ae;now injection Ae. }
pose proof(proj1(proj1(proj2 X)))as Full.
assert(Keep:forall x,Yed s ev x ->scratchStart<=w2n x ->memory t x=memory s x).
{ intros x Own High.
destruct(YEw s root stack ev rec tail l hp N X Hp Hi x Own High)as(Cls&Hand&Unt&Rx&Watch).
exact(YgW9 input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first a b lower x
D M Base Sys Site Fr Gap Align L Time U P CacheHead Fetch Call Cls Rx Hand Watch). }
pose proof(Y8b s t ev rec Fr Full Keep)as Stable.
split;[split|split].
4:{ exact(Yg0x s t ev rec E Id Capacity Fr Full Keep). }
- intros e Ae header data cap Slot Data Size Small Heap;rewrite(Id e Ae)in Slot.
assert(Alloc:YcJ t ev data(8*cap)).
{ right;exists header,cap;auto 8. }
pose proof(Stable _ _ Alloc)as Old.
assert(Owned:exists owns,Y7 s bs tx msg fence first owns/\owns data(8*cap)).
{ destruct Old as[Del|(q&c&S&D0&Z&SmallC&High&Eq)].
- destruct C as(owns&Rt&DelOwned);exists owns;exact(conj Rt(proj1(DelOwned ev rec(or_introl eq_refl)_ _ Del))).
- rewrite Eq;exact(proj2(Res ev E q data c S D0 Z SmallC High)). }
destruct Owned as(owns&Rt&Own).
destruct(Transfer owns Rt)as(more&T&Add).
split;[|exists more;exact(conj T(Add _ _ Own))].
destruct Old as[Del|(q&c&S&D0&Z&SmallC&High&Eq)].
+destruct C as(other&Ro&DelOwned);exact(proj2(DelOwned ev rec(or_introl eq_refl)_ _ Del)).
+exact(proj1(Res ev E q data c S D0 Z SmallC High)).
- intros e Ae;rewrite(Id e Ae).
refine(Y3O t ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items _ _).
+exact RowsT.
+intros r I region len c z Alloc Seg;exact(Safe r(proj2(Both r I))region len c z(Stable region len Alloc)Seg).
- intros e Ae;rewrite(Id e Ae).
exact(Ygss s t bs pl tx msg fence first ev rec tail hp ws cache next Hp C(Res ev E)
(proj1 Prefix)Loc(Clear ev E) (Carry hp Hp) (proj1 Ct)Stable).
Qed.
End QbjW.
Module QbjX.
Import Qb88 Qb87 Qb86 Qan.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import alignment.
Import panProps.
Import Parameters.
Import QaA QaB Q62 QbTQ QbUG QbMk QbTP Qwc Qqz QbTf QbTa QbUI Qb8U QXe QbUL QeH Qar QY QT Qag QU QbF QKR QBg QLu QMU Qsq Qr8 QZ Qa7 QaD Qxm Qd6 QQ QJS QFw Qab Qbs QbJ QJ Qac Qb9 QWp Qawu QiN QQe QI9 QajH Qbh QaI QaR QN Qaq Qas QzO QEg QDo QaQ Qae QeQ Qcp Qaza Qad Qb8d Qb8e QbZT.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Lemma Ygsz hp top r key:YYu hp r key ->w2n hp<=w2n top ->YYu top r key.
Proof.
intros[High|R]H;[left;exact High|right;exact(Yf2l hp top r key R H)].
Qed.
Theorem Ygt0 {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp outer key value ret:let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->G s ->Yo s hp ->YaP s hp outer ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->w2n log+YJ<=w2n(Yx outer) ->YYu hp outer key ->Yj s tx 32=Word(Yx outer) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->Ya s(strlit "t")(Yx outer) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yi guestFn_jset,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros G M P H Row PL Before After Bo Arr FloorLo Far Early Slot J Cap T K V Run.
pose proof(proj1(proj1 P))as(h&_&_&_&Ptr&_&Lim&_&TxEnd&FM&MF&FH&_).
pose proof(Yc3 s hp h H Ptr)as Eq;subst h.
pose proof(w2n_lt hp)as Dim.
destruct(YecS _ s s t hp log outer key value ret Row M H Lim ltac:(lia)J Cap T K V(reached_root _ _)Run)as(en&fin&rv&count&At&Ev&Fr&_&Te&Ke&Ve&Al&Span&_&Ge&De&Be&Jf).
set(top:=Yab hp(n2w(Yau outer)))in*.
pose proof(YgKV head s en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp top _
M P H Al Span PL Before After Bo Arr FloorLo Ge De Be Jf)as Pen.
assert(Se:Yj en tx 32=Word(Yx outer)).
{ unfold Yj;rewrite Jf;[exact Slot|left;rewrite Yq by lia;lia|rewrite Yq by lia;lia]. }
assert(Hen:Yo en top).
{ unfold Yo;rewrite Ge,!FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|];destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]. }
assert(R:YaP en top outer).
{ apply(YXg en hp top outer);[|exact(proj1 Span)].
apply(Yeq s en hp outer Row De Be).
intros b len a Seg C.
pose proof(YiS s hp outer b len Row Seg).
pose proof(YIQ s hp log outer Row Far log YJ b len(conj eq_refl eq_refl)Seg).
apply Jf;unfold YB,YV in*;lia. }
assert(Q:Y8m en(Yx outer)key).
{ exists top,outer;split;[exact Hen|split;[reflexivity|split;[exact R|]]].
exact(Ygsz hp top outer key Early(proj1 Span)). }
apply(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop fin t Fr).
exact(Yf3r head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first(Build_record_table 32 20 24 8)(Yx outer)key value rv(path_mapped _ _ _ _ M At)Pen
ltac:(cbn;auto 10)ltac:(cbn;intuition discriminate)Se Q Te Ke Ve Ev).
Qed.
Theorem Ygt1 {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp target kb registry key:let P:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->P s ->YmL s tx hp log kb target registry ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->YYu hp target key ->Ya s(strlit "outer")(Yx target) ->Ya s(strlit "addr")key ->evaluate(Ypz,s)=(None,t) ->P t.
Proof.
intros P M(Pair&Orders) (_& (_&Slot) &Base&Al&H&Fit&J&Cap& (Tr&Far&_) &_)PL Before After Bo Arr FloorLo Early T K Run.
unfold Ypz in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YeIq,s))as[[res|]mid]eqn:Alloc in Run;[discriminate Run|].
destruct(YeId s mid(strlit "inner")hp(fun _ _=>False) []M H Base Fit Al ltac:(split;intros;contradiction)ltac:(intros b size Falsity;contradiction)Alloc)as(Loc&G&Keep0&h&src&Ptr&A&Span&Name&Addr&Width&_&Ready&Others&Peers).
destruct(YeKh mid t target hp key(strlit "outer")(strlit "addr")(strlit "inner")
(YQ _ _ _ _ Alloc M)ltac:(unfold Ya;rewrite Loc by discriminate;exact T)ltac:(unfold Ya;rewrite Loc by discriminate;exact K)Name Run)as(en&fin&rv&Entry&Exit&Tab&Key&Val&Ev).
assert(Old:forall a,w2n a+8<=w2n hp ->memory en a=memory s a).
{ intros a L;change(memory(Yl en)a=memory s a);rewrite Entry;exact(Keep0 a L). }
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact(YQ _ _ _ _ Alloc M)).
assert(He:Yo en h)by(change(Yo(Yl en)h);rewrite Entry;exact Ptr).
assert(Gl:globals en=globals mid)by exact(f_equal(@globals 64 F)Entry).
destruct(evaluate_invariants _ _ _ _ Alloc)as(D&_&B&_).
assert(Dom:memaddrs en=memaddrs s)by exact(eq_trans(f_equal(@memaddrs 64 F)Entry)D).
assert(Byte:be en=be s)by exact(eq_trans(f_equal(@be 64 F)Entry)B).
assert(Re:YaP en h target).
{ apply(YqT en hp h target);[apply(Yeq s en hp target Tr Dom Byte)|lia].
intros b len x Seg W;apply Old;pose proof(YB0 s hp target b len Tr Seg);unfold YB in W;lia. }
set(owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in*.
assert(Pen:P en).
{ split.
- refine(Yfxl s en bs pl rows n bo arr tx log buf cell dir msg fence first floor owns hp h
M Pair H He A ltac:(lia)Before After ltac:(lia)FloorLo _ _ _ _ _ Dom Byte(fun a Bound _=>Old a Bound)).
+left;left;left;unfold Ybq;right;right;right;left;right;split;reflexivity.
+rewrite Gl;apply(YeZ8 s mid(strlit "inner"));[cbn;tauto|exact M|exact Alloc].
+rewrite Gl;apply(YeZ8 s mid(strlit "inner"));[cbn;tauto|exact M|exact Alloc].
+rewrite Gl;apply(YgKY s mid(strlit "inner"));[cbn;tauto|exact M|exact Alloc].
+intros[];rewrite Gl;apply(YgKY s mid(strlit "inner"));[cbn;tauto|exact M|exact Alloc|cbn;tauto|exact M|exact Alloc].
- exact(Yf2E head s en bs pl rows n bo arr tx log buf msg fence first packet stop hp H Old(proj1 Pair)Orders). }
pose proof(proj1 Pair)as(u&_&_&_&Pu&_&_&_&TxEnd&FM&MF&FH&_).
pose proof(eq_trans(eq_sym H)Pu)as Eq;injection Eq as<-.
apply(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop fin t Exit).
refine(Ygt0 head en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop h target key hp rv
Me Pen He Re PL Before After Bo Arr FloorLo Far(Ygsz hp h target key Early ltac:(lia))_ _ _ Tab Key Val Ev).
- unfold Yj;rewrite Old;[exact Slot|rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
- rewrite Gl,G by(cbn;tauto);exact J.
- rewrite Gl,G by(cbn;tauto);exact Cap.
Qed.
Local Lemma decided_refl(a:word 64):bool_decide(a=a)=true. Proof. apply bool_decide_spec;reflexivity. Qed.
Theorem Ygt2 {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop prior kb address lo items hp outer registry count target ret:let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->G s ->Ybw s bs pl rows n bo arr tx prior log kb address builder msg fence first lo items ->YFS s tx prior log kb address lo items hp outer registry count ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->w2n msg+176<=lo ->YYu hp outer target ->Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->Ya s(strlit "outer")address ->evaluate(YqD,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros builder G M Gs(prev& (rn&_&_&_&_& (top&old&fresh&warm&Lay) &Owners&Ext&_) &_)
(Count&_&Id&Live&Targets&Ptr&Keys&Inner&PF&Cover&Choice)PL BLog After Bo Arr FloorLo Above Low Addr K Table Run.
subst address.
pose proof Live as(_&Slot&Base&Al&H&Fit&J&Cap& (Ro&_&Each&_) &_).
pose proof Lay as(P&_).
unfold Yo in H,P;rewrite H in P;injection P as<-.
destruct(Ext hp old fresh warm Lay)as(Gr&Ne).
set(owns:=YS bs pl rows n bo arr tx log builder fence first).
set(active:=(old++fresh)++warm)in*.
assert(Log:owns log YJ)by(left;left;right;right;right;left;right;split;reflexivity).
pose proof Lay as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
destruct Choice as[Miss|(r&I&W&Pair)].
- destruct(YeZQ s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm outer Lay(proj2 Slot)Ro)as(InO&Apart).
set(rest:=YSM outer active).
assert(Group:Yc1 s hp owns(outer::(items++rest))).
{ apply(YwW s hp owns(items++active));[|exact Gr].
intros q[<-|I0];apply List.in_or_app;[right;exact InO|].
apply List.in_app_or in I0 as[I0|I0];[left;exact I0|right;exact(proj1(proj1(YrU _ _ _)I0))]. }
assert(Diff:forall q,List.In q(items++rest) ->Yx outer<>Yx q).
{ intros q I0;apply List.in_app_or in I0 as[I0|I0];[exact(not_eq_sym(Ne q outer I0 InO))|exact(not_eq_sym(proj2(proj1(YrU _ _ _)I0)))]. }
destruct(YaD YAh _ s t ret eq_refl Run)as(u&Sel&Tail).
unfold YAh in Sel;rewrite evaluate_eqn in Sel;cbn[evaluate_body]in Sel;rewrite Miss in Sel;change(evaluate(Ypz,s)=(None,u))in Sel.
destruct(match Low with|or_intror Q=>YgJD s u hp log outer target owns(items++rest)M H Base Al Fit J Cap Ro(or_intror Q)Table Addr Group Diff Bounds Log Sel|or_introl Hi=>YgVc s u hp log outer target owns(items++rest)M H Base Al Fit J Cap Ro(proj1 Hi) (proj2 Hi)Table Addr Group Diff Bounds Log Sel
end)as(h&row&src&PtrU&A&Grow&Id&Width&New&Size&Ready&Empty&Name&Loc&Gu&Nu&Keep&Rest).
assert(Stable:forall k,Y5t k ->keeps_key k Ydm Ypz=true ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k(_&Closed)Checked;exact(Yar _ _ Closed(_,s)(proj1 M)Checked _ _ Sel). }
destruct journal_globals_fixed as(Jf&Cf).
pose proof(Ygt1 head s u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp outer kb registry target
M Gs Live PL BLog After Bo Arr FloorLo Low Table Addr Sel)as GuState.
assert(Ex:Yum u bs pl rows n bo arr tx log builder msg fence first(src::items)).
{ refine(YgJE s u bs pl rows n bo arr tx log builder msg fence first hp old fresh warm h(src::items)(row::rest)Lay BLog After PtrU Keep _ _ _).
+apply(YwW u h owns(src::row::(items++rest)));[|exact Gu].
intros q[<-|Iq];[left;reflexivity|right];apply List.in_app_or in Iq as[Iq|[<-|Iq]];[right;apply List.in_or_app;left;exact Iq|left;reflexivity|right;apply List.in_or_app;right;exact Iq].
+intros q Iq;destruct(bool_decide(Yx q=Yx outer))eqn:E.
*apply bool_decide_spec in E;exists row;split;[left;reflexivity|congruence].
*exists q;split;[right;apply YrU;split;[exact Iq|intro Eq;rewrite Eq,decided_refl in E;discriminate]|reflexivity].
+intros q m[<-|Iq]Im;[|exact(Ne q m Iq Im)].
destruct(proj1(proj1 Gr m(List.in_or_app _ _ _(or_intror Im))))as(B&_&Wide&Rep).
pose proof(Ycw s hp _ _ _ _ Rep B Wide(Yx m)88(or_introl(conj eq_refl eq_refl))).
rewrite New;intro E;rewrite E in*;lia.
}
destruct(Yqh u bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 GuState)))as(h' &os&fs&ws&Lu).
pose proof(proj1 Lu)as Hu;pose proof(eq_trans(eq_sym PtrU)Hu)as Eq;injection Eq as<-.
pose proof(proj2(YCS u bs pl rows n bo arr tx log builder msg fence first _ src Ex(or_introl eq_refl)h os fs ws Lu))as Sep.
pose proof Lay as(_&_&_&_&_&_&End&Bound&_).
exact(YgKc head u t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop h os fs ws src kb ret(YQ _ _ _ _ Sel M)GuState PtrU Ready PL BLog After Bo Arr FloorLo ltac:(rewrite New;lia)Lu Sep
ltac:(rewrite(Stable _ Jf eq_refl);exact J)ltac:(rewrite(Stable _ Cf eq_refl);exact Cap)Name ltac:(unfold Ya;rewrite Loc by discriminate;exact K)Tail).
- destruct(Each r I)as(Tr&Earlier&_).
destruct(Cover(Yx r)(ex_intro _ r(conj I(conj eq_refl W))))as(q&Iq&Eq).
assert(Iq':List.In q(items++active))by(apply List.in_or_app;left;exact Iq).
pose proof(Ya8 s hp hp q r(proj1(proj1 Gr q Iq'))(proj1 Tr)Eq)as ->.
destruct(YaD YAh _ s t ret eq_refl Run)as(u&Sel&Tail).
unfold YAh in Sel;rewrite evaluate_eqn in Sel;cbn[YDH evaluate_body eval]in Sel;rewrite Pair in Sel.
change(evaluate(Assign Local(strlit "inner")(RField 1(Var Local(strlit "m"))),s)=(None,u))in Sel.
destruct(YcY _ _ _ _ Sel)as(value&E& ->);cbn[eval]in E;rewrite Pair in E.
change(Some(ValWord(Yx r))=Some value)in E;injection E as<-.
set(u:=set_var(strlit "inner")(ValWord(Yx r))s)in*.
assert(T:Ya u(strlit "inner")(Yx r))by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Ku:Ya u(strlit "key")kb)by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K).
pose proof(proj2(YCS s bs pl rows n bo arr tx log builder msg fence first items r Ext Iq hp old fresh warm Lay))as Sep.
pose proof(PF(Yx r)(ex_intro _ r(conj I(conj eq_refl W))))as Bound.
pose proof(YqZ s u bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm Lay H Al(conj(N.le_refl _)Fit)eq_refl eq_refl eq_refl eq_refl(fun _ _=>eq_refl))as Lu.
exact(YgKc head u t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp old fresh warm r kb ret
M(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s u eq_refl Gs)H(Yib s u hp r eq_refl Tr)PL BLog After Bo Arr FloorLo ltac:(lia)Lu Sep J Cap T Ku Tail).
Qed.
Theorem Ygt3 {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop prior kb address lo items hp outer registry count target ret:let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->G s ->Ybw s bs pl rows n bo arr tx prior log kb address builder msg fence first lo items ->YFS s tx prior log kb address lo items hp outer registry count ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->w2n msg+176<=lo ->YIZ hp outer target ->Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->Ya s(strlit "outer")address ->evaluate(YqD,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros builder G M Gs Rows Sel PL BLog After Bo Arr FloorLo Above Low.
exact(Ygt2 head s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop prior kb address lo items hp outer registry count target ret
M Gs Rows Sel PL BLog After Bo Arr FloorLo Above(or_intror Low)).
Qed.
End QbjX.
Module QbjY.
Import Qcz QdD.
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
Import QbMW Qij QlS QcI QGo Qjp Qhe QbjX Qbgu QhH QbTj QbMh Qxl Qwc Qb6 Qbbd QZl Qqz QbUT QbTa QDN QbNG QbTJ Qcy Qar QT Qag QU Qan Qr8 Qaj QaD QlU QOL QQ QbS Qs4 QWq Qab Qai QmQ Qaf QJ Qb8 QeI Qac QnS Qaa QNq QaI QaR QNe QN Qaq QG QEg QaQ Qae QaW QxJ QdX.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Parameters SourceSemantics.
Theorem Ygt4 input ctxt initial k sys s t ret lower ws item kb bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys(Yi guestFn_get_account_optional)s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Yi guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Yba start ws ->w2n YG<=w2n bs ->forall key,Ye6 s tx 8 20 key ->Ye6 s bs 72 20 key ->Ya s(strlit "addr")key ->YbG s ws item kb bs pl rows n bo arr tx log builder msg fence first ->Ycf s ws bs ->Ycf t ws bs/\YbG t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Sys At U P Run Time Work Sponge key Kp Kb Ka Prefix Placed.
pose proof Prefix as Initial.
pose proof(Qaa.Yn _ _ _ _ _ _ Sys At)as Visit.
pose proof(YP _ start(evaluate_decls_functions _ guestAst initial D)_ _ Visit)as Code.
pose proof(YEW s ws item kb bs pl rows n bo arr tx log builder msg fence first Prefix)as Tables.
set(O:=Ymu ws item bs pl rows n bo arr tx log builder fence first).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
assert(WsR:O ws 40)by(right;left;split;reflexivity).
destruct Prefix as((hp&H&Al&Lim&Low&C) &Gap&Buf&h&old&fresh&warm&Layout&_).
assert(RM:Yao s bs pl rows n bo arr tx log builder msg fence first)by(exists h,old,fresh,warm;exact Layout).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst initial D)(Qaj.YR guestAst _ initial D)).
assert(W:YGF(Yi guestFn_get_account_optional)s(fun u=>Yao u bs pl rows n bo arr tx log builder msg fence first/\Y7 u bs tx msg fence first O/\frozen O ws s u)).
{ intros en last v AtW(Rm&Ro&Fz)Read.
pose proof(Qaa.Yn _ _ _ _ _ _ Visit AtW)as Where.
destruct Work as(Front&_&_&nib&Nib&Before).
pose proof(eq_trans(Ykk input ctxt initial k sys after_block_read en D Sys(Qaa.Yn _ _ _ _ _ _ At AtW))Nib)as NibNow.
pose proof Rm as(q&os&fs&warm' &Hq&Aq&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
pose proof Ro as(q' &oo&ff&ww&Hh&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
unfold Yo in Hh,Hq;rewrite Hq in Hh;injection Hh as<-.
pose proof(Bounds ws 40 WsR)as Fit.
pose proof(Ya6 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(Yxk input ctxt initial k en last lower ws q nib v D Where U P ltac:(lia)Hq Aq ltac:(lia)Front NibNow Before Read)as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
destruct(QOL.indexed_witness_nibble_order input ctxt initial k en D Where)as(bs' &nb&B&Nb&Prior).
rewrite Bs in B;injection B as<-.
destruct(Yxk input ctxt initial k en last lower bs q nb v D Where U P ltac:(lia)Hq Aq ltac:(lia)Sponge Nb Prior Read)as(other&Hother&_&_&_&_&_&_&BK).
split;[exact(Y2k en last bs pl rows n bo arr tx log builder msg fence first q next Rm Hq Hn Aln Span BG TG Dom Be BK)|].
split;[exact(Yf5z en last bs tx msg fence first O q next Ro P88 Hq Hn Aln Span BG TG Dom Be BK)|].
intros a T;rewrite(Keep a(proj1 T)(Yfx2 ws en bs tx msg fence first O q a Ro Hq T));exact(Fz a T). }
destruct(resident_frozen(Yi guestFn_get_account_optional)s s t s ws key ret bs pl rows n bo arr tx log builder msg fence first O(path_mapped _ _ _ _ M Visit) (reached_root _ _)RM Tables(fun a _=>eq_refl)BsR TxR MsgR Kp Kb Ka W Run)as((stop&_&_&_&Ptr&A&Cap&_) &Post&Keep).
split.
{ apply(Yhe s t ws bs item kb pl rows n bo arr tx log builder msg fence first Initial Placed).
intros a L Upper;apply Keep;split;[lia|].
exists(n2w 88),(w2n bs+80-88);split;[exact P88|].
change sourceBase with 2701131776 in Low;unfold YB;change(w2n(n2w 88:word 64))with 88;lia. }
refine(YPq t ws item kb bs pl rows n bo arr tx log builder msg fence first _ Gap Buf Post).
exists stop;refine(conj Ptr(conj A(conj Cap(conj Low _)))).
destruct(YgJg s t(w2n hp)ret Code(ex_intro _ hp(conj H(conj(N.le_refl _)Lim)))Run)as(next&N&Grow&_).
unfold Yo in Ptr;rewrite Ptr in N;injection N as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&B&_).
refine(Yiz s t hp stop ws item C Grow _ Dom B _).
- exact(Yar _ _(proj1 ws_pointer_after_init) (Yi guestFn_get_account_optional,s)Code eq_refl _ _ Run).
- intros b len a Reg Cell;apply Keep;split;[|exists b,len;exact(conj(or_intror Reg)Cell)].
destruct Cell as(L&_);destruct Reg as[(-> & ->)|Seg];[exact L|].
destruct C as(_&_&_&Bound&Ready).
pose proof(YtY s hp item Ready b len Seg);lia.
Qed.
Local Abbreviation body:=(Yi guestFn_set_storage).
Theorem Ygt5 input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret ws item:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>Ybw x bs pl rows n bo arr tx prior log kb address(BuilderKeyBuffer buf)msg fence first lo items in
let main:=Yi guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys body s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->G s ->R s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->Ycb s bs tx msg fence first target ->YbZ s bs tx ->Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->Yba start ws ->Ycf s ws bs ->YbG s ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->exists en fin hp outer registry count,(YE0 s ->YE0 en) /\Yb8 s en bs tx msg fence first/\Ycf en ws bs/\
YbG en ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\mapped en/\G en/\R en/\Ya en(strlit "addr")target/\
Ya en(strlit "key")kb/\Ya en(strlit "outer")address/\
YFS en tx prior log kb address lo items hp outer registry count/\
evaluate(YqD,en)=(Some(panSem.Return ret),fin) /\Yl t=Yl fin.
Proof.
intros D start G R main Map Sys Path U P Tables Rows PL B L O BA Low Sponge Order OriginHead Created Ix Addr Key Work Placed Cache Run Time.
pose proof(path_mapped _ _ _ _ Map(Qaa.Yn _ _ _ _ _ _ Sys Path))as M.
destruct(YgJ4 s t target kb ret M Addr Key Run)as(account&after&v&en&fin&At&Arg&Read&Entry&Frame&Exit&Width&Ad&K&Outer&Tail).
pose proof(Ya6 _ _ _ _ _ _ _ _ At Run Read)as Cut.
pose(MoveG:=Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
assert(MoveR:forall x y,Yl y=Yl x ->R x ->R y).
{ intros x y;exact(YcN x y bs pl rows n bo arr tx prior log kb address(BuilderKeyBuffer buf)msg fence first lo items B L). }
pose proof(Ya4 s account bs tx msg fence first Entry)as Pre.
destruct(Ylf account bs tx msg fence first target(Yca s account bs tx msg fence first target Pre Created)
(YdO s account bs tx Entry Ix))as(Phase&Block).
destruct(YgoS input ctxt s0 k lower sys head account after bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v
D Map Sys(Qaa.Yn _ _ _ _ _ _ Path At)U P(MoveG s account Entry Tables)
(MoveR s account Entry Rows)PL B L O BA Low Sponge Order OriginHead
Phase
Block Arg Read ltac:(lia))as(Ga&Ra).
assert(Save:Yb8 s after bs tx msg fence first).
{ apply(YeO s account after bs tx msg fence first(Ya4 s account bs tx msg fence first Entry)).
exact(YgaU input ctxt s0 k account after v lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D(Qaa.Yn _ _ _ _ _ _(Qaa.Yn _ _ _ _ _ _ Sys Path)At)U P Read ltac:(lia)ltac:(lia)target Phase
Block Arg(Yj0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head account(MoveG s account Entry Tables))). }
destruct(Ygt4 input ctxt s0 k sys account after v lower ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D Sys(Qaa.Yn _ _ _ _ _ _ Path At)U P Read ltac:(lia)Work ltac:(lia)target
Phase
Block Arg(YcK s account ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Entry Cache)
(Yoi s account ws bs Entry Placed))as(Pa&Ca).
assert(Me:mapped en).
{ pose proof(path_mapped _ _ _ _ M At)as(Mc&Md).
split;[exact(eq_trans(f_equal(@code 64 _)Frame)(eq_trans(evaluate_code_invariant _ _ _ _ Read)Mc))|exact(eq_trans(f_equal(@memaddrs 64 _)Frame)(eq_trans(proj1(evaluate_invariants _ _ _ _ Read))Md))]. }
assert(Ox:Ya en(strlit "outer")address).
{ destruct Ra as(reg& (rn&_&_& (hp&outer&members&_&_&Id& (Ts&Slot&_) &_) &_) &_).
subst address;exact(Outer tx _ Ts Slot). }
destruct(YgJV head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret
Me(MoveG after en Frame Ga) (MoveR after en Frame Ra)B L Ad K Ox Tail)as(x&y&hp&outer&registry&count&W&Eq&Rest).
exists x,y,hp,outer,registry,count;split;[intro A;exact(W(Width A))|].
pose proof(eq_trans Eq Frame)as E.
split;[exact(YeO s after x bs tx msg fence first Save(Ya4 after x bs tx msg fence first E))|].
split;[exact(Yoi after x ws bs E Pa)|].
split;[exact(YcK after x ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first E Ca)|].
destruct Rest as(A&X&Y&Z&I&J&Q&T&F).
exact(conj A(conj X(conj Y(conj Z(conj I(conj J(conj Q(conj T(eq_trans Exit F))))))))).
Qed.
Theorem Ygt6 input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v ws item:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let R:=fun s rows'=>Ybw s bs pl rows n bo arr tx prior log kb address builder msg fence first lo rows' in
mapped start ->reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys(Yi guestFn_set_storage)y ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->G y ->R y L ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->YbZ y bs tx ->Ycb y bs tx msg fence first target ->Ya y(strlit "addr")target ->Ya y(strlit "key")kb ->Yba start ws ->Ycf y ws bs ->YbG y ws item kb bs pl rows n bo arr tx log builder msg fence first ->YgC bs pl bo tx log msg fence L item ->w2n kb+128<=w2n pl ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->evaluate(Yi guestFn_set_storage,y)=(Some(panSem.Return v),z) ->lower<=clock z ->G z/\exists next,R z next/\Ycf z ws bs/\
YbG z ws item kb bs pl rows n bo arr tx log builder msg fence first/\YgC bs pl bo tx log msg fence next item.
Proof.
intros D start G builder R Map Sys Path U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy Position Addr Arg Work Placed Cache Sep Kpl Older Above Packet Body Bound.
destruct(Ygt5 input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v ws item
D Map Sys Path U P Gy Wy PL Before After ltac:(lia)BA ltac:(lia)Sponge Nib OriginHead Position Iy Addr Arg Work Placed Cache Body Bound)as(en&fin&hp&outer&registry&count&_&Save&Pe&Ce&Me&Ge&We&A&K&T&Selected&Update&Frame).
pose proof Selected as(_&_&_& (_&Slot&_&_&Ptr&_&_&_& (Ro&_) &_) &_).
pose proof(YgVr en bs tx msg fence first target(Build_record_table 32 20 24 8)hp outer(Yca y en bs tx msg fence first target Save Position)ltac:(cbn[tx_rows List.In];tauto)eq_refl(proj2 Slot)Ptr(proj1 Ro))as Query.
pose proof(Ygt3 head en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop prior kb address lo L hp outer registry count target v
Me Ge We Selected PL Before After O BA Low Above Query A K T Update)as Gf.
assert(Floor:lo<=w2n hp).
{ pose proof(proj1(proj1 Ge))as(top&_&_&_&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
pose proof Selected as(_&_&_& (_&_&_&_&He&_) &_).
unfold Yo in H,He;rewrite He in H;injection H as<-.
specialize(Bounds packet(w2n stop-w2n packet)(or_intror(conj eq_refl eq_refl)));lia. }
destruct(YgKn head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v hp outer registry count ws item
Ce Pe Sep Me Ge Selected Before ltac:(lia)After Older ltac:(lia)Floor A K T(fun _=>or_intror(or_intror Query))Update Gf We)as(_&next&Wf&Pf&Cf&Gap).
split;[exact(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop fin z Frame Gf)|].
exists next;split.
2:{ split;[exact(Yoi fin z ws bs Frame Pf)|].
split;[exact(YcK fin z ws item kb bs pl rows n bo arr tx log builder msg fence first Frame Cf)|exact Gap]. }
exact(YcN fin z bs pl rows n bo arr tx prior log kb address builder msg fence first lo next Before After Frame Wf).
Qed.
End QbjY.
Module QbjZ.
Import Qcz QdD.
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
Import Qhe QbjX Qbgu Qwc Qb6 QbhA QDN Qar QT QU Qan Qr8 QaD QQ Qai QJ QeI QaR QN Qas QG QaQ Qae QaW QdX.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Theorem Ygt7 input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let R:=fun s rows'=>Ybw s bs pl rows n bo arr tx prior log kb address builder msg fence first lo rows' in
mapped start ->reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys(Yi guestFn_set_storage)y ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->G y ->R y L ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->YbZ y bs tx ->Ycb y bs tx msg fence first target ->Ya y(strlit "addr")target ->Ya y(strlit "key")kb ->Y7 y bs tx msg fence first X ->(forall q,List.In q L ->Yaw X q) ->w2n kb+128<=w2n pl ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->evaluate(Yi guestFn_set_storage,y)=(Some(panSem.Return v),z) ->lower<=clock z ->Y7 z bs tx msg fence first X/\exists next,R z next/\(forall q,List.In q next ->Yaw X q).
Proof.
intros D start G builder R Map Sys Path U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy Position Addr Arg RY Sep Kpl Older Above Packet Body Bound.
destruct(YgoT input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v
D Map Sys Path U P Gy Wy PL Before After ltac:(lia)BA ltac:(lia)Sponge Nib OriginHead Position Iy Addr Arg Body Bound)as(en&fin&hp&outer&registry&count&_&Save&Me&Ge&We&A&K&T&Selected&Update&Frame).
pose proof Selected as(_&_&_& (_&Slot&_&_&Ptr&_&_&_& (Ro&_) &_) &_).
pose proof(YgVr en bs tx msg fence first target(Build_record_table 32 20 24 8)hp outer(Yca y en bs tx msg fence first target Save Position)ltac:(cbn[tx_rows List.In];tauto)eq_refl(proj2 Slot)Ptr(proj1 Ro))as Query.
pose proof(Ygt3 head en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop prior kb address lo L hp outer registry count target v
Me Ge We Selected PL Before After O BA Low Above Query A K T Update)as Gf.
assert(Floor:lo<=w2n hp).
{ pose proof(proj1(proj1 Ge))as(top&_&_&_&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
pose proof Selected as(_&_&_& (_&_&_&_&He&_) &_).
unfold Yo in H,He;rewrite He in H;injection H as<-.
specialize(Bounds packet(w2n stop-w2n packet)(or_intror(conj eq_refl eq_refl)));lia. }
destruct(Ygp1 head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v hp outer registry count X(Save X RY)Sep Me Ge Selected Before ltac:(lia)After Older ltac:(lia)Floor A K T(fun _=>or_intror(or_intror Query))Update Gf We)as(RF&next&Wf&Apart).
split;[exact(Ya4 fin z bs tx msg fence first Frame X RF)|].
exists next;split;[|exact Apart].
exact(YcN fin z bs pl rows n bo arr tx prior log kb address builder msg fence first lo next Before After Frame Wf).
Qed.
End QbjZ.
Module Qbja.
Import Qb9H Qcz QdD.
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
Import QGo Qjp QhH QbZ8 Qxl Qwc QbT1 Q9Q QbjU Qbgo Qbgp Qqz QbNb QbTq QbTr QbTy QbUX QDN QbNG QiA Qar QY QT QU Qan Qr8 Qap QaD QdE QQ Qa6 Qab Qai Qao QJ Qb8 Qac Qaa QN SiteTracker QG Qaz Qbv Qae QdX Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Local Abbreviation opcode:=(Yi guestFn_op_sstore).
Local Abbreviation original:=(Yi guestFn_get_storage_original).
Theorem Ygt8 input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>Ybw s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yi guestFn_op_sstore)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n YG<=w2n pl ->Ybc start pl ->Yba start ws ->Ydc h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yak bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(Yi guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->Yrg ev cm kb ->Yj h ev 112=Word cm ->Yj h cm 32=Word target ->Ygz h bs target ->YbG h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->YgC bs pl bo tx log msg fence items cache ->w2n pl+64<=w2n ws ->Ycf h ws bs ->Yks pl bs msg cache ->G h ->R h ->lreach(Yi guestFn_op_sstore)h site x ->YN site(strlit "get_storage_original")args ->QJ.entry_call x(strlit "get_storage_original")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->Ycf t ws bs/\exists next,YbG t ws next kb bs pl rows n bo arr tx log builder msg fence first/\
YgC bs pl bo tx log msg fence items next/\Yks pl bs msg next/\(forall base,Yo h base ->cache_carry base cache next).
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep PW Ph Loc Gh Rh At Here En Run Time.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys Hit))as M.
destruct(YgoJ head h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b site args ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))Order PL Gap After O BA Low All Gh Rh Cache At Here)as(Slab&Gx&Rx&Cx&Keys&Shape).
subst site.
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yz)with scratchStart in Lim;lia).
pose proof(YVS h x ev cm target kb M Fr Ev Kb Fit Safe Ptr Cell At)as T.
destruct(YMc x target args p ls rt(Yc2 _ _ _ _(proj1 M)At)T Here En)as(-> &Addr).
set(c:=set_locals ls(dec_clock x))in*.
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Body.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose proof(Yhe h c ws bs cache kb pl rows n bo arr tx log builder msg fence first Cache Ph(fun a L H=>Slab a ltac:(lia)H))as Pc.
destruct(YgoD input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws cache kb D Map Sys(Yn _ _ _ _ _ _ Hit Body)U P Sponge Nib Work Addr Order PL Gap After O BA Low(YhU x c bs target eq_refl(Keys target Key))
(YcK x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)Sep K88 ltac:(lia)PW Pc Loc(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)
(YcN x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)Run Time)as(Pz&next&Cz&GapZ&LocZ&Carry).
split;[exact Pz|exists next;split;[exact Cz|split;[exact GapZ|split;[exact LocZ|]]]].
intros base Hbase;apply(Carry base).
intros u0 Path.
pose proof(proj1 Cache)as(cursor&Pcursor&_&Bound&_).
unfold Yo in Hbase,Pcursor;rewrite Hbase in Pcursor;injection Pcursor as<-.
destruct(YgKr h u0 base(proj1 M)Hbase Bound(Yn _ _ _ _ _ _ Body Path))as(top&Pt&Growth&_).
exists top;auto.
Qed.
Theorem Ygt9 input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>Ybw s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yi guestFn_op_sstore)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->Yba start ws ->Ydc h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yak bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(Yi guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->Yrg ev cm kb ->Yj h ev 112=Word cm ->Yj h cm 32=Word target ->Ygz h bs target ->YbG h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->YgC bs pl bo tx log msg fence items cache ->w2n pl+64<=w2n ws ->Ycf h ws bs ->Yks pl bs msg cache ->Ygz x bs target ->G h ->R h ->lreach(Yi guestFn_op_sstore)h site x ->YN site(strlit "get_storage")args ->QJ.entry_call x(strlit "get_storage")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->Ycf t ws bs/\exists next,YbG t ws next kb bs pl rows n bo arr tx log builder msg fence first/\
YgC bs pl bo tx log msg fence items next/\Yks pl bs msg next/\(forall base,Yo h base ->cache_carry base cache next).
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep PW Placed Loc Position Gh Rh At Here En Run Time.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys Hit))as M.
destruct(YMd h x site args At Here)as(-> &u&op&ol&ort&value&z&Visit&Called&Enter&Read&Resume).
assert(Close:Yl x=Yl z)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock z).
{ pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock t<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eq:clock x=clock z)by(rewrite Resume;reflexivity);lia. }
destruct(YgoJ head h u bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b YoR read_args ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))Order PL Gap After O BA Low All Gh Rh Cache Visit Called)as(Slab&Gu&Ru&Cu&Keys&_).
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yz)with scratchStart in Lim;lia).
pose proof(YVS h u ev cm target kb M Fr Ev Kb Fit Safe Ptr Cell Visit)as Tu.
destruct(YMc u target read_args op ol ort(Yc2 _ _ _ _(proj1 M)Visit)Tu Called Enter)as(-> &Addr).
set(e:=set_locals ol(dec_clock u))in*.
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ Visit)Called Enter)as Original.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose proof(proj1 Links)as(hp0&_&_&_&_&_&Lim0&BT0&TF0&FM0&MF0&FH0&_).
pose proof(YAL pl bs msg cache ltac:(lia)ltac:(lia)Loc)as InputGap.
destruct(Ygo9 input ctxt s0 k lower sys head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target value ws cache kb D Map Sys(Yn _ _ _ _ _ _ Hit Original)U P Sponge Nib Work Addr(All _ _ Visit)Order PL Gap After O BA Low(YhU u e bs target eq_refl(Keys target Key))
(YcK u e ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cu)Sep OriginHead InputGap(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u e eq_refl Gu)
(YcN u e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Ru)Read Tz)as(Gz&Rz).
pose proof(Yhe h e ws bs cache kb pl rows n bo arr tx log builder msg fence first Cache Placed(fun a L H=>Slab a ltac:(lia)H))as Pe.
destruct(YgoD input ctxt s0 k lower sys head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target value ws cache kb D Map Sys(Yn _ _ _ _ _ _ Hit Original)U P Sponge Nib Work Addr Order PL Gap After O BA Low(YhU u e bs target eq_refl(Keys target Key))
(YcK u e ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cu)Sep K88 ltac:(lia)PW Pe Loc(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u e eq_refl Gu)
(YcN u e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Ru)Read Tz)as(Pz&next&Cz&GapZ&LocZ&First).
pose proof(YhU x z bs target(eq_sym Close)Position)as Kz.
assert(Tx:Ya x(strlit "target")target)by(rewrite Resume;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tu).
destruct(YgJz x target args p ls rt(Yc2 _ _ _ _(proj1 M)At)Tx Here En)as(-> &Ax).
set(c:=set_locals ls(dec_clock x))in*.
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Body.
destruct(Ygsu input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws next kb D Map Sys(Yn _ _ _ _ _ _ Hit Body)U P Sponge Nib Work Ax(All _ _ At)Order PL Gap After O BA Low(YhU z c bs target Close Kz)
(YcK z c ws next kb bs pl rows n bo arr tx log builder msg fence first Close Cz)GapZ K88 ltac:(lia)PW(Yoi z c ws bs Close Pz)LocZ(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z c Close Gz)
(YcN z c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Close Rz)Run Time)as(PlacedOut&nextOut&CacheOut&GapOut&LocOut&Second).
split;[exact PlacedOut|exists nextOut;split;[exact CacheOut|split;[exact GapOut|split;[exact LocOut|]]]].
intros base Hbase X Clear FitX.
refine(Second base _ X(First base _ X Clear FitX)FitX).
-
intros u0 Path.
pose proof(proj1 Cache)as(cursor&Pcursor&_&Bound&_).
unfold Yo in Hbase,Pcursor;rewrite Hbase in Pcursor;injection Pcursor as<-.
destruct(YgKr h u0 base(proj1 M)Hbase Bound(Yn _ _ _ _ _ _ Body Path))as(top&Pt&Growth&_).
exists top;auto.
-
intros u0 Path.
pose proof(proj1 Cache)as(cursor&Pcursor&_&Bound&_).
unfold Yo in Hbase,Pcursor;rewrite Hbase in Pcursor;injection Pcursor as<-.
destruct(YgKr h u0 base(proj1 M)Hbase Bound(Yn _ _ _ _ _ _ Original Path))as(top&Pt&Growth&_).
exists top;auto.
Qed.
End Qbja.
Module Qbjb.
Import Qb9H Qcz QdD.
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
Import QbUB QGo Q0x Qjp QbMi Qbh3 Qbgx Qhe QhH QbZ8 QOZ QbMh Qxl Qwc QbT1 Q9Q Qbgv Qbja Qqz QbN6 QbNb QbTt QbUE QbTu QbTx QDN QbNG QbND Qty QbUe Qar QY QT Quw Qcc Qvl Qan Qr8 Qap Qh2 QaD QAK QdE QQ Qa6 Qab Qai Qao QJ Qb8 QeI Qaa QN SiteTracker QG Qaz Qbv Qae QdX Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Local Abbreviation opcode:=(Yi guestFn_op_sstore).
Local Abbreviation original:=(Yi guestFn_get_storage_original).
Theorem YgtA input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target r site0 x0 args0:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s L=>Ybw s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yi guestFn_op_sstore)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->Yba start ws ->Ydc h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yak bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(Yi guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->Yrg ev cm kb ->Yj h ev 112=Word cm ->Yj h cm 32=Word target ->Ygz h bs target ->YbG h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->YgC bs pl bo tx log msg fence items cache ->Ycb h bs tx msg fence first target ->Yf9 h tx ->w2n pl+64<=w2n ws ->Ycf h ws bs ->Yks pl bs msg cache ->G h ->R h items ->YbZ h bs tx ->evaluate(opcode,h)=(r,t) ->lower<=clock t ->lreach opcode h site0 x0 ->YN site0(strlit "set_storage")args0 ->G x0/\R x0 items/\YbZ x0 bs tx/\
Ycf x0 ws bs/\exists next,YbG x0 ws next kb bs pl rows n bo arr tx log builder msg fence first/\
YgC bs pl bo tx log msg fence items next/\Yks pl bs msg next/\(forall base,Yo h base ->cache_carry base cache next).
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Position Marks PW Ph Loc Gh Rh Ih Run Time At0 Here0.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys Hit))as M.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(C:=fun u:state 64 HostMemory=>Ycf u ws bs/\exists next,YbG u ws next kb bs pl rows n bo arr tx log builder msg fence first/\
YgC bs pl bo tx log msg fence items next/\Yks pl bs msg next/\(forall base,Yo h base ->cache_carry base cache next)).
set(Inv:=fun u=>G u/\R u items/\YbZ u bs tx/\C u).
assert(LimBs:w2n bs<=scratchStart).
{ pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
change(w2n Yz)with scratchStart in Lim;lia. }
refine(YgL5 h t ev Inv r lower site0 x0 args0 M Ev Fr _ _ _(conj Gh(conj Rh(conj Ih(conj Ph(ex_intro _ cache(conj Cache(conj Sep(conj Loc(fun _ _ _ Clear _=>Clear)))))))))Run Time At0 Here0).
- intros x y Eq(Gx&Rx&Ix&Px&row&Cx&Sx).
exact(conj(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx)
(conj(YcN x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Rx)
(conj(YdO x y bs tx Eq Ix)
(conj(Yoi x y ws bs Eq Px) (ex_intro _ row(conj(YcK x y ws row kb bs pl rows n bo arr tx log builder msg fence first Eq Cx)Sx)))))).
- intros x y Mx Op(Gx&Rx&Ix&Px&row&Cx&Sx).
split;[exact(YNB head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Op Gx)|].
split;[exact(Yyr x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Op Rx)|].
destruct Op as(Gl&Dm&B&W).
split.
2:{ split.
- apply(Yhe x y ws bs row kb pl rows n bo arr tx log builder msg fence first Cx Px);intros;apply W;lia.
- exists row;split;[|exact Sx].
refine(YxV ws row kb bs pl rows n bo arr tx log builder msg fence first x y _ _ Dm B W Cx);intros;now rewrite Gl. }
exact(YgKO x y bs pl rows n bo arr tx log builder msg fence first kb(Yj0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head x Gx)Ix ltac:(lia)Order Gl Dm B(or_introl W)).
- intros site f args x p ls rt v z Split At Here(Gx&Rx&Ix&Px&row&Cx&Sx)En Body Bound.
assert(Keep:(G z/\ R z items) /\(YbZ x bs tx ->YbZ z bs tx) ->C z ->Inv z)by(intros((A&B) &F)Cz;exact(conj A(conj B(conj(F Ix)Cz)))).
destruct Split as[Allowed|[->|[->| ->]]].
+ {
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yz)with scratchStart in Lim;lia).
pose proof(eq_trans(proj2(YpI _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YDd At))Ev)as Ex.
destruct(YIl h x z ev kb bs site f args p ls rt v M Kb Fit ltac:(pose proof(w2n_lt log);lia)At Here Allowed En Body Ex(All site x At))as(Gl&Eff).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
destruct(YfyN head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z
prior kbuf address lo items kb Mx Gx Rx KeyHead K88 Kpl Order PL Gap After O BA Low Gl Dom Byte)as(Gz&Rz&_&CacheZ).
- destruct Eff as[S|W];[left|now right].
intros ptr H;apply S;intro Bad;pose proof(Yur ev ptr Fr Bad);lia.
- split;[exact Gz|split;[exact Rz|split]].
2:{ split;[|exists row;exact(conj(CacheZ ws row Cx)Sx)].
apply(Yhe x z ws bs row kb pl rows n bo arr tx log builder msg fence first Cx Px).
intros a0 L0 H0;destruct Eff as[S|[W|W]].
- apply S;intro Bad;pose proof(Yur ev a0 Fr Bad);lia.
- apply W;right;lia.
- apply W;left;destruct Order;lia. }
refine(YgKO x z bs pl rows n bo arr tx log builder msg fence first kb(Yj0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head x Gx)Ix ltac:(lia)Order Gl Dom Byte _).
destruct Eff as[S|W];[left|now right].
intros ptr H;apply S;intro Bad;pose proof(Yur ev ptr Fr Bad);lia. }
+destruct(proj2(YgK8 head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))Order PL Gap After O BA Low All Gh Rh Cache)x site args p ls rt v z At Here En Body)as(Post&Iwarm&c&d&_& (fl&Car) &L).
apply(Keep(conj Post Iwarm)).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
pose proof(eq_trans(proj2(YpI _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YDd At))Ev)as Ex.
pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)En Yv7)as ->.
set(e:=set_locals ls(dec_clock x))in*.
destruct(Yfyc head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
ev fl c d prior kbuf address lo items v Mx Fr Ex(All site x At) (Yiv x e fl ev c d eq_refl Car)L
Order PL Gap After O BA Low(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x e eq_refl Gx)
(YcN x e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)Body)as(Wz&_&_&_&Cz).
split.
*apply(Yhe x z ws bs row kb pl rows n bo arr tx log builder msg fence first Cx Px).
intros;apply Wz;lia||assumption.
*exists row;split;[|exact Sx].
exact(Cz ws row kb(YcK x e ws row kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)).
+apply Keep.
*exact(YgoX input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep OriginHead KeyHead(YAL pl bs msg cache ltac:(lia)ltac:(pose proof(proj1 Links)as(gp&_&_&_&_&_&gtop&gbt&gtf&gfm&gmf&gfh&_);lia)Loc)Gh Rh At Here En Body Bound).
*exact(Ygt8 input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep PW Ph Loc Gh Rh At Here En Body Bound).
+pose proof(Ygom input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Position Gh Rh At Here En Body Bound)as Created.
assert(Kx:Ygz x bs target).
{ destruct(proj2(Ylf x bs tx msg fence first target Created Ix))as(hq&item&Pq&Sq&Rq&Wq&Q).
exists hq,item;exact(conj Pq(conj Sq(conj Rq(conj Wq(or_intror Q))))). }
apply Keep.
2:{ exact(Ygt9 input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep PW Ph Loc Kx Gh Rh At Here En Body Bound). }
destruct(Ygoc input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep PW Ph Loc Created Gh Rh At Here En Body Bound Ix Marks)as(Post&CurIx&_);exact(conj Post(fun _=>CurIx)).
Qed.
End Qbjb.
Module Qbjc.
Import Qb9H Qcz QdD.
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
Import QbUF QbgV QGo Qjp QbMi Qbh3 Qbgq Qbgx Qhe QbjY QbjZ Qbjb Qbgz QhH QbZ8 QOZ QbMh Qxl Qwc Q9Q Qbgv Qbgw Qb6 Qqz QbN6 QbNb QbTq QbTr QbTt QbUE QbTu QbZN QbTx QbUa QDN QbNG QbND Qbgb Qty QiA Qar QY QT Quw Qcc Qvl Qan Qr8 Qap Qh2 QaD QaU QAK QdE QQ Qa6 Qab Qai Qao QJ Qb8 QeI Qac Qaa Qm3 QaR QN Qas SiteTracker QG Qaz Qbv QdX Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Local Abbreviation opcode:=(Yi guestFn_op_sstore).
Local Abbreviation original:=(Yi guestFn_get_storage_original).
Theorem YgtB input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>Ybw s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yi guestFn_op_sstore)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n YG<=w2n pl ->Ybc start pl ->Yba start ws ->Ydc h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yak bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(Yi guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->Yrg ev cm kb ->Yj h ev 112=Word cm ->Yj h cm 32=Word target ->Ygz h bs target ->YbG h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->YgC bs pl bo tx log msg fence items cache ->Ycb h bs tx msg fence first target ->G h ->R h ->lreach(Yi guestFn_op_sstore)h site x ->YN site(strlit "get_storage")args ->QJ.entry_call x(strlit "get_storage")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->Yb8 h x bs tx msg fence first.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Created Gh Rh At Here En Run Time.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys Hit))as M.
destruct(YMd h x site args At Here)as(-> &u&op&ol&ort&value&z&Visit&Called&Enter&Read&Resume).
assert(Close:Yl x=Yl z)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock z).
{ pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock t<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eq:clock x=clock z)by(rewrite Resume;reflexivity);lia. }
pose proof(Ygol head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache YoR u read_args M Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Cache Gh Rh Visit Called)as Pre.
destruct(YgoY input ctxt s0 k lower sys head h u z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target YoR read_args op ol ort value
D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep Gh Rh Visit Called Enter Read Tz)as(Tu&Step).
exact(YeO h u x bs tx msg fence first(Pre Tu)
(YeO u z x bs tx msg fence first Step(Ya4 z x bs tx msg fence first Close))).
Qed.
Theorem YgtC input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior address lo items ev kb a b ws cache cm target r X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s L=>Ybw s bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo L in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yi guestFn_op_sstore)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->Yba start ws ->Ydc h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yak bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(Yi guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->Yrg ev cm kb ->Yj h ev 112=Word cm ->Yj h cm 32=Word target ->Ygz h bs target ->YbG h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->YgC bs pl bo tx log msg fence items cache ->Ycb h bs tx msg fence first target ->Yf9 h tx ->w2n log+YJ<=w2n bo ->w2n log+YJ<=floor ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->w2n pl+64<=w2n ws ->Ycf h ws bs ->Yks pl bs msg cache ->G h ->R h items ->YbZ h bs tx ->evaluate(opcode,h)=(r,t) ->Yaf r ->lower<=clock t ->Y7 h bs tx msg fence first X ->(forall q,List.In q items ->Yaw X q) ->G t/\Y7 t bs tx msg fence first X/\exists L,R t L/\(forall q,List.In q L ->Yaw X q).
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Position Marks LB LF Older Above Packet PW Ph Loc Gh Rh Ih Run Good Time RH Away0.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys Hit))as M.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(RO:=fun u:state 64 HostMemory.HostMemory=>Y7 u bs tx msg fence first X).
set(Inv:=fun u=>G u/\RO u/\exists L,R u L/\(forall q,List.In q L ->Yaw X q)).
refine(YgKT h t ev Inv r lower M Ev Fr _ _(conj Gh(conj RH(ex_intro _ items(conj Rh Away0))))Run Good Time).
- intros x y Mx Op(Gx&RX&L&Rx&Ax).
split;[exact(YNB head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Op Gx)|].
split;[|exists L;exact(conj(Yyr x y bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo L Before After Op Rx)Ax)].
destruct Op as(Gl&Dm&B&W).
refine(Yi0 x y bs tx msg fence first X RX Dm B _ W);intros;now rewrite Gl.
- intros site f args x p ls rt v z In At Here(Gx&RX&L&Rx&Ax)En Body Bound.
assert(Keep:(G z/\ R z items) /\(YbZ x bs tx ->YbZ z bs tx) ->Yb8 x z bs tx msg fence first ->Inv z)by(intros((A&B) &_)Cz;exact(conj A(conj(Cz X RX)(ex_intro _ items(conj B Away0))))).
cbn[YVT List.map List.In]in In.
assert(Split:prefix_call f=true \/f=strlit "warm_storage_key" \/f=strlit "get_storage_original" \/f=strlit "get_storage" \/f=strlit "set_storage").
{ destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];[left;reflexivity|left;reflexivity| | | | ];right;auto. }
destruct Split as[Allowed|[->|[->|[->| ->]]]].
+ {
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yz)with scratchStart in Lim;lia).
pose proof(eq_trans(proj2(YpI _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YDd At))Ev)as Ex.
destruct(YIl h x z ev kb bs site f args p ls rt v M Kb Fit ltac:(pose proof(w2n_lt log);lia)At Here Allowed En Body Ex(All site x At))as(Gl&Eff).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
destruct(YfyN head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z
prior(n2w 0)address lo L kb Mx Gx Rx KeyHead K88 Kpl Order PL Gap After O BA Low Gl Dom Byte)as(Gz&Rz&_&CacheZ).
- destruct Eff as[S|W];[left|now right].
intros ptr H;apply S;intro Bad;pose proof(Yur ev ptr Fr Bad);lia.
- split;[exact Gz|split;[|exists L;exact(conj Rz Ax)]].
pose proof Rx as(_& (_&_&_&_&_&RM&_) &_).
refine(YJp x z kb bs pl rows n bo arr tx log builder msg fence first RM K88 ltac:(lia)Order Gl Dom Byte _ X RX).
intros ptr H Buf Block;destruct Eff as[S|[W|W]];[apply S;intro Bad;pose proof(Yur ev ptr Fr Bad);lia|exact(W ptr Buf)|exact(W ptr Block)]. }
+destruct(proj2(YgK8 head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior(n2w 0)address lo items ev kb a b ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))Order PL Gap After O BA Low All Gh Rh Cache)x site args p ls rt v z At Here En Body)as(Post&Iwarm&c&d&_& (fl&Car) &ML).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
pose proof(eq_trans(proj2(YpI _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YDd At))Ev)as Ex.
pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)En Yv7)as ->.
set(e:=set_locals ls(dec_clock x))in*.
destruct(Yfyc head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
ev fl c d prior(n2w 0)address lo L v Mx Fr Ex(All site x At) (Yiv x e fl ev c d eq_refl Car)ML
Order PL Gap After O BA Low(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x e eq_refl Gx)
(YcN x e bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo L Before After eq_refl Rx)Body)as(Wz&Gz&Rz&_&Cz).
split;[exact Gz|split;[|exists L;exact(conj Rz Ax)]].
exact(YgnQ head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
ev fl c d prior(n2w 0)address lo L v ltac:(lia)Mx Fr Ex(All site x At) (Yiv x e fl ev c d eq_refl Car)ML
Order PL Gap After O BA Low(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x e eq_refl Gx)
(YcN x e bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo L Before After eq_refl Rx)Body X(Ya4 x e bs tx msg fence first eq_refl X RX)).
+apply Keep.
*exact(YgoX input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior(n2w 0)address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep OriginHead KeyHead(YAL pl bs msg cache ltac:(lia)ltac:(pose proof(proj1 Links)as(gp&_&_&_&_&_&gtop&gbt&gtf&gfm&gmf&gfh&_);lia)Loc)Gh Rh At Here En Body Bound).
*exact(proj2(YgoY input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior(n2w 0)address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Gh Rh At Here En Body Bound)).
+assert(Ix:YbZ x bs tx).
{ destruct(YMd h x site args At Here)as(_&u&op&ol&ort&value&end0&Visit&Called&Enter&Read&Resume).
assert(Close:Yl x=Yl end0)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock end0).
{ pose proof(evaluate_clock _ _ _ _ Body)as Le;change(clock z<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eq:clock x=clock end0)by(rewrite Resume;reflexivity);lia. }
destruct(YgKU head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior(n2w 0)address lo items ev kb a b ws cache YoR u read_args M Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Cache Gh Rh Ih Visit Called)as(_&_&Iu).
apply(YdO end0 x bs tx Close).
exact(proj2(YgoX input ctxt s0 k lower sys head h u end0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior(n2w 0)address lo items ev kb a b ws cache cm target YoR read_args op ol ort value
D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep OriginHead KeyHead(YAL pl bs msg cache ltac:(lia)ltac:(pose proof(proj1 Links)as(gp&_&_&_&_&_&gtop&gbt&gtf&gfm&gmf&gfh&_);lia)Loc)Gh Rh Visit Called Enter Read Tz)Iu). }
pose proof(YgtB input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior(n2w 0)address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Position Gh Rh At Here En Body Bound)as PreC.
pose proof(Yca h x bs tx msg fence first target PreC Position)as Created.
apply Keep.
2:{ exact(proj2(YgoL input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior(n2w 0)address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep PW Ph Loc Position(fun _=>PreC)Gh Rh At Here En Body Bound Ix)). }
destruct(Ygoc input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior(n2w 0)address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep PW Ph Loc Created Gh Rh At Here En Body Bound Ix Marks)as(Post&CurIx&_);exact(conj Post(fun _=>CurIx)).
+pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yz)with scratchStart in Lim;lia).
destruct(YSr h x ev cm target kb site args p ls rt M Fr Ev Kb Fit Safe Ptr Cell At Here En)as(-> &Addr&KeyArg).
set(y:=set_locals ls(dec_clock x))in*.
destruct(YgtA input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior(n2w 0)address lo items ev kb a b ws cache cm target r site x args D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Position Marks PW Ph Loc Gh Rh Ih Run Time At Here)as(_&R0&Ix&P0&q&C0&S0&Loc0).
destruct(Ygof input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior(n2w 0)address lo items ev kb a b ws cache cm target r site x args D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Position PW Ph Loc Marks Gh Rh Ih Run Time At Here)as(_&Pre).
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Site.
pose proof(YcN x y bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo items Before After eq_refl R0)as Ry.
destruct(Ygt6 input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v ws q
D Map Sys(Yn _ _ _ _ _ _ Hit Site)U P(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y eq_refl Gx)
(YDf y bs pl rows n bo arr tx prior log(n2w 0)kb address builder msg fence first lo items ltac:(lia)Ry)PL Before After LB BA LF Sponge Nib OriginHead(YdO x y bs tx eq_refl Ix) (Yca h y bs tx msg fence first target(YeO h x y bs tx msg fence first(Pre(Yj0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head x Gx)) (Ya4 x y bs tx msg fence first eq_refl))Position)Addr KeyArg Work(Yoi x y ws bs eq_refl P0) (YcK x y ws q kb bs pl rows n bo arr tx log builder msg fence first eq_refl C0)S0 Kpl Older Above Packet Body Bound)as(Gz&_).
destruct(Ygt7 input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v X
D Map Sys(Yn _ _ _ _ _ _ Hit Site)U P(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y eq_refl Gx)
(YDf y bs pl rows n bo arr tx prior log(n2w 0)kb address builder msg fence first lo items ltac:(lia)Ry)PL Before After LB BA LF Sponge Nib OriginHead(YdO x y bs tx eq_refl Ix) (Yca h y bs tx msg fence first target(YeO h x y bs tx msg fence first(Pre(Yj0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head x Gx)) (Ya4 x y bs tx msg fence first eq_refl))Position)Addr KeyArg(Ya4 x y bs tx msg fence first eq_refl X RX)Away0 Kpl Older Above Packet Body Bound)as(RZ&next&Wz&SepZ).
split;[exact Gz|split;[exact RZ|exists next;split;[|exact SepZ]]].
refine(YDf z bs pl rows n bo arr tx prior log kb(n2w 0)address builder msg fence first lo next _ Wz).
change(w2n(n2w 0:word 64))with 0;lia.
Qed.
End Qbjc.
Module Qbjd.
Import Qb9H QlU Qcz QdD.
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
Import QbUF QGo Qjp QIx Qbjc Qhe Qbh6 Qbh7 Qbgz QhH QbZ8 QB3 QbMh Qxl QbTI Qwc Q9Q Qbgo Qbgv Qbgp Qb6 Qqz QbMY QbNb QbTq QbTh QbTr QbZ0 QbZN QbUa QbTy QbNK QbZi QDN QbNG QbEk Qty QbTJ QiA Qar QY QT Qag QUe Qfa FirstDirectRows QRq Qvl QayV QayU Qan Qr8 QaJ Qap Qwo Qh2 QaD Qaww QdE QQ Qxn Qab Qai Qce Qaf Qc2 QJ QaV Qb8 QeI Qac Qah Qaa Q8D QaR QN Qas SiteTracker Qdv QG Qaz Qbv Qae QdX Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Theorem YgtD input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target X items ws cache watch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys YA s ->lower<=clock(snd(evaluate(main,sys))) ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->Yf9 s tx ->YbZ s bs tx ->YH ev ->w2n rec+104<=w2n ev ->YhG s ev rec ->Ydc s bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals s)Yef=Some(ValWord kb) ->Yrg ev cm kb ->Yj s ev 112=Word cm ->Yj s cm 32=Word target ->Ycb s bs tx msg fence first target ->Yba start ws ->w2n pl+64<=w2n ws ->Ycf s ws bs ->Yks pl bs msg cache ->YbG s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->YgC bs pl bo tx log msg fence items cache ->Ybw s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ->G s ->eval s Yaq=Some(ValWord(n2w 85)) ->evaluate(YA,s)=(None,t) ->Y7 s bs tx msg fence first X ->(forall q,List.In q items ->Yaw X q) ->YKB ev watch ->scratchStart<=w2n watch ->w2n rec<=w2n watch ->Ya5 t ev rec/\Y7 t bs tx msg fence first X/\
exists L,Ybw t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L/\
(forall q,List.In q L ->Yaw X q).
Proof.
intros D start main builder G M Base Sys Path Time U P Sponge Nib OriginHead Kpl PL KeyGap After O BA LowFloor Older Above Packet Marks Reads Fr Gap Live R K0 Safe Ptr Cell Position Work PW Placed Loc Prefix Sep Rows Gs Fetch Run RX Away0 Off High Level.
pose proof(Yn _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp&_&_&_&Hp&_&Top&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(Yfw input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(YHj input ctxt s0 k sys D Sys)as(bs0&Bs0&All).
destruct(All _ _ Path)as(Bs' &_);rewrite Bs in Bs';injection Bs' as<-.
assert(Fresh:reached QG.entry_call start Qc2.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite YFk;constructor]. }
destruct(YG2 start sys Qc2.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)as(kb0&Low&_&Init&Ksys&_).
destruct evm_startup_checks as(_&_&Stable&_).
destruct fresh_checks as(_&_&Keep).
assert(Key:FLOOKUP(globals s)Yef=Some(ValWord kb0)).
{ rewrite(proj2(Yal _ _ Stable _ _ _ _(YP _ _(proj1 M)_ _ Sys)Keep Path));exact Ksys. }
pose proof(path_mapped _ _ _ _ M Site)as Ms.
rewrite K0 in Key;injection Key as<-.
rename K0 into Key.
assert(K88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(Post:=fun items=>Y7 t bs tx msg fence first X/\(forall q,List.In q items ->Yaw X q)).
set(Q:=fun items(x:state 64 HostMemory.HostMemory)=>memaddrs t=memaddrs x ->be t=be x ->
(forall name,List.In name Yl2 ->FLOOKUP(globals t)name=FLOOKUP(globals x)name) ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory x a) ->Post items).
assert(KeepQ:forall items x y,YTB x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q items x ->Q items y).
{ intros L0 x y Frame W H Dm Byte Keys Words.
apply H;[rewrite Dm|rewrite Byte|intros name I;rewrite Keys by exact I|intros q L;rewrite Words by exact L;exact(W q L)];destruct Frame as[Eq|(_&D' &B' &K' &_)];try assumption.
- exact(f_equal(@memaddrs 64 _)Eq).
- exact(f_equal(@be 64 _)Eq).
- now rewrite(f_equal(@globals 64 _)Eq:globals y=globals x).
- apply K';apply in_or_app;now left. }
assert(Result:(exists L,Ybw t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L/\Q L t) /\Ya5 t ev rec).
2:{ destruct Result as((L&Rt&Qt) &St).
destruct(Qt eq_refl eq_refl(fun _ _=>eq_refl)(fun _ _=>eq_refl))as(RtX&AtL).
exact(conj St(conj RtX(ex_intro _ L(conj Rt AtL)))). }
refine(YgJd Q KeepQ main sys s t ev rec bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo
Path Fetch Ms Fr Gap(YcE s ev rec(proj1 Live))Before After _ Run).
intros h y r Body Eq Eval Good.
change(reached main sys(Yi guestFn_op_sstore)h)in Body.
change(evaluate(Yi guestFn_op_sstore,h)=(r,y))in Eval.
pose proof(f_equal(@Yy _)Eq:Yy h=Yy s)as Data.
pose proof(Yol s h bs pl rows n bo arr tx log builder msg fence first ev a b Data(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)R)as Ready.
pose proof(Ys2 s h ev rec Data Live)as Stack.
pose proof(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h Eq Gs)as OrigGh.
assert(Gh:Ybr h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h).
{ exact(conj(proj1 OrigGh)(conj(proj1(proj2 OrigGh))(fun _ _=>eq_refl))). }
pose proof(Ykk input ctxt s0 k sys _ h D Sys Body)as HandlerNib.
pose proof(YcN s h bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items Before After Eq Rows)as Rh.
pose proof(YcK s h ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Prefix)as Ch.
assert(Kh:FLOOKUP(globals h)Yef=Some(ValWord kb))by(rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Key).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Body))as Mh.
assert(Sk:forall p u,reached(Yi guestFn_op_sstore)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros p u At;exact(proj2(All p u(Yn _ _ _ _ _ _ Body At))). }
pose proof(N.le_trans _ _ _ Time(YaO _ _ _ _ Body))as End;rewrite Eval in End.
unfold Yj in Ptr,Cell;rewrite<-(f_equal(@memory 64 _)Eq:memory h=memory s)in Ptr,Cell.
pose proof(Yca s h bs tx msg fence first target(Ya4 s h bs tx msg fence first Eq)Position)as Created.
destruct(proj2(Ylf h bs tx msg fence first target Created(YdO s h bs tx Eq Reads)))as(hq&item&Pq&Sq&Rq&Wq&Qr).
assert(BlockKey:Ygz h bs target)by(exists hq,item;exact(conj Pq(conj Sq(conj Rq(conj Wq(or_intror Qr)))))).
destruct(YgtC input ctxt s0 k lower sys h h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first address lo items ev kb a b ws cache cm target r X D M Sys Body U P Sponge Nib HandlerNib Work Ready(proj1(proj1(proj1 Stack)))Fr Kh Kh K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia)
(fun q u L=>Sk q u(Yac _ _ _ _ L))Safe Ptr Cell BlockKey Ch Sep Created(proj2(Ygw s h tx msg Eq)Marks)O LowFloor Older Above Packet PW(Yoi s h ws bs Eq Placed)Loc Gh Rh(YdO s h bs tx Eq Reads)Eval Good End(Ya4 s h bs tx msg fence first Eq X RX)Away0)as(Gy&RY&L0&Ry&Ay).
split.
{ exists L0;split;[exact Ry|].
intros Dm Byte Keys Words;split;[|exact Ay].
pose proof RY as(top&_&_&_&H&A&Lim&_).
refine(Ytw y t bs tx msg fence first X top top RY _).
constructor;[exact H|unfold Yo;rewrite Keys by(cbn;tauto);exact H|exact A|exact(conj(N.le_refl _)Lim)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dm|exact Byte|].
intros addr Bound;apply Words;exact(N.le_trans _ _ _ Bound Lim). }
enough(Ya5 y ev rec/\memory y watch=memory h watch)as StW by exact(proj1 StW).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yz)with scratchStart in Top;lia).
assert(RoomSk:w2n(YE bs)+52<=scratchStart)by(change(w2n Yz)with scratchStart in Top;lia).
pose proof(proj1(proj2(proj1 Stack)))as(base&cap&sp&_&_&Sp&LeSp&_).
assert(BelowSp:w2n sp<=w2n watch)by lia.
refine(YgW2 h y ev rec r lower kb bs watch sp Sp Off High Mh Fr Kh Fit RoomSk(fun q u L=>Sk q u(Yac _ _ _ _ L))_(proj1(proj1 Stack))Eval Good End).
intros site f args x p ls rt v z[<-|[<-|[<-|[<-|[]]]]]At Here Px Sx En Call Bound.
- destruct(proj2(YgoI h h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b ws cache Mh Ready(proj1(proj1(proj1 Stack)))Fr Kh Kh K88 Kpl(Sk _ _(reached_root _ _))Order PL KeyGap After ltac:(lia)BA ltac:(lia)
(fun q u L=>Sk q u(Yac _ _ _ _ L))Gh Rh Ch)x site args p ls rt v z At Here En Call)as(_&_&c&d&Tables).
split;[exact(Yfyr x z bs pl rows n bo arr tx log builder msg fence first ev rec c d args p ls rt v(path_mapped _ _ _ _ Mh(Yac _ _ _ _ At))Fr Px Tables(Sk _ _(Yac _ _ _ _ At))Order En Call)|].
pose proof(path_mapped _ _ _ _ Mh(Yac _ _ _ _ At))as Mx.
pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)En Yv7)as ->.
destruct Tables as(Rx&_&Links).
pose proof(YhM x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ Rx eq_refl eq_refl eq_refl eq_refl)as Rx'.
exact(YfaX(set_locals ls(dec_clock x))z ev bs pl rows n bo arr tx log builder msg fence first v
Mx Rx' (proj1 Px)Fr Links(Sk _ _(Yac _ _ _ _ At))Order Call watch High).
- destruct(YgoJ h h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b site args ws cache Mh Ready(proj1(proj1(proj1 Stack)))Fr Kh Kh K88 Kpl(Sk _ _(reached_root _ _))Order PL KeyGap After ltac:(lia)BA ltac:(lia)
(fun q u L=>Sk q u(Yac _ _ _ _ L))Gh Rh Ch At Here)as(_&Gx&_&Cx&Keys&Shape).
subst site.
pose proof(YVS h x ev cm target kb Mh Fr(proj1(proj1(proj1 Stack)))Kh Fit Safe Ptr Cell At)as T.
destruct(YMc x target args p ls rt(Yc2 _ _ _ _(proj1 Mh)At)T Here En)as(-> &Addr).
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Visit.
set(c:=set_locals ls(dec_clock x))in*.
split.
+exact(YgoF input ctxt s0 k lower sys c z bs pl rows n bo arr tx log builder msg fence first target v ws cache kb ev rec
D M Base Sys(Yn _ _ _ _ _ _ Body Visit)U P Work Bs0 ltac:(lia)Fr(Yqw x c ev rec eq_refl Px)
(Yj0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h c(Yco h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx))
(YcK x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)
(YhU x c bs target eq_refl(Keys target BlockKey))Addr Call Bound).
+exact(YgoH input ctxt s0 k lower sys c z bs pl rows n bo arr tx log builder msg fence first target v ws cache kb sp watch
D M Base Sys(Yn _ _ _ _ _ _ Body Visit)U P Work Bs0 ltac:(lia)Sx High BelowSp(Yj0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h c(Yco h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx))
(YcK x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)
(YhU x c bs target eq_refl(Keys target BlockKey))Addr Call Bound).
-
assert(Ix:YbZ x bs tx).
{ destruct(YMd h x site args At Here)as(_&u&op&ol&ort&value&end0&Visit&Called&Enter&Read&Resume).
assert(Close:Yl x=Yl end0)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock end0).
{ pose proof(evaluate_clock _ _ _ _ Call)as Le;change(clock z<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eclk:clock x=clock end0)by(rewrite Resume;reflexivity);lia. }
destruct(YgKU h h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b ws cache YoR u read_args Mh Ready(proj1(proj1(proj1 Stack)))Fr Kh Kh K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia) (fun q u L=>Sk q u(Yac _ _ _ _ L))Ch Gh Rh(YdO s h bs tx Eq Reads)Visit Called)as(_&_&Iu).
apply(YdO end0 x bs tx Close).
exact(proj2(YgoX input ctxt s0 k lower sys h h u end0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b ws cache cm target YoR read_args op ol ort value
D M Sys Body U P Sponge Nib Work Ready(proj1(proj1(proj1 Stack)))Fr Kh K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia) (fun q u L=>Sk q u(Yac _ _ _ _ L))Safe Ptr Cell BlockKey Ch Sep HandlerNib Kh(YAL pl bs msg cache ltac:(lia)ltac:(lia)Loc)Gh Rh Visit Called Enter Read Tz)Iu). }
exact(Ygox input ctxt s0 k lower sys h h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b ws cache cm target site args p ls rt v sp watch rec D M Sys Body U P Sponge Nib HandlerNib Work Ready(proj1(proj1(proj1 Stack)))Fr Kh Kh K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia)
(fun q u L=>Sk q u(Yac _ _ _ _ L))Safe Ptr Cell BlockKey Ch Sep PW(Yoi s h ws bs Eq Placed)Loc Created Gh Rh At Here En Call Bound Ix Base Bs0 Sx High BelowSp Px).
-
destruct(Ygof input ctxt s0 k lower sys h h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b ws cache cm target r site x args D M Sys Body U P Sponge Nib HandlerNib Work Ready(proj1(proj1(proj1 Stack)))Fr Kh Kh K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia)
(fun q u L=>Sk q u(Yac _ _ _ _ L))Safe Ptr Cell BlockKey Ch Sep
Created PW(Yoi s h ws bs Eq Placed)Loc(proj2(Ygw s h tx msg Eq)Marks)Gh Rh(YdO s h bs tx Eq Reads)Eval End At Here)as((Gx&Rx&Ix&_) &Pre).
destruct(YSr h x ev cm target kb site args p ls rt Mh Fr(proj1(proj1(proj1 Stack)))Kh Fit Safe Ptr Cell At Here En)as(-> &Addr&KeyArg).
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Visit.
set(c:=set_locals ls(dec_clock x))in*.
pose proof(Yco h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)as Gc.
pose proof(YcN x c bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items Before After eq_refl Rx)as Rc.
pose proof(Yca h c bs tx msg fence first target(YeO h x c bs tx msg fence first(Pre(Yj0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h x Gx))
(Ya4 x c bs tx msg fence first eq_refl))Created)as Kc.
exact(Ygot input ctxt s0 k lower sys h c z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first first kb address lo items target v ev rec sp watch
D M Sys(Yn _ _ _ _ _ _ Body Visit)U P Gc(YDf c bs pl rows n bo arr tx first log(n2w 0)kb address builder msg fence first lo items ltac:(lia)Rc)PL Before After ltac:(lia)BA ltac:(lia)Sponge Nib HandlerNib Kc(YdO x c bs tx eq_refl Ix)Addr KeyArg Call Bound(YgJ3 x args ls rt(Yc2 _ _ _ _(proj1 Mh)At)En)Fr(Yqw x c ev rec eq_refl Px)Sx BelowSp High).
Qed.
End Qbjd.
Module Qbje.
Import Qb9H Qcz QdD.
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
Import QbUF QGo Q0x Qjp QbMi Qbh3 Qbgx Qhe QbjY Qbjb Qbgz QhH QbZ8 QOZ QbMh Qxl Qwc QbT1 Q9Q Qbgv Qbja Qb6 Qqz QbN6 QbNb QbTq QbTr QbTt QbUE QbTu QbZN QbTx QbUa QDN QbNG QbND Qty QiA Qar QY QT Quw Qcc Qvl Qan Qr8 Qap Qh2 QaD QaU QAK QdE QQ Qa6 Qab Qai QJ Qb8 QeI Qac Qaa QN SiteTracker QG Qaz Qbv Qae QdX Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Local Abbreviation opcode:=(Yi guestFn_op_sstore).
Local Abbreviation original:=(Yi guestFn_get_storage_original).
Theorem YgtE input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior address lo items ev kb a b ws cache cm target r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s L=>Ybw s bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo L in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yi guestFn_op_sstore)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->Yba start ws ->Ydc h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yak bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(Yi guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->Yrg ev cm kb ->Yj h ev 112=Word cm ->Yj h cm 32=Word target ->Ygz h bs target ->YbG h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->YgC bs pl bo tx log msg fence items cache ->Ycb h bs tx msg fence first target ->Yf9 h tx ->w2n log+YJ<=w2n bo ->w2n log+YJ<=floor ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->w2n pl+64<=w2n ws ->Ycf h ws bs ->Yks pl bs msg cache ->G h ->R h items ->YbZ h bs tx ->evaluate(opcode,h)=(r,t) ->Yaf r ->lower<=clock t ->G t/\exists L,R t L/\Ycf t ws bs/\exists next,YbG t ws next kb bs pl rows n bo arr tx log builder msg fence first/\
YgC bs pl bo tx log msg fence L next/\Yks pl bs msg next/\(forall base,Yo h base ->cache_carry base cache next).
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Position Marks LB LF Older Above Packet PW Ph Loc Gh Rh Ih Run Good Time.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys Hit))as M.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(C:=fun(u:state 64 HostMemory)L=>Ycf u ws bs/\exists next,YbG u ws next kb bs pl rows n bo arr tx log builder msg fence first/\
YgC bs pl bo tx log msg fence L next/\Yks pl bs msg next/\(forall base,Yo h base ->cache_carry base cache next)).
set(Inv:=fun u=>G u/\exists L,R u L/\C u L).
assert(LimBs:w2n bs<=scratchStart).
{ pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
change(w2n Yz)with scratchStart in Lim;lia. }
refine(YgKT h t ev Inv r lower M Ev Fr _ _(conj Gh(ex_intro _ items(conj Rh(conj Ph(ex_intro _ cache(conj Cache(conj Sep(conj Loc(fun _ _ _ Clear _=>Clear)))))))))Run Good Time).
- intros x y Mx Op(Gx&L&Rx&Px&row&Cx&Sx).
split;[exact(YNB head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Op Gx)|].
exists L;split;[exact(Yyr x y bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo L Before After Op Rx)|].
destruct Op as(Gl&Dm&B&W).
split.
+apply(Yhe x y ws bs row kb pl rows n bo arr tx log builder msg fence first Cx Px);intros;apply W;lia.
+exists row;split;[|exact Sx].
refine(YxV ws row kb bs pl rows n bo arr tx log builder msg fence first x y _ _ Dm B W Cx);intros;now rewrite Gl.
- intros site f args x p ls rt v z In At Here(Gx&L&Rx&Px&row&Cx&Sx)En Body Bound.
assert(Keep:(G z/\ R z items) /\(YbZ x bs tx ->YbZ z bs tx) ->C z items ->Inv z)by(intros((A&B) &_)Cz;exact(conj A(ex_intro _ items(conj B Cz)))).
cbn[YVT List.map List.In]in In.
assert(Split:prefix_call f=true \/f=strlit "warm_storage_key" \/f=strlit "get_storage_original" \/f=strlit "get_storage" \/f=strlit "set_storage").
{ destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];[left;reflexivity|left;reflexivity| | | | ];right;auto. }
destruct Split as[Allowed|[->|[->|[->| ->]]]].
+ {
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yz)with scratchStart in Lim;lia).
pose proof(eq_trans(proj2(YpI _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YDd At))Ev)as Ex.
destruct(YIl h x z ev kb bs site f args p ls rt v M Kb Fit ltac:(pose proof(w2n_lt log);lia)At Here Allowed En Body Ex(All site x At))as(Gl&Eff).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
destruct(YfyN head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z
prior(n2w 0)address lo L kb Mx Gx Rx KeyHead K88 Kpl Order PL Gap After O BA Low Gl Dom Byte)as(Gz&Rz&_&CacheZ).
- destruct Eff as[S|W];[left|now right].
intros ptr H;apply S;intro Bad;pose proof(Yur ev ptr Fr Bad);lia.
- split;[exact Gz|exists L;split;[exact Rz|split;[|exists row;exact(conj(CacheZ ws row Cx)Sx)]]].
apply(Yhe x z ws bs row kb pl rows n bo arr tx log builder msg fence first Cx Px).
intros a0 L0 H0;destruct Eff as[S|[W|W]].
+apply S;intro Bad;pose proof(Yur ev a0 Fr Bad);lia.
+apply W;right;lia.
+apply W;left;destruct Order;lia. }
+destruct(proj2(YgK8 head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior(n2w 0)address lo items ev kb a b ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))Order PL Gap After O BA Low All Gh Rh Cache)x site args p ls rt v z At Here En Body)as(Post&Iwarm&c&d&_& (fl&Car) &ML).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
pose proof(eq_trans(proj2(YpI _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YDd At))Ev)as Ex.
pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)En Yv7)as ->.
set(e:=set_locals ls(dec_clock x))in*.
destruct(Yfyc head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
ev fl c d prior(n2w 0)address lo L v Mx Fr Ex(All site x At) (Yiv x e fl ev c d eq_refl Car)ML
Order PL Gap After O BA Low(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x e eq_refl Gx)
(YcN x e bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo L Before After eq_refl Rx)Body)as(Wz&Gz&Rz&_&Cz).
split;[exact Gz|exists L;split;[exact Rz|split]].
*apply(Yhe x z ws bs row kb pl rows n bo arr tx log builder msg fence first Cx Px).
intros;apply Wz;lia||assumption.
*exists row;split;[|exact Sx].
exact(Cz ws row kb(YcK x e ws row kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)).
+apply Keep.
*exact(YgoX input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior(n2w 0)address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep OriginHead KeyHead(YAL pl bs msg cache ltac:(lia)ltac:(pose proof(proj1 Links)as(gp&_&_&_&_&_&gtop&gbt&gtf&gfm&gmf&gfh&_);lia)Loc)Gh Rh At Here En Body Bound).
*exact(Ygt8 input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior(n2w 0)address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep PW Ph Loc Gh Rh At Here En Body Bound).
+assert(Ix:YbZ x bs tx).
{ destruct(YMd h x site args At Here)as(_&u&op&ol&ort&value&end0&Visit&Called&Enter&Read&Resume).
assert(Close:Yl x=Yl end0)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock end0).
{ pose proof(evaluate_clock _ _ _ _ Body)as Le;change(clock z<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eq:clock x=clock end0)by(rewrite Resume;reflexivity);lia. }
destruct(YgKU head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior(n2w 0)address lo items ev kb a b ws cache YoR u read_args M Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Cache Gh Rh Ih Visit Called)as(_&_&Iu).
apply(YdO end0 x bs tx Close).
exact(proj2(YgoX input ctxt s0 k lower sys head h u end0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior(n2w 0)address lo items ev kb a b ws cache cm target YoR read_args op ol ort value
D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep OriginHead KeyHead(YAL pl bs msg cache ltac:(lia)ltac:(pose proof(proj1 Links)as(gp&_&_&_&_&_&gtop&gbt&gtf&gfm&gmf&gfh&_);lia)Loc)Gh Rh Visit Called Enter Read Tz)Iu). }
pose proof(Ygom input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior(n2w 0)address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Position Gh Rh At Here En Body Bound)as Created.
assert(Kx:Ygz x bs target).
{ destruct(proj2(Ylf x bs tx msg fence first target Created Ix))as(hq&item&Pq&Sq&Rq&Wq&Q).
exists hq,item;exact(conj Pq(conj Sq(conj Rq(conj Wq(or_intror Q))))). }
apply Keep.
2:{ exact(Ygt9 input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior(n2w 0)address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep PW Ph Loc Kx Gh Rh At Here En Body Bound). }
destruct(Ygoc input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior(n2w 0)address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep PW Ph Loc Created Gh Rh At Here En Body Bound Ix Marks)as(Post&CurIx&_);exact(conj Post(fun _=>CurIx)).
+pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yz)with scratchStart in Lim;lia).
destruct(YSr h x ev cm target kb site args p ls rt M Fr Ev Kb Fit Safe Ptr Cell At Here En)as(-> &Addr&KeyArg).
set(y:=set_locals ls(dec_clock x))in*.
destruct(YgtA input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior(n2w 0)address lo items ev kb a b ws cache cm target r site x args D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Position Marks PW Ph Loc Gh Rh Ih Run Time At Here)as(_&R0&Ix&P0&q&C0&S0&Loc0).
destruct(Ygof input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior(n2w 0)address lo items ev kb a b ws cache cm target r site x args D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Position PW Ph Loc Marks Gh Rh Ih Run Time At Here)as(_&Pre).
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Site.
pose proof(YcN x y bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo items Before After eq_refl R0)as Ry.
destruct(Ygt6 input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v ws q
D Map Sys(Yn _ _ _ _ _ _ Hit Site)U P(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y eq_refl Gx)
(YDf y bs pl rows n bo arr tx prior log(n2w 0)kb address builder msg fence first lo items ltac:(lia)Ry)PL Before After LB BA LF Sponge Nib OriginHead(YdO x y bs tx eq_refl Ix) (Yca h y bs tx msg fence first target(YeO h x y bs tx msg fence first(Pre(Yj0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head x Gx)) (Ya4 x y bs tx msg fence first eq_refl))Position)Addr KeyArg Work(Yoi x y ws bs eq_refl P0) (YcK x y ws q kb bs pl rows n bo arr tx log builder msg fence first eq_refl C0)S0 Kpl Older Above Packet Body Bound)as(Gz&next&Wz&Pz&Cz&Sz).
split;[exact Gz|exists next;split;[|exact(conj Pz(ex_intro _ q(conj Cz(conj Sz Loc0))))]].
refine(YDf z bs pl rows n bo arr tx prior log kb(n2w 0)address builder msg fence first lo next _ Wz).
change(w2n(n2w 0:word 64))with 0;lia.
Qed.
End Qbje.
Module Qbjf.
Import Qb9H QlU.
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
Import QbUF Qij QGo Q0x Qjp QIx Qhe Qbh6 Qbje Qbh7 Qbgz QhH QbZ8 QB3 QbMh Qxl QbTI Qwc QbT1 Q9Q Qbgo Qbgv Qbgp Qb6 Qqz QbMY QbNb QbTq QbTh QbTr QbZ0 QbZN QbUa QbTy QbNK QbZi QDN QbNG QbEk Qty QbTJ QiA Qar QY QT Qag QUe Qfa FirstDirectRows QRq Qvl QayV QayU Qan Qr8 QaJ Qap Qwo Qh2 QaD Qaww QdE QQ Qab Qai Qce Qaf Qc2 QJ QaV Qb8 QeI Qac Qah Qaa Q8D QN SiteTracker Qdv QG Qaz Qbv Qae QdX Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Theorem YgtF input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target ws cache items watch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys YA s ->lower<=clock(snd(evaluate(main,sys))) ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n YG<=w2n pl ->Ybc start pl ->(exists p,reached main sys p head) ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->Yf9 s tx ->YbZ s bs tx ->YH ev ->w2n rec+104<=w2n ev ->YhG s ev rec ->Ydc s bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals s)Yef=Some(ValWord kb) ->Yrg ev cm kb ->Yj s ev 112=Word cm ->Yj s cm 32=Word target ->Ycb s bs tx msg fence first target ->Yba start ws ->w2n pl+64<=w2n ws ->Ycf s ws bs ->Yks pl bs msg cache ->YbG s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->YgC bs pl bo tx log msg fence items cache ->Ybw s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ->G s ->eval s Yaq=Some(ValWord(n2w 85)) ->evaluate(YA,s)=(None,t) ->YKB ev watch ->scratchStart<=w2n watch ->w2n rec<=w2n watch ->G t/\Ya5 t ev rec/\exists L,Ybw t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L/\
Ycf t ws bs/\exists next,YbG t ws next kb bs pl rows n bo arr tx log builder msg fence first/\
YgC bs pl bo tx log msg fence L next/\Yks pl bs msg next/\
(forall base,Yo s base ->cache_carry base cache next).
Proof.
intros D start main builder G M Base Sys Path Time U P Sponge Nib HeadPath Kpl PL KeyGap After O BA LowFloor Older Above Packet Marks Reads Fr Gap Live R K0 Safe Ptr Cell Position Work PW Placed Loc Prefix Sep Rows Gs Fetch Run Off High Level.
pose proof(Yn _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp&_&_&_&Hp&_&Top&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(Yfw input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(YHj input ctxt s0 k sys D Sys)as(bs0&Bs0&All).
destruct(All _ _ Path)as(Bs' &_);rewrite Bs in Bs';injection Bs' as<-.
assert(Fresh:reached QG.entry_call start Qc2.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite YFk;constructor]. }
destruct(YG2 start sys Qc2.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)as(kb0&Low&_&Init&Ksys&_).
destruct evm_startup_checks as(_&_&Stable&_).
destruct fresh_checks as(_&_&Keep).
assert(Key:FLOOKUP(globals s)Yef=Some(ValWord kb0)).
{ rewrite(proj2(Yal _ _ Stable _ _ _ _(YP _ _(proj1 M)_ _ Sys)Keep Path));exact Ksys. }
pose proof(path_mapped _ _ _ _ M Site)as Ms.
rewrite K0 in Key;injection Key as<-.
rename K0 into Key.
destruct HeadPath as(phead&AtHead).
pose proof(Ykk input ctxt s0 k sys phead head D Sys AtHead)as OriginHead.
assert(KeyHead:FLOOKUP(globals head)Yef=Some(ValWord kb)).
{ rewrite(proj2(Yal _ _ Stable _ _ _ _(YP _ _(proj1 M)_ _ Sys)Keep AtHead));exact Ksys. }
assert(K88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(Post:=fun items=>Ycf t ws bs/\exists next,YbG t ws next kb bs pl rows n bo arr tx log builder msg fence first/\
YgC bs pl bo tx log msg fence items next/\Yks pl bs msg next/\(forall base,Yo s base ->cache_carry base cache next)).
set(Q:=fun items(x:state 64 HostMemory.HostMemory)=>G x/\ (memaddrs t=memaddrs x ->be t=be x ->
(forall name,List.In name Yl2 ->FLOOKUP(globals t)name=FLOOKUP(globals x)name) ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory x a) ->Post items)).
assert(KeepQ:forall items x y,YTB x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q items x ->Q items y).
{ intros L0 x y Frame W(Gx&H);split.
{ destruct Frame as[Eq|(Mx&Dm&Byte&Keys&Idx)].
- exact(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx).
- exact(Yvb head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Dm Byte Keys Idx W Gx). }
intros Dm Byte Keys Words.
apply H;[rewrite Dm|rewrite Byte|intros name I;rewrite Keys by exact I|intros q L;rewrite Words by exact L;exact(W q L)];destruct Frame as[Eq|(_&D' &B' &K' &_)];try assumption.
- exact(f_equal(@memaddrs 64 _)Eq).
- exact(f_equal(@be 64 _)Eq).
- now rewrite(f_equal(@globals 64 _)Eq:globals y=globals x).
- apply K';apply in_or_app;now left. }
assert(Result:(exists L,Ybw t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L/\Q L t) /\Ya5 t ev rec).
2:{ destruct Result as((L&Rt& (Gt&Qt)) &St).
split;[exact Gt|split;[exact St|]].
exists L;exact(conj Rt(Qt eq_refl eq_refl(fun _ _=>eq_refl)(fun _ _=>eq_refl))). }
refine(YgJd Q KeepQ main sys s t ev rec bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo
Path Fetch Ms Fr Gap(YcE s ev rec(proj1 Live))Before After _ Run).
intros h y r Body Eq Eval Good.
change(reached main sys(Yi guestFn_op_sstore)h)in Body.
change(evaluate(Yi guestFn_op_sstore,h)=(r,y))in Eval.
pose proof(f_equal(@Yy _)Eq:Yy h=Yy s)as Data.
pose proof(Yol s h bs pl rows n bo arr tx log builder msg fence first ev a b Data(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)R)as Ready.
pose proof(Ys2 s h ev rec Data Live)as Stack.
pose proof(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h Eq Gs)as Gh.
pose proof(YcN s h bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items Before After Eq Rows)as Rh.
pose proof(YcK s h ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Prefix)as Ch.
assert(Kh:FLOOKUP(globals h)Yef=Some(ValWord kb))by(rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Key).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Body))as Mh.
assert(Sk:forall p u,reached(Yi guestFn_op_sstore)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros p u At;exact(proj2(All p u(Yn _ _ _ _ _ _ Body At))). }
pose proof(N.le_trans _ _ _ Time(YaO _ _ _ _ Body))as End;rewrite Eval in End.
unfold Yj in Ptr,Cell;rewrite<-(f_equal(@memory 64 _)Eq:memory h=memory s)in Ptr,Cell.
pose proof(Yca s h bs tx msg fence first target(Ya4 s h bs tx msg fence first Eq)Position)as Created.
destruct(proj2(Ylf h bs tx msg fence first target Created(YdO s h bs tx Eq Reads)))as(hq&item&Pq&Sq&Rq&Wq&Qr).
assert(BlockKey:Ygz h bs target)by(exists hq,item;exact(conj Pq(conj Sq(conj Rq(conj Wq(or_intror Qr)))))).
destruct(YgtE input ctxt s0 k lower sys head h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first address lo items ev kb a b ws cache cm target r D M Sys Body U P Sponge Nib OriginHead Work Ready(proj1(proj1(proj1 Stack)))Fr Kh KeyHead K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia)
(fun q u L=>Sk q u(Yac _ _ _ _ L))Safe Ptr Cell BlockKey Ch Sep Created(proj2(Ygw s h tx msg Eq)Marks)O LowFloor Older Above Packet PW(Yoi s h ws bs Eq Placed)Loc Gh Rh(YdO s h bs tx Eq Reads)Eval Good End)as(Gy&L0&Ry&Py&next&Cy&Sn&Locations&Carry).
split.
{ exists L0;split;[exact Ry|split;[exact Gy|]].
intros Dm Byte Keys Words.
assert(Ws:FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals y)(strlit "ws")).
{ rewrite(Yar _ _(proj1 ws_pointer_after_init) (YA,s)(proj1 Ms)eq_refl _ _ Run).
pose proof(proj1 Prefix)as(_&_&_&_&_&Ws&_).
pose proof(proj1 Cy)as(_&_&_&_&_&Wy&_).
exact(eq_trans Ws(eq_sym Wy)). }
split.
- apply(Yhe y t ws bs next kb pl rows n bo arr tx log builder msg fence first Cy Py).
intros;apply Words;assert(Lim:w2n hp<=scratchStart)by exact Top;lia.
- exists next;split.
2:{ split;[exact Sn|split;[exact Locations|]].
intros base Hbase;apply(Carry base).
unfold Yo;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Hbase. }
exact(YxV ws next kb bs pl rows n bo arr tx log builder msg fence first y t Keys Ws Dm Byte Words Cy).
}
enough(Ya5 y ev rec/\memory y watch=memory h watch)as StW by exact(proj1 StW).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yz)with scratchStart in Top;lia).
assert(RoomSk:w2n(YE bs)+52<=scratchStart)by(change(w2n Yz)with scratchStart in Top;lia).
pose proof(proj1(proj2(proj1 Stack)))as(base&cap&sp&_&_&Sp&LeSp&_).
assert(BelowSp:w2n sp<=w2n watch)by lia.
refine(YgW2 h y ev rec r lower kb bs watch sp Sp Off High Mh Fr Kh Fit RoomSk(fun q u L=>Sk q u(Yac _ _ _ _ L))_(proj1(proj1 Stack))Eval Good End).
intros site f args x p ls rt v z[<-|[<-|[<-|[<-|[]]]]]At Here Px Sx En Call Bound.
- destruct(proj2(YgoI head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b ws cache Mh Ready(proj1(proj1(proj1 Stack)))Fr Kh KeyHead K88 Kpl(Sk _ _(reached_root _ _))Order PL KeyGap After ltac:(lia)BA ltac:(lia)
(fun q u L=>Sk q u(Yac _ _ _ _ L))Gh Rh Ch)x site args p ls rt v z At Here En Call)as(_&_&c&d&Tables).
split;[exact(Yfyr x z bs pl rows n bo arr tx log builder msg fence first ev rec c d args p ls rt v(path_mapped _ _ _ _ Mh(Yac _ _ _ _ At))Fr Px Tables(Sk _ _(Yac _ _ _ _ At))Order En Call)|].
pose proof(path_mapped _ _ _ _ Mh(Yac _ _ _ _ At))as Mx.
pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)En Yv7)as ->.
destruct Tables as(Rx&_&Links).
pose proof(YhM x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ Rx eq_refl eq_refl eq_refl eq_refl)as Rx'.
exact(YfaX(set_locals ls(dec_clock x))z ev bs pl rows n bo arr tx log builder msg fence first v
Mx Rx' (proj1 Px)Fr Links(Sk _ _(Yac _ _ _ _ At))Order Call watch High).
- destruct(YgoJ head h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b site args ws cache Mh Ready(proj1(proj1(proj1 Stack)))Fr Kh KeyHead K88 Kpl(Sk _ _(reached_root _ _))Order PL KeyGap After ltac:(lia)BA ltac:(lia)
(fun q u L=>Sk q u(Yac _ _ _ _ L))Gh Rh Ch At Here)as(_&Gx&_&Cx&Keys&Shape).
subst site.
pose proof(YVS h x ev cm target kb Mh Fr(proj1(proj1(proj1 Stack)))Kh Fit Safe Ptr Cell At)as T.
destruct(YMc x target args p ls rt(Yc2 _ _ _ _(proj1 Mh)At)T Here En)as(-> &Addr).
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Visit.
set(c:=set_locals ls(dec_clock x))in*.
split.
+exact(YgoF input ctxt s0 k lower sys c z bs pl rows n bo arr tx log builder msg fence first target v ws cache kb ev rec
D M Base Sys(Yn _ _ _ _ _ _ Body Visit)U P Work Bs0 ltac:(lia)Fr(Yqw x c ev rec eq_refl Px)
(Yj0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx))
(YcK x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)
(YhU x c bs target eq_refl(Keys target BlockKey))Addr Call Bound).
+exact(YgoH input ctxt s0 k lower sys c z bs pl rows n bo arr tx log builder msg fence first target v ws cache kb sp watch
D M Base Sys(Yn _ _ _ _ _ _ Body Visit)U P Work Bs0 ltac:(lia)Sx High BelowSp(Yj0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx))
(YcK x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)
(YhU x c bs target eq_refl(Keys target BlockKey))Addr Call Bound).
-
assert(Ix:YbZ x bs tx).
{ destruct(YMd h x site args At Here)as(_&u&op&ol&ort&value&end0&Visit&Called&Enter&Read&Resume).
assert(Close:Yl x=Yl end0)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock end0).
{ pose proof(evaluate_clock _ _ _ _ Call)as Le;change(clock z<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eclk:clock x=clock end0)by(rewrite Resume;reflexivity);lia. }
destruct(YgKU head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b ws cache YoR u read_args Mh Ready(proj1(proj1(proj1 Stack)))Fr Kh KeyHead K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia) (fun q u L=>Sk q u(Yac _ _ _ _ L))Ch Gh Rh(YdO s h bs tx Eq Reads)Visit Called)as(_&_&Iu).
apply(YdO end0 x bs tx Close).
exact(proj2(YgoX input ctxt s0 k lower sys head h u end0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b ws cache cm target YoR read_args op ol ort value
D M Sys Body U P Sponge Nib Work Ready(proj1(proj1(proj1 Stack)))Fr Kh K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia) (fun q u L=>Sk q u(Yac _ _ _ _ L))Safe Ptr Cell BlockKey Ch Sep OriginHead KeyHead(YAL pl bs msg cache ltac:(lia)ltac:(lia)Loc)Gh Rh Visit Called Enter Read Tz)Iu). }
exact(Ygox input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b ws cache cm target site args p ls rt v sp watch rec D M Sys Body U P Sponge Nib OriginHead Work Ready(proj1(proj1(proj1 Stack)))Fr Kh KeyHead K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia)
(fun q u L=>Sk q u(Yac _ _ _ _ L))Safe Ptr Cell BlockKey Ch Sep PW(Yoi s h ws bs Eq Placed)Loc Created Gh Rh At Here En Call Bound Ix Base Bs0 Sx High BelowSp Px).
-
destruct(Ygof input ctxt s0 k lower sys head h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b ws cache cm target r site x args D M Sys Body U P Sponge Nib OriginHead Work Ready(proj1(proj1(proj1 Stack)))Fr Kh KeyHead K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia)
(fun q u L=>Sk q u(Yac _ _ _ _ L))Safe Ptr Cell BlockKey Ch Sep
Created PW(Yoi s h ws bs Eq Placed)Loc(proj2(Ygw s h tx msg Eq)Marks)Gh Rh(YdO s h bs tx Eq Reads)Eval End At Here)as((Gx&Rx&Ix&_) &Pre).
destruct(YSr h x ev cm target kb site args p ls rt Mh Fr(proj1(proj1(proj1 Stack)))Kh Fit Safe Ptr Cell At Here En)as(-> &Addr&KeyArg).
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Visit.
set(c:=set_locals ls(dec_clock x))in*.
pose proof(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)as Gc.
pose proof(YcN x c bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items Before After eq_refl Rx)as Rc.
pose proof(Yca h c bs tx msg fence first target(YeO h x c bs tx msg fence first(Pre(Yj0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head x Gx))
(Ya4 x c bs tx msg fence first eq_refl))Created)as Kc.
exact(Ygot input ctxt s0 k lower sys head c z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first first kb address lo items target v ev rec sp watch
D M Sys(Yn _ _ _ _ _ _ Body Visit)U P Gc(YDf c bs pl rows n bo arr tx first log(n2w 0)kb address builder msg fence first lo items ltac:(lia)Rc)PL Before After ltac:(lia)BA ltac:(lia)Sponge Nib OriginHead Kc(YdO x c bs tx eq_refl Ix)Addr KeyArg Call Bound(YgJ3 x args ls rt(Yc2 _ _ _ _(proj1 Mh)At)En)Fr(Yqw x c ev rec eq_refl Px)Sx BelowSp High).
Qed.
End Qbjf.
Module Qbjg.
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
Import QHf Qn9 QiI QeN Qn0 QVK QaR Qae.
Open Scope N_scope.
Import ListNotations.
 
Lemma YgtG {F}(s:state 64 F)bs tx msg fence first owns(X:word 64->N->Prop):Y7 s bs tx msg fence first owns ->
(forall b len,X b len ->exists Y,Y7 s bs tx msg fence first Y/\Y b len) ->Y7 s bs tx msg fence first X.
Proof.
intros Seed Each.
apply(YdY s bs tx msg fence first(fun b len=>owns b len \/X b len)X(fun _ _ I=>or_intror I)).
apply(Yf2j s bs tx msg fence first owns X Seed).
- intros hp old fresh warm P L1 L2 L3 Gr r I b len c k Part Seg.
destruct(Each b len Part)as(Y& (h&os&fs&ws&H&_&_&_&_&_&_&_&_&_&Bl&Tr&Wa&G&_) &Member).
assert(E1:old=os).
{ apply(Yhx s hp h bs _ _ _ L1 Bl);intros q J;
[refine(proj1(proj1 Gr q _))|refine(proj1(proj1 G q _))];apply in_or_app;left;apply in_or_app;left;exact J. }
assert(E2:fresh=fs).
{ apply(Yhx s hp h tx _ _ _ L2 Tr);intros q J;
[refine(proj1(proj1 Gr q _))|refine(proj1(proj1 G q _))];apply in_or_app;left;apply in_or_app;right;exact J. }
assert(E3:warm=ws).
{ apply(Yhx s hp h msg _ _ _ L3 Wa);intros q J;
[refine(proj1(proj1 Gr q _))|refine(proj1(proj1 G q _))];apply in_or_app;right;exact J. }
subst os fs ws.
exact(proj2(proj1 G r I)b len c k Member Seg).
- intros b len Part.
destruct(Each b len Part)as(Y& (h&_&_&_&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds) &Member).
destruct(Bounds b len Member)as(L&K&End);split;[exact L|split;[exact K|]].
intros hp P;unfold Yo in H,P;rewrite H in P;injection P as<-;exact End.
Qed.
Lemma YgtH {F}(s:state 64 F)bs tx msg fence first ev rec tail:Ycr s bs tx msg fence first((ev,rec)::tail) ->YjO s bs tx msg fence first ev ->Y7 s bs tx msg fence first(YcJ s ev).
Proof.
intros(owns&R&Del)Log.
apply(YgtG s bs tx msg fence first owns _ R).
intros b len[D|(l&c&Slot&Data&Size&Small&Low& ->)].
- exists owns;exact(conj R(proj1(Del ev rec(or_introl eq_refl)b len D))).
- exact(proj2(Log l b c Slot Data Size Small Low)).
Qed.
End Qbjg.
Module Qbjh.
Import Qcz QdD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy QbjT Qbh2 Qbjd Qbjf Qbh7 QbNr QbY6 Q6P QbbE QB3 QbRc QbXw Qwc Q9Q Qbjg QbNs QbZ0 QbNG Qyq Qty Qar QO6 QT QUe Qes Qan Qxq QbQG Qn9 Qcx QaJ QZ QfQ QaF QaD QoT QQ QbO Qs5 Qai QJ QeI QeN QN QG Qaz QdX.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import SourceSemantics Parameters.
Theorem YgtI input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let Live:=fun x:state 64 HostMemory=>YjM x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
let main:=Yi guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys YA s ->lower<=clock(snd(evaluate(main,sys))) ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Ycr s bs tx msg fence first((ev,rec)::tail) ->Yd9 s ->YeQ bs pl rows n bo arr tx log builder msg fence first s ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->(exists p,reached main sys p head) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->w2n(YE bs)+64<=w2n log ->w2n kb+128<=w2n pl ->eval s Yaq=Some(ValWord(n2w 85)) ->evaluate(YA,s)=(None,t) ->G s ->FLOOKUP(globals s)Yef=Some(ValWord kb) ->Yf9 s tx ->YbZ s bs tx ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->Ygoj s ev bs tx msg fence first ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfB s bs pl rows n bo arr tx log buf address msg fence first lo ->YfB t bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros D start G builder Live main M Base U P Sys Site Time N X C Copy(Ix& (child&r&a&b&Fr&Lo&Gap&St&L) &_)Sponge Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Fetch Call Before Key Marks Reads Older Above Packet Target Layout((Res&Pack) &Clear&Capacity).
pose proof Layout as(ws&cache&initial&Work&PW&Placed&Loc&Prefix&Sep0&Rows0).
pose proof(proj1(proj1 X))as(E&R&_).
pose proof St as(E' &R' &_).
unfold YF in E,E';rewrite E in E';injection E' as<-;rewrite R in R';injection R' as<-.
assert(Align:YhG s ev rec).
{ split;[exact(proj1 X)|].
specialize(Copy ev E);unfold Yyk in Copy;apply andb_true_iff in Copy as(A&_);apply N.eqb_eq in A.
eexists;exact(conj(Ybp s ev 32)A). }
pose proof Target as(pm0&addr0&P0&C0&K0&Linit).
destruct(YGL s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) (proj1 Ix)
(ex_intro _ pm0(ex_intro _ addr0(conj P0(conj C0(conj(or_intror K0)Linit))))))as(cm&target&Ptr&Cell&SlotSafe&Account).
rewrite Ptr in P0;injection P0 as<-;rewrite Cell in C0;injection C0 as<-.
destruct(Ykg s ev rec 112 Fr Gap(proj1 X)eq_refl)as(_&_&_&Lev&_).
assert(Off112:YKB ev(ev+n2w 112)%w).
{ intros i I Eq;apply(f_equal w2n)in Eq.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
cbn[List.In]in I;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(YK9 s s ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo(Pack ev E))as(L0&Live0&Safe).
destruct(Yg1J s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo initial L0 Rows0 Live0)as(items&Rows&Both).
assert(Sep:YgC bs pl bo tx log msg fence items cache).
{ intros base len c width J Seg;apply(Sep0 base len c width);[|exact Seg].
destruct J as[J|[J|[J|[J|[J|[J|[J|(row&Hit&S)]]]]]]];try tauto.
do 7 right;exists row;exact(conj(proj1(Both row Hit))S). }
pose proof(YgtH s bs tx msg fence first ev rec tail C(Res ev E))as RX.
destruct(YgtD input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target(YcJ s ev)items ws cache(ev+n2w 112)%w
D M Base Sys Site Time U P Sponge Nib OriginHead Early PL KeyGap After O BA Low
Older Above Packet Marks Reads Fr Gap Align L Key SlotSafe Ptr Cell K0
Work PW Placed Loc Prefix Sep Rows Before Fetch Call RX(fun q I=>Safe q(proj2(Both q I)))Off112 ltac:(lia)Lev)as((Et&_) &RT&advanced&RowsT&Apart).
assert(Id:forall e,YF t e ->e=ev).
{ intros e Ae;unfold YF in Ae,Et;rewrite Et in Ae;now injection Ae. }
pose proof(proj1(proj1(proj2 X)))as Full.
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Limit&_).
change(w2n hp<=scratchStart)in Limit.
assert(Keep:forall x,Yed s ev x ->scratchStart<=w2n x ->memory t x=memory s x).
{ intros watch Owned High.
destruct(YEw s root stack ev rec tail l hp N X Hp Limit watch Owned High)as(_&Hand&_&Level&_).
refine(proj2(Ygoy input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target initial ws cache watch
D M Base Sys Site Time U P Sponge Nib Early PL KeyGap After ltac:(lia)BA ltac:(lia)Marks Reads Fr Gap Align L Key SlotSafe Ptr Cell K0
Work PW Placed Loc Prefix Sep0 Rows0 Before Fetch Call _ High Level Hand)).
intros i I Eq;subst watch.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(Off:forall j,j<=232 ->w2n(ev+n2w j)%w=w2n ev+j)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
destruct(YyH s ev rec hp _(YeM s ev rec Full)Fr Hp Owned)as[H|[H|[H|H]]];try apply(f_equal w2n)in H;cbn[List.In]in I;rewrite !Off in H by lia;lia. }
pose proof(Y8b s t ev rec Fr Full Keep)as Stable.
split;[split|split].
4:{ exact(Yg0x s t ev rec E Id Capacity Fr Full Keep). }
- intros e Ae header data cap Slot Data Size Small Heap;rewrite(Id e Ae)in Slot.
assert(Alloc:YcJ t ev data(8*cap)).
{ right;exists header,cap;auto 8. }
pose proof(Stable _ _ Alloc)as Old.
split;[exact(proj1(Ygsr s bs tx msg fence first ev rec tail hp Hp C(Res ev E)_ _ Old))|].
exists(YcJ s ev);exact(conj RT Old).
- intros e Ae;rewrite(Id e Ae).
refine(Y3O t ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo advanced RowsT _).
intros q I region len c z Alloc Seg;exact(Apart q I region len c z(Stable region len Alloc)Seg).
- intros e Ae;rewrite(Id e Ae);destruct(YgtF input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target ws cache initial(ev+n2w 112)%w
D M Base Sys Site Time U P Sponge Nib HeadPath Early PL KeyGap After O BA Low
Older Above Packet Marks Reads Fr Gap Align L Key SlotSafe Ptr Cell K0
Work PW Placed Loc Prefix Sep0 Rows0 Before Fetch Call Off112 ltac:(lia)Lev)as(_&_&_&_&_&next&Ct&_&_&Carry).
exact(Ygss s t bs pl tx msg fence first ev rec tail hp ws cache next Hp C(Res ev E)
(proj1 Prefix)Loc(Clear ev E) (Carry hp Hp) (proj1 Ct)Stable).
Qed.
End Qbjh.
Module Qbji.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import alignment.
Import panProps.
Import Parameters.
Import QbTZ QbZT QU QaD QQ Qawu QaI QN Qaq Qas QEg Qae Qcp Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Definition YzJ {F}(s:state 64 F)hp r key:=YMg s hp r key \/ (w2n Yz<=w2n key/\w2n key+Yau r<=dimword 64).
Theorem YgtJ {F}(s t:state 64 F)hp log target key valuekey ret owns peers:mapped s ->Yo s hp ->sourceBase<=w2n hp ->aligned 3 hp ->w2n hp<=w2n Yz ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->YaP s hp target ->YzJ s hp target key ->Ya s(strlit "outer")(Yx target) ->Ya s(strlit "addr")key ->Yc1 s hp owns(target::peers) ->
(forall q,List.In q peers ->Yx target<>Yx q) ->
(forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->owns log YJ ->Ya s(strlit "key")valuekey ->eval s YDH=Some(ValWord(n2w 1)) ->evaluate(YqD,s)=(Some(panSem.Return ret),t) ->exists top row src,Yo t top/\aligned 3 top/\w2n hp+88<=w2n top<=w2n Yz/\
Yx row=Yx target/\Yau row=Yau target/\
Yx src=hp/\Yau src=32/\YaP t top src/\
Yc1 t top owns(src::row::peers) /\
(forall q,List.In q(row::peers) ->Yx src<>Yx q) /\
(forall b len a,owns b len ->YV b len log YJ ->YB b len a ->memory t a=memory s a) /\
(forall q b len a,List.In q peers ->YZ q b len ->YB b len a ->memory t a=memory s a).
Proof.
intros M H Base Al Fit J Cap Tr Q T K Group Ne Bounds Log KV Guard Run.
destruct Q as[Q|[High End]].
- exact(YgJU s t hp log target key valuekey ret owns peers M H Base Al Fit J Cap Tr Q T K Group Ne Bounds Log KV Guard Run).
- exact(YgVd s t hp log target key valuekey ret owns peers M H Base Al Fit J Cap Tr High End T K Group Ne Bounds Log KV Guard Run).
Qed.
End Qbji.
Module Qbjj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import alignment.
Import extra.
Import QbUR Qij QlS Qjp QhH QbTS QbTY Qbji QbTf QbTe QbTa QbNG QEP Qag QU QBg QLu QMU Qr8 QZ QaD Qax0 QkZ QQ Qb9 Qbh QaI QN Qas QEg Qazw Qae.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Lemma decided_refl(a:word 64):bool_decide(a=a)=true. Proof. apply bool_decide_spec;reflexivity. Qed.
Theorem YgtK {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kb address builder msg fence first lo items hp outer registry count target ret ws item:YbG s ws item kb bs pl rows n bo arr tx log builder msg fence first ->Ycf s ws bs ->YgC bs pl bo tx log msg fence items item ->Yao t bs pl rows n bo arr tx log builder msg fence first ->mapped s ->Ybw s bs pl rows n bo arr tx floor log kb address builder msg fence first lo items ->YFS s tx floor log kb address lo items hp outer registry count ->w2n bs+80<=w2n log ->88<=w2n log ->w2n log+YJ<=w2n tx ->w2n tx+72<=w2n address ->Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->Ya s(strlit "outer")address ->
(eval s YDH=Some(ValWord(n2w 1)) ->w2n target<=w2n log \/YzJ s hp outer target) ->evaluate(YqD,s)=(Some(panSem.Return ret),t) ->exists next,(Yum t bs pl rows n bo arr tx log builder msg fence first next/\
Ycf t ws bs/\YbG t ws item kb bs pl rows n bo arr tx log builder msg fence first/\
YgC bs pl bo tx log msg fence next item) /\
(forall r,List.In r items ->exists q,List.In q next/\Yx q=Yx r) /\
(forall last,FLOOKUP(globals t)journal_key=Some(ValWord last) ->w2n last=w2n count+2 ->exists q,List.In q next/\Yx q=hp).
Proof.
intros Cache Placed Gap RMt M(prior& (rn&_&_&_&_& (top&old&fresh&warm&Lay) &Owners&Ext&_) &_)
(Count&_&Id&Live&Targets&Ptr&Keys&Inner&_&Cover&Choice)BLog Low After Before Addr K Table Query Run.
subst address.
pose proof Live as(_&Slot&Base&Al&H&Fit&J&Cap& (Ro&_&Each&_) &_).
pose proof Lay as(P&_).
unfold Yo in H,P;rewrite H in P;injection P as<-.
destruct(Ext hp old fresh warm Lay)as(_&Ne).
destruct(YgKk s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm items ws item kb Cache Placed Gap Ext Lay)as(Gr&Bounds).
set(owns:=Ymu ws item bs pl rows n bo arr tx log builder fence first).
set(active:=(old++fresh)++warm)in*.
assert(Log:owns log YJ)by(left;left;left;right;right;right;left;right;split;reflexivity).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&BE&_).
assert(Ws:FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws"))by exact(Yar _ _(proj1 ws_pointer_after_init) (YqD,s) (proj1 M)eq_refl _ _ Run).
destruct Choice as[Miss|(r&I&W&Pair)].
- destruct(YeZQ s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm outer Lay(proj2 Slot)Ro)as(InO&Apart).
assert(Q:YzJ s hp outer target).
{ destruct(Query Miss)as[Early|Q];[left;exact(YgJa s tx hp log kb outer registry target Live Early)|exact Q]. }
set(rest:=YSM outer active).
assert(Group:Yc1 s hp owns(outer::(items++rest))).
{ apply(YwW s hp owns(items++active));[|exact Gr].
intros q[<-|I0];apply List.in_or_app;[right;exact InO|].
apply List.in_app_or in I0 as[I0|I0];[left;exact I0|right;exact(proj1(proj1(YrU _ _ _)I0))]. }
assert(Diff:forall q,List.In q(items++rest) ->Yx outer<>Yx q).
{ intros q I0;apply List.in_app_or in I0 as[I0|I0];[exact(not_eq_sym(Ne q outer I0 InO))|exact(not_eq_sym(proj2(proj1(YrU _ _ _)I0)))]. }
destruct(YgtJ s t hp log outer target kb ret owns(items++rest)M H Base Al Fit J Cap Ro Q Table Addr Group Diff Bounds Log K Miss Run)as(stop&row&src&Pt&_&Grow&Id&_&New&_&_&Gt&Unique&Keep&_).
exists(src::items);split;[|split;[intros q Iq;exists q;auto using List.in_cons|intros;exists src;split;[left;reflexivity|exact New]]].
refine(YgKl s t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm stop(src::items)(row::rest)ws item kb items Lay Cache Placed Gap RMt Ws Dom BE ltac:(lia)BLog After Pt Keep _ _ _).
+apply(YwW t stop owns(src::row::(items++rest)));[|exact Gt].
intros q[<-|Iq];[left;reflexivity|right];apply List.in_app_or in Iq as[Iq|[<-|Iq]];[right;apply List.in_or_app;left;exact Iq|left;reflexivity|right;apply List.in_or_app;right;exact Iq].
+intros q Iq;destruct(bool_decide(Yx q=Yx outer))eqn:E.
*apply bool_decide_spec in E;exists row;split;[left;reflexivity|congruence].
*exists q;split;[right;apply YrU;split;[exact Iq|intro Eq;rewrite Eq,decided_refl in E;discriminate]|reflexivity].
+intros q m[<-|Iq]Im;[|exact(Ne q m Iq Im)].
destruct(proj1(proj1 Gr m(List.in_or_app _ _ _(or_intror Im))))as(B&_&Wide&Rep).
pose proof(Ycw s hp _ _ _ _ Rep B Wide(Yx m)88(or_introl(conj eq_refl eq_refl))).
rewrite New;intro E;rewrite E in*;lia.
- destruct(Each r I)as(Tr&Earlier&_).
destruct(Cover(Yx r)(ex_intro _ r(conj I(conj eq_refl W))))as(q&Iq&Eq).
assert(Iq':List.In q(items++active))by(apply List.in_or_app;left;exact Iq).
pose proof(Ya8 s hp hp q r(proj1(proj1 Gr q Iq'))(proj1 Tr)Eq)as ->.
set(rest:=YSM r items).
assert(Group:Yc1 s hp owns(r::(rest++active))).
{ apply(YwW s hp owns(items++active));[|exact Gr].
intros q[<-|I0];[exact Iq'|];apply List.in_or_app.
apply List.in_app_or in I0 as[I0|I0];[left;exact(proj1(proj1(YrU _ _ _)I0))|right;exact I0]. }
assert(Diff:forall q,List.In q(rest++active) ->Yx r<>Yx q).
{ intros q I0;apply List.in_app_or in I0 as[I0|I0];[exact(not_eq_sym(proj2(proj1(YrU _ _ _)I0)))|exact(Ne r q Iq I0)]. }
pose proof(YeLF s hp kb r Al Tr Earlier)as Q.
destruct(YgJG s t hp log r kb ret owns(rest++active)M H Fit J Cap Tr Q Pair K Group Diff Bounds Log Run)as(stop&row&Pt&_&Grow&Id&_&_&Gt&Keep&_).
exists(row::rest);split.
+refine(YgKl s t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm stop(row::rest)active
ws item kb items Lay Cache Placed Gap RMt Ws Dom BE ltac:(lia)BLog After Pt Keep Gt _ _).
*intros m Im;exists m;auto.
*intros a m[<-|Ia]Im;[rewrite Id;exact(Ne r m Iq Im)|exact(Ne a m(proj1(proj1(YrU _ _ _)Ia))Im)].
+split.
*intros a Ia;destruct(bool_decide(Yx a=Yx r))eqn:E.
-- apply bool_decide_spec in E;exists row;split;[left;reflexivity|congruence].
-- exists a;split;[right;apply YrU;split;[exact Ia|intro Ea;rewrite Ea,decided_refl in E;discriminate]|reflexivity].
*intros last C Two.
pose proof(YgJT s t log hp r kb ret M H Fit J Cap Tr Pair K ltac:(exact(proj1(proj2(proj2(Each r I)))))Run)as Updates.
destruct(Yecq s t tx hp log kb outer registry count r kb ret M Live I Targets Ptr Keys Inner
Count Low ltac:(lia)(or_intror After)Pair K Q Updates Run)as(Ct&Room&_).
unfold journal_key in C;rewrite Ct in C;injection C as<-.
rewrite Yq in Two by(change(dimword 64)with 18446744073709551616;unfold YbH in Room;lia);lia.
Qed.
End Qbjj.
Module Qbjk.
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
Import Qbji QT QU Q9u Qadh Q8n Qp2 QawX Qadg Qt6 QawU QQ QXm Qadj Qs1 QN QmF Qas Qawk Qae Qa3 Qcp Q7e Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Theorem YgtL {F}(s t:state 64 F)hp r key w ret owns:let a:=table_arrays_at r in let tab:=Yx r in let size:=Yau r in let bits:=(n2w size*n2w 8)%w in
YaP s hp r ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->w2n Yz<=w2n key ->w2n key+size<=dimword 64 ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->FLOOKUP(locals s)(strlit "value")=Some(ValWord w) ->owns w ->Yhc s tab bits owns ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
(YaP t hp r \/exists nodes order stop,Yo t stop/\aligned 3 stop/\YaP t stop(Qp2.relocated_row r hp nodes order)) /\
Yhc t tab bits owns.
Proof.
intros a tab size bits(Ready&Shape)Heap Al Lim High KeyFit M T K V Own Owned Run.
pose proof Ready as(_&_&_&_&_&_&_&End0&pos0&z&ls&free&Lay0&_).
assert(Q:YdG8 tab hp(array_keys a)(array_nodes a)(array_order a)(YcX a)(Qas.table_stride r)key size).
{ split;[right;auto|apply(YdG5 tab(array_keys a) (array_nodes a) (array_order a) (YcX a) (Qas.table_stride r)key size);[right;auto|exact(proj1 Lay0)|exact(proj1(proj2(proj2 Lay0))) ] ]. }
split;[exact(YdGF s t hp r key(Word w)ret(conj Ready Shape)Heap Al Lim High KeyFit M T K V Run)|].
pose proof(proj2 Q)as Sep.
destruct Shape as[Empty|(pos&frontier&live&tag&slots&root&Pos&Row)].
{
exact(YeJ2 s t hp r w ret owns Ready Empty M T V Own Owned Run). }
set(cap:=YcX a).
pose proof(YeJK s r pos frontier live tag slots root bits owns Row Owned)as Alloc.
destruct(classical_dec(slots=[] /\w2n frontier=cap))as[(-> &Full)|Spare].
- exact(YeJ4 s t hp r pos frontier live tag root key w ret owns Ready Pos Row Full Heap Lim M T K V Own Run Alloc).
- pose proof Row as(Lay&Head&Pool&Bal&Nx&Rest);change(0<w2n frontier<=cap)in Nx.
assert(Room:Yd6h frontier slots cap).
{ intro E;subst slots;assert(Ne:w2n frontier<>cap)by tauto.
unfold YtN in Bal;assert(Z:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite Z in Bal;change(w2n frontier=2*w2n pos+0)in Bal.
unfold cap,YcX in*;lia. }
destruct Ready as(Base&Width&Step&Min&Ak&An&Ao&End&Rep).
destruct(YeKc s t r pos frontier live tag slots root w key ret owns Base An Pos Row Room Sep KeyFit M T V Own K Width Run Alloc)as(_&Out);exact Out.
Qed.
Theorem YgtM {F}(s t:state 64 F)hp outer src prior key ret:let a:=table_arrays_at outer in let bits:=(n2w(Yau outer)*n2w 8)%w in
YaP s hp outer ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->YzJ s hp outer key ->mapped s ->Ya s(strlit "t")(Yx outer) ->Ya s(strlit "key")key ->Ya s(strlit "value")(Yx src) ->Yau src=32 ->Yhc s(Yx outer)bits(Yf8 prior) ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->exists top row,(row=outer/\top=hp \/exists nodes order,row=relocated_row outer hp nodes order/\Yo t top/\aligned 3 top) /\
YaP t top row/\Yhc t(Yx row)bits(Yf8(src::prior)) /\YVf t row(src::prior).
Proof.
intros a bits Ready H Al Fit Key M T K V Width(ns&next&N&End&Rows)Run.
assert(Old:Yhc s(Yx outer)bits(Yf8(src::prior))).
{ exists ns,next;refine(conj N(conj End _));intros i v I Tag Val;destruct(Rows i v I Tag Val)as(r&In&Ptr&Wide);exists r;exact(conj(or_intror In)(conj Ptr Wide)). }
assert(New:Yf8(src::prior)(Yx src))by(exists src;exact(conj(or_introl eq_refl)(conj eq_refl Width))).
destruct Key as[Key|[High EndKey]].
{ exact(YeKe s t hp outer src prior key ret Ready H Al Fit Key M T K V Width(ex_intro _ ns(ex_intro _ next(conj N(conj End Rows))))Run). }
destruct(YgtL s t hp outer key(Yx src)ret(Yf8(src::prior))Ready H Al Fit High EndKey M T K V New Old Run)as([R|(nodes&order&top&P&A&R)] &Post).
- exists hp,outer;refine(conj(or_introl(conj eq_refl eq_refl))(conj R(conj Post _)));exact(YeJL t hp outer _ R Post).
- exists top,(relocated_row outer hp nodes order);split;[right;exists nodes,order;auto|].
refine(conj R(conj Post _));exact(YeJL t top _ _ R Post).
Qed.
End Qbjk.
Module Qbjl.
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
Import Qbji QbZT QT QU QaD Qawo QQ QiN QI9 Qbh QN Qaq Qas Qae QeQ Qcp Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Theorem YgtN {F}(s t:state 64 F)hp log outer key value ret:let a:=table_arrays_at outer in
YaP s hp outer ->Yo s hp ->w2n hp<=w2n Yz ->w2n log+YJ<=dimword 64 ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->Yaw(fun b n=>b=log/\n=YJ)outer ->YzJ s hp outer key ->mapped s ->Ya s(strlit "t")(Yx outer) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yi guestFn_jset,s)=(Some(panSem.Return ret),t) ->exists top row,Yo t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yz/\Yx row=Yx outer/\
Yau row=Yau outer/\YaP t top row/\(forall b n,w2n b+n<=w2n hp ->Yaw(fun c len=>c=b/\len=n)outer ->Yaw(fun c len=>c=b/\len=n)row) /\
(forall b n x,88<=w2n b ->24<=n ->w2n b+n<=w2n hp ->YV b n log YJ ->Yaw(fun c len=>c=b/\len=n)outer ->YB b n x ->memory t x=memory s x).
Proof.
intros a Row H Fit Bound J Cap Away[Q|[High End]]M T K V Run.
- exact(YeKo s t hp log outer key value ret Row H Fit Bound J Cap Away Q M T K V Run).
- exact(YgVa s t hp log outer key value ret Row H Fit Bound J Cap Away High End M T K V Run).
Qed.
Theorem YgtO {F}(s t:state 64 F)hp log outer key value ret:let a:=table_arrays_at outer in
YaP s hp outer ->Yo s hp ->w2n hp<=w2n Yz ->w2n log+YJ<=dimword 64 ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->Yaw(fun b n=>b=log/\n=YJ)outer ->YzJ s hp outer key ->mapped s ->Ya s(strlit "t")(Yx outer) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yi guestFn_jset,s)=(Some(panSem.Return ret),t) ->exists top row,Yo t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yz/\Yx row=Yx outer/\
Yau row=Yau outer/\YaP t top row/\
(forall peer,YaP s hp peer ->Yaw(fun b n=>b=log/\n=YJ)peer ->Yaw(YZ peer)outer ->YaP t top peer/\Yaw(YZ peer)row).
Proof.
intros a R H Fit Bound J Cap Outside Q M T K V Run.
destruct(YgtN s t hp log outer key value ret R H Fit Bound J Cap Outside Q M T K V Run)as(top&row&P&A&Size&Id&Width&Done&Sep&Keep).
exists top,row;refine(conj P(conj A(conj Size(conj Id(conj Width(conj Done _)))))).
intros peer Peer Inside Apart.
assert(Single:forall b n,YZ peer b n ->Yaw(fun c len=>c=b/\len=n)outer).
{ intros b n Seg c len d k[-> ->]D;exact(Apart b n d k Seg D). }
split.
- destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
apply(YqT t hp top peer);[|exact(proj1 Size)].
apply(Yeq s t hp peer Peer D B);intros b n x Seg Cell.
pose proof(proj1 Peer)as(Base&Wd&Wide&Rep);destruct(Ycw s hp _ _ _ _ Rep Base Wide b n Seg)as(Low&Len&High).
apply(Keep b n x Low Len High);[specialize(Inside _ _ _ _(conj eq_refl eq_refl)Seg);unfold YV in*;lia|exact(Single b n Seg)|exact Cell].
- intros b n c k Seg Target;exact(Sep b n(YiS s hp peer b n Peer Seg)(Single b n Seg)b n c k(conj eq_refl eq_refl)Target).
Qed.
End Qbjl.
Module Qbjm.
Import Parameters.
Import alignment.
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
Import Qbjk Qbji Qbjl QY QT QU QcQ QZ Qt6 QaD Qxm QawU QtH QIf QQ QJS QFw Qab QJ Qac QaxS QGS QaxL QiN QI9 QaI QN QmF Qaq Qas Qip QzO QazY QDo Qawq Qae QeQ Qcp Qazb Qaza QapK Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Theorem YgtP {F}(s t:state 64 F)hp log outer ptr key b n:let a:=table_arrays_at outer in
YaP s hp outer ->Yo s hp ->w2n hp<=w2n Yz ->w2n log+YJ<=dimword 64 ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->Yaw(fun c len=>c=log/\len=YJ)outer ->
(YzJ s hp outer key) ->mapped s ->Ya s(strlit "outer")(Yx outer) ->Ya s(strlit "addr")key ->Ya s(strlit "inner")ptr ->88<=w2n(b:word64) ->24<=n ->w2n b+n<=w2n(Yx outer) ->YV b n log YJ ->evaluate(YeIp,s)=(None,t) ->forall x,YB b n x ->memory t x=memory s x.
Proof.
intros a Row H Fit Bound J Cap Outside Query M T K V Low Len Older LogApart Run.
destruct(YeKh s t outer ptr key(strlit "outer")(strlit "addr")(strlit "inner")M T K V Run)as(en&fin&rv&Entry&Exit&Te&Ke&Ve&Body).
assert(Names:globals en=globals s)by exact(f_equal(@globals 64 F)Entry).
assert(Q:YzJ en hp outer key).
{ destruct Query as[Query|High];[left|right;exact High].
destruct Query as[Z|Q];[left;change(Yd7(Yl en)(Yx outer));rewrite Entry;exact Z|right;exact Q]. }
destruct(YgtN en fin hp log outer key ptr rv(Yib s en hp outer Entry Row)ltac:(unfold Yo;rewrite Names;exact H)Fit Bound ltac:(rewrite Names;exact J)ltac:(rewrite Names;exact Cap)Outside Q
ltac:(change(mapped(Yl en));rewrite Entry;exact M)Te Ke Ve Body)as(stop&target&_&_&_&_&_&_&_&Keep).
pose proof(YiS s hp outer(Yx outer)88 Row(or_introl(conj eq_refl eq_refl)))as Top.
intros x Cell;change(memory(Yl t)x=memory s x);rewrite Exit.
transitivity(memory en x).
- exact(Keep b n x Low Len ltac:(lia)LogApart(YeKq s hp outer b n Row Older)Cell).
- change(memory(Yl en)x=memory s x);rewrite Entry;reflexivity.
Qed.
Theorem YgtQ {F}(s t:state 64 F)hp log outer key owns peers b n:let a:=table_arrays_at outer in sourceBase<=w2n hp ->aligned 3 hp ->Yc1 s hp owns(outer::peers) ->(forall b n,owns b n ->w2n b+n<=w2n hp) ->YaP s hp outer ->Yo s hp ->w2n hp<=w2n Yz ->w2n log+YJ<=dimword 64 ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->owns log YJ ->
(YzJ s hp outer key) ->mapped s ->Ya s(strlit "outer")(Yx outer) ->Ya s(strlit "addr")key ->88<=w2n(b:word64) ->24<=n ->w2n b+n<=w2n(Yx outer) ->YV b n log YJ ->evaluate(Ypz,s)=(None,t) ->forall x,YB b n x ->memory t x=memory s x.
Proof.
intros a Base Al Group Bounds Row H Fit Bound J Cap Log Query M T K Low Len Older LogApart Run.
unfold Ypz in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YeIq,s))as[[res|]mid]eqn:Alloc in Run;[discriminate Run|].
destruct(YeId s mid(strlit "inner")hp owns _ M H Base Fit Al Group Bounds Alloc)as(Loc&G&Keep&next&src&Ptr&A&Grow&Name&Addr&Width&_&Ready&Others&Peers).
destruct(evaluate_invariants _ _ _ _ Alloc)as(Dom&_&Byte&_).
assert(Old:forall b n x,YZ outer b n ->YB b n x ->memory mid x=memory s x).
{ intros base len x Seg Cell;apply Keep;pose proof(YiS s hp outer base len Row Seg);unfold YB in Cell;lia. }
assert(Q:YzJ mid next outer key).
{ destruct Query as[Query|High];[left|right;exact High].
destruct Query as[Z|Q].
- left;unfold Yd7,Yj in*;rewrite(Old(Yx outer)88);[exact Z|left;auto|].
pose proof(YiS s hp outer(Yx outer)88 Row(or_introl(conj eq_refl eq_refl)));unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- right;destruct Q as(Allocated&Fit' &Disjoint);split;[intros x I;destruct(Allocated x I);split;[lia|assumption]|split;[lia|exact Disjoint]]. }
assert(Outside:Yaw(fun b n=>b=log/\n=YJ)outer).
{ intros base len c k[-> ->]D;exact(proj2(proj1 Group outer(or_introl eq_refl))_ _ _ _ Log D). }
pose proof(YiS s hp outer(Yx outer)88 Row(or_introl(conj eq_refl eq_refl)))as Top.
intros x Cell;transitivity(memory mid x).
- exact(YgtP mid t next log outer hp key b n(YqT mid hp next outer(Yeq s mid hp outer Row Dom Byte Old)ltac:(lia))Ptr(proj2 Grow)Bound ltac:(rewrite G by(cbn;tauto);exact J)ltac:(rewrite G by(cbn;tauto);exact Cap)Outside Q(YQ _ _ _ _ Alloc M)ltac:(unfold Ya;rewrite Loc by discriminate;exact T)ltac:(unfold Ya;rewrite Loc by discriminate;exact K)Name Low Len Older LogApart Run x Cell).
- apply Keep;unfold YB in Cell;lia.
Qed.
Theorem YgtR {F}(s t:state 64 F)hp log outer src prior key n ret:let a:=table_arrays_at outer in let bits:=(n2w(Yau outer)*n2w 8)%w in
YaP s hp outer ->Yo s hp ->w2n hp<=w2n Yz ->w2n log+YJ<=dimword 64 ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->Yaw(fun b n=>b=log/\n=YJ)outer ->
(YzJ s hp outer key) ->mapped s ->Ya s(strlit "t")(Yx outer) ->Ya s(strlit "key")key ->Ya s(strlit "value")(Yx src) ->Yau src=32 ->Yhc s(Yx outer)bits(Yf8 prior) ->aligned 3 hp ->88<=w2n log ->w2n log+YJ<=w2n hp ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->Yk1 s log(w2n n)hp outer ->YAz(Yi guestFn_jset)s log ->evaluate(Yi guestFn_jset,s)=(Some(panSem.Return ret),t) ->exists top row,Yo t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yz/\Yx row=Yx outer/\
YaP t top row/\Yhc t(Yx row)bits(Yf8(src::prior)) /\YVf t row(src::prior) /\Yk1 t log(w2n n+1)top row.
Proof.
intros a bits Row H Fit Bound J Cap Away Query M T K V W Values Al Low Space Count Past Updates Run.
set(next:=Yab hp(n2w(Yau outer))).
destruct(YecS _ s s t hp log outer key _ ret Row M H Fit Bound J Cap T K V(reached_root _ _)Run)as(en&fin&rv&m&At&SetRun&Frame&_&Te&Ke&Ve&A&Grow&_&Names&Dom&Byte&Mem).
fold next in A,Grow,Names,Mem.
assert(Old:forall b len x,YZ outer b len ->YB b len x ->memory en x=memory s x).
{ intros b len x Seg Cell;pose proof(YiS s hp outer b len Row Seg);pose proof(Away log YJ b len(conj eq_refl eq_refl)Seg).
apply Mem;unfold YB in Cell;unfold YV in*;[left;lia|lia]. }
assert(P:Yo en next)by(unfold Yo;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Me:mapped en)by exact(path_mapped _ _ _ _ M At).
assert(Q:YzJ en next outer key).
{ destruct Query as[Query|High];[left|right;exact High].
destruct Query as[Empty|Query].
- left;unfold Yd7,Yj in*;rewrite(Old(Yx outer)88);[exact Empty|left;auto|].
pose proof(YiS s hp outer(Yx outer)88 Row(or_introl(conj eq_refl eq_refl)));unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- right;destruct Query as(Allocated&Fit' &Disjoint);split;[intros x I;destruct(Allocated x I);split;[lia|assumption]|split;[lia|exact Disjoint]]. }
destruct(YgtM en fin next outer src prior key rv(YqT en hp next outer(Yeq s en hp outer Row Dom Byte Old)(proj1 Grow))P A(proj2 Grow)Q Me Te Ke Ve W(YWV s en hp outer _ _ Row Dom Old Values)SetRun)as(stop&r&Choice&Ready&Own&Index).
destruct(YGG(w2n next)en fin _ Me ltac:(exists next;split;[exact P|lia])SetRun Logic.I)as(top&Pt&More&Limit).
destruct(YYQ en fin _ Me ltac:(exists next;exact(conj P A))SetRun Logic.I)as(q&Pq&Aq).
rewrite Pt in Pq;injection Pq as<-.
fold next in A,Grow,Names,Mem.
pose proof Choice as Form.
assert(Order:w2n stop<=w2n top/\Yx r=Yx outer).
{ destruct Choice as[(-> & ->)|(ns&ord& -> &Ps&_)];[auto|unfold Yo in Ps;rewrite Pt in Ps;injection Ps as<-;split;[lia|reflexivity]]. }
exists top,r;split;[change(Yo(Yl t)top);rewrite Frame;exact Pt|split;[exact Aq|split;[lia|split;[exact(proj2 Order)|]]]].
split;[apply(Yib fin t top r Frame);exact(YqT fin stop top r Ready(proj1 Order))|].
split;[change(Yhc(Yl t)(Yx r)bits(Yf8(src::prior)));rewrite Frame;exact Own|].
split;[change(YVf(Yl t)r(src::prior));rewrite Frame;exact Index|].
pose proof(YecT _ s s t hp log n ret outer M H Fit Space J Cap Count T Row Al Past Low Updates M(reached_root _ _)Run)as Keys;fold next in Keys.
assert(Line:YeMc next outer top r).
{ destruct Form as[(-> &_)|(ns&ord& -> &_)].
- unfold YeMc;repeat split;intros;auto;lia.
- apply(YeMe fin next outer top ns ord(YqT fin stop top _ Ready(proj1 Order)));lia. }
apply(YLi t t log(w2n n+1)(w2n n+1)next top outer r(N.le_refl _) (proj1 Line));[reflexivity|intros k;exact(YeMd next outer top r k Line)|exact Keys].
Qed.
Theorem YgtS {F}(s t:state 64 F)tx hp log buf outer rows n addr:mapped s ->YmL s tx hp log buf outer rows ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->88<=w2n log ->Ya s(strlit "outer")(Yx outer) ->Ya s(strlit "addr")addr ->
(YzJ s hp outer addr) ->YAz Ypz s log ->evaluate(Ypz,s)=(None,t) ->Yk1 s log(w2n n)hp outer ->forall next row fresh,Yo t next ->YaP t next row ->Yx row=Yx outer ->Yx fresh=hp ->Yau fresh=32 ->Yk1 t log(w2n n+1)next row.
Proof.
intros M Dir Count Low T K Query U Run Past next row fresh Nt Rt Id FId FW.
destruct(YecP s t tx hp log buf outer rows n addr M Dir Count Low T K U Run)as(en&fin&top&rv&Me&Site&Ev&Exit&H&A&Grow&J&Cap&N&Room&Tab&Key&V&Updates&Dom&Byte&Old).
destruct Dir as(_&_&_&_&_&_&_&_& (R&L&_) &Owned).
assert(Header:=YiS s hp outer _ _ R(or_introl(conj eq_refl eq_refl))).
assert(Seg:forall b len a,YZ outer b len ->YB b len a ->memory en a=memory s a).
{ intros b len a S Cell;apply Old;pose proof(YiS s hp outer _ _ R S);unfold YB in Cell;lia. }
assert(Re:YaP en top outer)by(exact(YqT en hp top outer(Yeq s en hp outer R Dom Byte Seg)ltac:(lia))).
assert(Pre:Yk1 en log(w2n n)top outer).
{ apply(YLi s en log(w2n n)(w2n n)hp top outer outer(N.le_refl _)eq_refl);[|intros k Reg;apply(Y7L hp outer k top Reg);lia|exact Past].
intros i off Lt Off;unfold Yj;apply Old;destruct(Yx5 log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(Lb&Rb).
rewrite Yq by(pose proof(w2n_lt hp);destruct Off;lia);destruct Off;lia. }
assert(Q:YzJ en top outer addr).
{ destruct Query as[Query|High];[left|right;exact High].
destruct Query as[Z|Q];[left|right].
- unfold Yd7,Yj in*;rewrite(Seg(Yx outer)88);[exact Z|left;auto|].
unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- destruct Q as(Allocated&Fit' &Away);split;[intros b I;destruct(Allocated b I);split;[lia|assumption]|split;[lia|exact Away]]. }
destruct(YgtR en fin top log outer fresh rows addr n rv Re H ltac:(lia)ltac:(pose proof(w2n_lt hp);lia)J Cap(YIQ s hp log outer R L)Q Me Tab Key ltac:(rewrite FId;exact V)FW(YWV s en hp outer _ _ R Dom Seg Owned)A Low ltac:(lia)N Pre Updates Ev)as(q&target&Ptr&_&_&Id2&Shape&_&_&Keys).
assert(E:Yo fin next)by(change(Yo(Yl fin)next);rewrite<-Exit;exact Nt).
unfold Yo in Ptr,E;rewrite E in Ptr;injection Ptr as<-.
assert(Ident:target=row)by(exact(Y6h t next next target row(proj1(Yib fin t next target Exit Shape))(proj1 Rt)ltac:(congruence))).
subst target;change(Yk1(Yl t)log(w2n n+1)next row);rewrite Exit;exact Keys.
Qed.
End Qbjm.
Module Qbjn.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import alignment.
Import extra.
Import panProps.
Import QaB Qbji QbTP QbTb QbZT QbTX QeH Qag QU QcQ Qa7 QaD Qxm Qbj QbMs QQ QJ QaxL QQe QaI QN Qaq Qas QzO QEg QDo QHl Qae Qcp Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Theorem YgtT {F}(s t:state 64 F)hp log target key owns peers:mapped s ->Yo s hp ->sourceBase<=w2n hp ->aligned 3 hp ->w2n hp<=w2n Yz ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->YaP s hp target ->YzJ s hp target key ->Ya s(strlit "outer")(Yx target) ->Ya s(strlit "addr")key ->Yc1 s hp owns(target::peers) ->
(forall q,List.In q peers ->Yx target<>Yx q) ->
(forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->owns log YJ ->evaluate(Ypz,s)=(None,t) ->exists top row src,Yo t top/\aligned 3 top/\w2n hp+88<=w2n top<=w2n Yz/\
Yx row=Yx target/\Yau row=Yau target/\
Yx src=hp/\Yau src=32/\YaP t top src/\Yd7 t(Yx src) /\
Ya t(strlit "inner")(Yx src) /\
(forall k,k<>strlit "inner" ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) /\
Yc1 t top owns(src::row::peers) /\
(forall q,List.In q(row::peers) ->Yx src<>Yx q) /\
(forall b len a,owns b len ->YV b len log YJ ->YB b len a ->memory t a=memory s a) /\
(forall q b len a,List.In q peers ->YZ q b len ->YB b len a ->memory t a=memory s a).
Proof.
intros M H Base Al Fit J Cap Tr Q T K Group Ne Bounds Log Run.
destruct Q as[Q|[High End]].
- exact(YgJD s t hp log target key owns peers M H Base Al Fit J Cap Tr Q T K Group Ne Bounds Log Run).
- exact(YgVc s t hp log target key owns peers M H Base Al Fit J Cap Tr High End T K Group Ne Bounds Log Run).
Qed.
Theorem YgtU {F}(s t:state 64 F)tx hp log buf r prior addr key ret:88<=w2n log ->mapped s ->YmL s tx hp log buf r prior ->Ya s(strlit "outer")(Yx r) ->Ya s(strlit "addr")addr ->YzJ s hp r addr ->Ya s(strlit "key")key ->eval s YDH=Some(ValWord(n2w 1)) ->evaluate(YqD,s)=(Some(panSem.Return ret),t) ->YAz YqD s log.
Proof.
intros Low M Dir T K Query KV Guard Run.
destruct(YaD YAh _ s t ret eq_refl Run)as(u&Sel&Tail).
assert(Route:forall writer x,reached YqD s(update_body writer)x ->reached Ypz s(update_body writer)x \/reached YHV u(update_body writer)x).
{ intros writer x At.
destruct(Ya2 _ _ _ _ At)as[(Bad&_)|(a&b&Step&Rest)];[destruct writer;discriminate Bad|].
inversion Step;subst.
- left;destruct(Ya2 _ _ _ _ Rest)as[(Bad&_)|(p&c&S&D)];[destruct writer;discriminate Bad|].
inversion S;subst.
match goal with W:eval _ _=Some(ValWord _)|-_=>rewrite Guard in W;injection W as<- end.
exact D.
- assert(b=u)by congruence;subst b;right;exact Rest. }
unfold YAh in Sel;rewrite evaluate_eqn in Sel;cbn[evaluate_body]in Sel;rewrite Guard in Sel;change(evaluate(Ypz,s)=(None,u))in Sel.
destruct(YgJX s u tx hp log buf r prior addr M Dir T K Sel)as((Sets&Dels) &Loc).
destruct Dir as(_&_&Base&Al&H&Fit&J&Cap& (R&L&_) &O).
pose proof(YB0 s hp r _ _ R(or_introl(conj eq_refl eq_refl)))as(_&_&Header).
set(P:=fun(b:word 64)(n:N)=>b=log/\n=YJ).
assert(G:Yc1 s hp P[r]).
{ split;[intros q[<-|[]];exact(conj(proj1 R)(YIQ s hp log r R L))|intros q p[<-|[]][<-|[]];congruence]. }
destruct(YgtT s u hp log r addr P[]M H Base Al Fit J Cap R Query T K G
ltac:(intros q I;inversion I)ltac:(intros c len[-> ->];change YJ with 16777216 in*;lia)
(conj eq_refl eq_refl)Sel)as(top&row&src&Ptr&_&Grow&_&_&Created&_&Ready&_&Name&_).
assert(Stable:forall k,Y5t k ->keeps_key k Ydm Ypz=true ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k(_&Table)Checked;exact(Yar _ _ Table(_,s)(proj1 M)Checked _ _ Sel). }
destruct journal_globals_fixed as(Jf&Cf).
destruct(YgJS u t log top src key ret(YQ _ _ _ _ Sel M)Ptr(proj2 Grow)ltac:(rewrite(Stable _ Jf eq_refl);exact J)ltac:(rewrite(Stable _ Cf eq_refl);exact Cap)Ready Name ltac:(unfold Ya;rewrite Loc by discriminate;exact KV)ltac:(rewrite Created;lia)Tail)as(VS&VD).
split;intros x At.
- destruct(Route false x At)as[A|A];[exact(Sets x A)|exact(VS x A)].
- destruct(Route true x At)as[A|A];[exact(Dels x A)|exact(VD x A)].
Qed.
End Qbjn.
Module Qbjo.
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
Import QbA Qbjk Qbji Qbjl QY QT QU Qawy QcQ QZ Qt6 QaD QawU QaH QQ QJS QFw Qab QJ Qac Qi5 Qbm QiN QI9 Qbh QaI QN QmF Qaq Qas Qip QMO QDo Qae QeQ Qcp QapK Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Permutation.
Import lemmas.
Theorem YgtV {F}(s t:state 64 F)hp log outer src prior key ret:let a:=table_arrays_at outer in let bits:=(n2w(Yau outer)*n2w 8)%w in
YaP s hp outer ->Yo s hp ->w2n hp<=w2n Yz ->w2n log+YJ<=dimword 64 ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->Yaw(fun b n=>b=log/\n=YJ)outer ->
(YzJ s hp outer key) ->mapped s ->Ya s(strlit "t")(Yx outer) ->Ya s(strlit "key")key ->Ya s(strlit "value")(Yx src) ->Yau src=32 ->Yhc s(Yx outer)bits(Yf8 prior) ->evaluate(Yi guestFn_jset,s)=(Some(panSem.Return ret),t) ->exists top row,Yo t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yz/\Yx row=Yx outer/\
YaP t top row/\Yhc t(Yx row)bits(Yf8(src::prior)) /\YVf t row(src::prior).
Proof.
intros a bits Row H Fit Bound J Cap Away Query M T K V W Values Run.
destruct(YYF _ s s t hp log _ key _ ret M H Fit Bound J Cap T K V(reached_root _ _)Run)as(en&fin&rv&next&n&At&SetRun&Frame&_&Te&Ke&Ve&A&Grow&_&Names&Dom&Byte&Mem).
assert(Old:forall b len x,YZ outer b len ->YB b len x ->memory en x=memory s x).
{ intros b len x Seg Cell;pose proof(YiS s hp outer b len Row Seg);pose proof(Away log YJ b len(conj eq_refl eq_refl)Seg).
apply Mem;unfold YB in Cell;unfold YV in*;lia. }
assert(P:Yo en next)by(unfold Yo;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Me:mapped en)by exact(path_mapped _ _ _ _ M At).
assert(Q:YzJ en next outer key).
{ destruct Query as[Query|High];[left|right;exact High].
destruct Query as[Empty|Query].
- left;unfold Yd7,Yj in*;rewrite(Old(Yx outer)88);[exact Empty|left;auto|].
pose proof(YiS s hp outer(Yx outer)88 Row(or_introl(conj eq_refl eq_refl)));unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- right;destruct Query as(Allocated&Fit' &Disjoint);split;[intros x I;destruct(Allocated x I);split;[lia|assumption]|split;[lia|exact Disjoint]]. }
destruct(YgtM en fin next outer src prior key rv(YqT en hp next outer(Yeq s en hp outer Row Dom Byte Old)(proj1 Grow))P A(proj2 Grow)Q Me Te Ke Ve W(YWV s en hp outer _ _ Row Dom Old Values)SetRun)as(stop&r&Choice&Ready&Own&Index).
destruct(YGG(w2n next)en fin _ Me ltac:(exists next;split;[exact P|lia])SetRun Logic.I)as(top&Pt&More&Limit).
destruct(YYQ en fin _ Me ltac:(exists next;exact(conj P A))SetRun Logic.I)as(q&Pq&Aq).
rewrite Pt in Pq;injection Pq as<-.
assert(Order:w2n stop<=w2n top/\Yx r=Yx outer).
{ destruct Choice as[(-> & ->)|(ns&ord& -> &Ps&_)];[auto|unfold Yo in Ps;rewrite Pt in Ps;injection Ps as<-;split;[lia|reflexivity]]. }
exists top,r;split;[change(Yo(Yl t)top);rewrite Frame;exact Pt|split;[exact Aq|split;[lia|split;[exact(proj2 Order)|]]]].
split;[apply(Yib fin t top r Frame);exact(YqT fin stop top r Ready(proj1 Order))|].
change(Yhc(Yl t)(Yx r)bits(Yf8(src::prior)) /\YVf(Yl t)r(src::prior));rewrite Frame;exact(conj Own Index).
Qed.
Theorem YgtW {F}(s t:state 64 F)hp log outer src prior key:let a:=table_arrays_at outer in let bits:=(n2w(Yau outer)*n2w 8)%w in
YaP s hp outer ->Yo s hp ->w2n hp<=w2n Yz ->w2n log+YJ<=dimword 64 ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->Yaw(fun b n=>b=log/\n=YJ)outer ->
(YzJ s hp outer key) ->mapped s ->Ya s(strlit "outer")(Yx outer) ->Ya s(strlit "addr")key ->Ya s(strlit "inner")(Yx src) ->YaP s hp src ->Yd7 s(Yx src) ->Yaw(YZ src)outer ->Yaw(fun b n=>b=log/\n=YJ)src ->w2n log+YJ<=w2n hp ->Yau src=32 ->Yhc s(Yx outer)bits(Yf8 prior) ->evaluate(YeIp,s)=(None,t) ->exists top row,Yo t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yz/\Yx row=Yx outer/\
YaP t top row/\Yhc t(Yx row)bits(Yf8(src::prior)) /\YVf t row(src::prior) /\
Yau row=Yau outer/\YaP t top src/\Yd7 t(Yx src) /\
Yaw(fun b n=>b=log/\n=YJ)row/\Yaw(YZ row)src.
Proof.
intros a bits Row H Fit Bound J Cap Outside Query M T K V Peer Empty Apart Inside LogTop W Owned Run.
destruct(YeKh s t outer(Yx src)key(strlit "outer")(strlit "addr")(strlit "inner")M T K V Run)as(en&fin&rv&Entry&Exit&Te&Ke&Ve&Body).
assert(Names:globals en=globals s)by exact(f_equal(@globals 64 F)Entry).
assert(Q:YzJ en hp outer key).
{ destruct Query as[Query|High];[left|right;exact High].
destruct Query as[Z|Q];[left;change(Yd7(Yl en)(Yx outer));rewrite Entry;exact Z|right;exact Q]. }
destruct(YgtV en fin hp log outer src prior key rv(Yib s en hp outer Entry Row)ltac:(unfold Yo;rewrite Names;exact H)Fit Bound ltac:(rewrite Names;exact J)ltac:(rewrite Names;exact Cap)Outside Q
ltac:(change(mapped(Yl en));rewrite Entry;exact M)Te Ke Ve W
ltac:(change(Yhc(Yl en)(Yx outer)bits(Yf8 prior));rewrite Entry;exact Owned)Body)as(top&row&P&A&Size&Id&R&O&I).
destruct(YgtN en fin hp log outer key(Yx src)rv(Yib s en hp outer Entry Row)ltac:(unfold Yo;rewrite Names;exact H)Fit Bound ltac:(rewrite Names;exact J)ltac:(rewrite Names;exact Cap)Outside Q
ltac:(change(mapped(Yl en));rewrite Entry;exact M)Te Ke Ve Body)as(stop&target&Hp&_&_&Id2&Width&Shape&Sep&Keep).
assert(Eq:target=row)by exact(Y6h fin stop top target row(proj1 Shape)(proj1 R)ltac:(congruence));subst target.
assert(Words:forall b n x,YZ src b n ->YB b n x ->memory t x=memory s x).
{ intros b n x S Cell;pose proof(YiS s hp src b n Peer S)as Bounds.
pose proof(proj1 Peer)as(Base&Wd&Wide&Rep);pose proof(Ycw s hp _ _ _ _ Rep Base Wide b n S)as(Low&Len&High).
change(memory(Yl t)x=memory(Yl s)x);rewrite Exit,<-Entry.
apply(Keep b n x);try lia;try exact Cell.
- specialize(Inside _ _ _ _(conj eq_refl eq_refl)S);unfold YV in*;lia.
- intros c len d size[-> ->]D;exact(Apart b n d size S D). }
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(Linked:YaP t top src)by exact(YqT t hp top src(Yeq s t hp src Peer D B Words)(proj1 Size)).
assert(Z:Yd7 t(Yx src)).
{ unfold Yd7,Yj in*;rewrite(Words(Yx src)88);[exact Empty|left;auto|].
pose proof(YiS s hp src(Yx src)88 Peer(or_introl(conj eq_refl eq_refl)));unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
exists top,row;split;[change(Yo(Yl t)top);rewrite Exit;exact P|].
refine(conj A(conj Size(conj Id(conj(Yib fin t top row Exit R)_)))).
split;[change(Yhc(Yl t)(Yx row)bits(Yf8(src::prior)));rewrite Exit;exact O|].
split;[change(YVf(Yl t)row(src::prior));rewrite Exit;exact I|].
refine(conj Width(conj Linked(conj Z(conj(Sep log YJ LogTop Outside)_)))).
intros b n c len Rseg Sseg.
assert(Away:Yaw(fun d k=>d=c/\k=len)row).
{ apply Sep;[pose proof(YiS s hp src c len Peer Sseg);lia|].
intros d k y size[-> ->]Target;exact(Apart c len y size Sseg Target). }
specialize(Away _ _ _ _(conj eq_refl eq_refl)Rseg);unfold YV in*;lia.
Qed.
Theorem YgtX {F}(s t:state 64 F)hp log outer src prior key:let a:=table_arrays_at outer in let bits:=(n2w(Yau outer)*n2w 8)%w in
YaP s hp outer ->Yo s hp ->w2n hp<=w2n Yz ->w2n log+YJ<=dimword 64 ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->Yaw(fun b n=>b=log/\n=YJ)outer ->
(YzJ s hp outer key) ->mapped s ->Ya s(strlit "outer")(Yx outer) ->Ya s(strlit "addr")key ->Ya s(strlit "inner")(Yx src) ->YaP s hp src ->Yd7 s(Yx src) ->Yaw(YZ src)outer ->Yaw(fun b n=>b=log/\n=YJ)src ->w2n log+YJ<=w2n hp ->Yau src=32 ->Yhc s(Yx outer)bits(Yf8 prior) ->evaluate(YeIp,s)=(None,t) ->exists top row,Yo t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yz/\Yx row=Yx outer/\
YaP t top row/\Yhc t(Yx row)bits(Yf8(src::prior)) /\YVf t row(src::prior) /\
Yau row=Yau outer/\YaP t top src/\Yd7 t(Yx src) /\
Yaw(fun b n=>b=log/\n=YJ)row/\Yaw(YZ row)src/\
(forall peer,YaP s hp peer ->Yaw(fun b n=>b=log/\n=YJ)peer ->Yaw(YZ peer)outer ->YaP t top peer/\Yaw(YZ peer)row).
Proof.
intros a bits Row H Fit Bound J Cap Outside Query M T K V Peer Empty Apart Inside LogTop W Owned Run.
destruct(YeKh s t outer(Yx src)key(strlit "outer")(strlit "addr")(strlit "inner")M T K V Run)as(en&fin&rv&Entry&Exit&Te&Ke&Ve&Body).
assert(Names:globals en=globals s)by exact(f_equal(@globals 64 F)Entry).
assert(Q:YzJ en hp outer key).
{ destruct Query as[Query|High];[left|right;exact High].
destruct Query as[Z|Q];[left;change(Yd7(Yl en)(Yx outer));rewrite Entry;exact Z|right;exact Q]. }
destruct(YgtW s t hp log outer src prior key Row H Fit Bound J Cap Outside Query M T K V Peer Empty Apart Inside LogTop W Owned Run)as(top&row&P&A&Size&Id&R&O&I&Width&Src&Z&Out&Pair).
destruct(YgtO en fin hp log outer key(Yx src)rv(Yib s en hp outer Entry Row)ltac:(unfold Yo;rewrite Names;exact H)Fit Bound ltac:(rewrite Names;exact J)ltac:(rewrite Names;exact Cap)Outside Q
ltac:(change(mapped(Yl en));rewrite Entry;exact M)Te Ke Ve Body)as(stop&target&Hp&_&_&Id2&_&Shape&Peers).
assert(Frame:Yl fin=Yl t)by exact(eq_sym Exit).
assert(Top:Yo t stop)by(change(Yo(Yl t)stop);rewrite Exit;exact Hp).
unfold Yo in Top,P;rewrite P in Top;injection Top as<-.
assert(Eq:target=row)by exact(Y6h t top top target row(proj1(Yib fin t top target Exit Shape))(proj1 R)ltac:(congruence));subst target.
exists top,row;refine(conj P(conj A(conj Size(conj Id(conj R(conj O(conj I(conj Width(conj Src(conj Z(conj Out(conj Pair _)))))))))))).
intros peer Before Away Disj.
destruct(Peers peer(Yib s en hp peer Entry Before)Away Disj)as(Done&Sep).
exact(conj(Yib fin t top peer Exit Done)Sep).
Qed.
Theorem YgtY {F}(s t:state 64 F)hp log outer prior key owns peers:let a:=table_arrays_at outer in let bits:=(n2w(Yau outer)*n2w 8)%w in
sourceBase<=w2n hp ->aligned 3 hp ->Yc1 s hp owns(outer::peers) ->(forall b n,owns b n ->w2n b+n<=w2n hp) ->YaP s hp outer ->Yo s hp ->w2n hp<=w2n Yz ->w2n log+YJ<=dimword 64 ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->owns log YJ ->
(YzJ s hp outer key) ->mapped s ->Ya s(strlit "outer")(Yx outer) ->Ya s(strlit "addr")key ->Yhc s(Yx outer)bits(Yf8 prior) ->evaluate(Ypz,s)=(None,t) ->exists top row src,Yx src=hp/\Yau src=32/\Yo t top/\aligned 3 top/\w2n hp+88<=w2n top<=w2n Yz/\Yx row=Yx outer/\
YaP t top row/\Yhc t(Yx row)bits(Yf8(src::prior)) /\YVf t row(src::prior) /\Yau row=Yau outer/\YaP t top src/\Yd7 t(Yx src) /\
Yaw(fun b n=>b=log/\n=YJ)row/\Yaw(fun b n=>b=log/\n=YJ)src/\Yaw(YZ row)src/\
Ya t(strlit "inner")(Yx src) /\(forall k,k<>strlit "inner" ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) /\
(forall peer,YaP s hp peer ->Yaw(fun b n=>b=log/\n=YJ)peer ->Yaw(YZ peer)outer ->YaP t top peer/\Yaw(YZ peer)row/\Yaw(YZ peer)src).
Proof.
intros a bits Base Al Group Bounds Row H Fit Bound J Cap Log Query M T K Owned Run.
unfold Ypz in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YeIq,s))as[[res|]mid]eqn:Alloc in Run;[discriminate Run|].
destruct(YeId s mid(strlit "inner")hp owns _ M H Base Fit Al Group Bounds Alloc)as(Loc&G&Keep&next&src&Ptr&A&Grow&Name&Addr&Width&_&Ready&Others&Peers).
destruct(evaluate_invariants _ _ _ _ Alloc)as(Dom&_&Byte&_).
assert(Old:forall b n x,YZ outer b n ->YB b n x ->memory mid x=memory s x).
{ intros b n x Seg Cell;apply Keep;pose proof(YiS s hp outer b n Row Seg);unfold YB in Cell;lia. }
assert(Q:YzJ mid next outer key).
{ destruct Query as[Query|High];[left|right;exact High].
destruct Query as[Z|Q].
- left;unfold Yd7,Yj in*;rewrite(Old(Yx outer)88);[exact Z|left;auto|].
pose proof(YiS s hp outer(Yx outer)88 Row(or_introl(conj eq_refl eq_refl)));unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- right;destruct Q as(Allocated&Fit' &Disjoint);split;[intros x I;destruct(Allocated x I);split;[lia|assumption]|split;[lia|exact Disjoint]]. }
assert(Outside:Yaw(fun b n=>b=log/\n=YJ)outer).
{ intros b n c k[-> ->]D;exact(proj2(proj1 Group outer(or_introl eq_refl))_ _ _ _ Log D). }
assert(Inside:Yaw(fun b n=>b=log/\n=YJ)src).
{ intros b n c k[-> ->]D;exact(proj2(proj1 Peers src(or_introl eq_refl))_ _ _ _ Log D). }
assert(Z:Yan mid(Yx src)24(n2w 0))by(rewrite Addr;exact(YeKs s mid(strlit "inner")hp M H Base Fit Al Alloc)).
destruct(YeLC mid next src Ready Z)as(Src&Empty&_).
assert(Apart:Yaw(YZ src)outer).
{ apply(proj2 Peers outer src);[right;left;reflexivity|left;reflexivity|rewrite Addr;exact(Others outer(or_introl eq_refl))]. }
destruct(YgtX mid t next log outer src prior key(YqT mid hp next outer(Yeq s mid hp outer Row Dom Byte Old)ltac:(lia))Ptr(proj2 Grow)Bound ltac:(rewrite G by(cbn;tauto);exact J)ltac:(rewrite G by(cbn;tauto);exact Cap)Outside Q(YQ _ _ _ _ Alloc M)ltac:(unfold Ya;rewrite Loc by discriminate;exact T)ltac:(unfold Ya;rewrite Loc by discriminate;exact K)ltac:(rewrite Addr;exact Name)Src Empty Apart Inside ltac:(pose proof(Bounds _ _ Log);lia)Width(YWV s mid hp outer _ _ Row Dom Old Owned)Run)as(top&row&P&Align&Size&Id&R&O&I&W&Linked&E&Out&Pair&Remain).
destruct(Yc5 mid t None _ _ Run)as(fn&ls&rt&rv&fin&_&_&_&Locals).
exists top,row,src;refine(conj Addr(conj Width(conj P(conj Align(conj _(conj Id(conj R(conj O(conj I(conj W(conj Linked(conj E(conj Out(conj Inside(conj Pair _)))))))))))))));[lia|].
split;[unfold Ya;rewrite Locals,Addr;exact Name|].
split;[intros k Ne;rewrite Locals;apply Loc;exact Ne|].
intros peer Before LogApart TableApart.
assert(Peer:YaP mid next peer).
{ apply(YqT mid hp next peer);[|lia];apply(Yeq s mid hp peer Before Dom Byte).
intros b n x Seg Cell;apply Keep;pose proof(YiS s hp peer b n Before Seg);unfold YB in Cell;lia. }
destruct(Remain peer Peer LogApart TableApart)as(End&SeparateRow).
refine(conj End(conj SeparateRow _));intros b n c k Bs Cs.
pose proof(YiS s hp peer b n Before Bs).
pose proof(Yde mid next src c k Ready Cs)as Range;rewrite Addr in Range;left;lia.
Qed.
End Qbjo.
Module Qbjp.
Import Parameters.
Import alignment.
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
Import QaB QbTY Qbjm Qbji Qbjn Qbjo QbTe QbTa QeH QY Qag QU QZ Qt6 QaD Qxm Qax0 QkZ QEX QDL QaH QQ Qb4G QvJ QJ QGS Qawg QaxL QiN QCX Qaa QaI QaR QN Qaq Qas QzO Qax1 QEg Qazf Qazg Qazh QDo Qazw Qazu QHl Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Theorem YgtZ {F}(s t:state 64 F)bs tx hp log buf outer rows msg fence first owns n addr:mapped s ->Y7 s bs tx msg fence first owns ->YmL s tx hp log buf outer rows ->YsE s log(w2n n)(Ywg s tx(Yx outer)rows) ->Yxz s log(w2n n)outer rows ->Yk1 s log(w2n n)hp outer ->YWE s tx log(w2n n)hp rows ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->88<=w2n log ->88<=w2n tx ->w2n tx+72<=w2n(Yx outer) ->YV tx 72 log YJ ->w2n buf+128<=w2n hp ->Ya s(strlit "outer")(Yx outer) ->Ya s(strlit "addr")addr ->YzJ s hp outer addr ->YAz Ypz s log ->evaluate(Ypz,s)=(None,t) ->exists fresh,Yx fresh=hp/\Yau fresh=32/\Ya t(strlit "inner")hp/\
FLOOKUP(globals t)(strlit "journal_n")=Some(ValWord(n+n2w 1)%w) /\w2n n<YbH/\
YOI t tx hp log buf(Yx outer)(fresh::rows)(w2n n+1) /\
YsE t log(w2n n+1)(Ywg t tx(Yx outer)(fresh::rows)).
Proof.
intros M RunTables Dir Targets Ptr Keys Inner Count Low Tlow Older Apart Lbuf T K Query Updates Run.
pose proof Dir as(Ts&Slot&Base&Al&H&Fit&J&Cap&SD&Owned).
pose proof SD as(Row&L&_);pose proof(YiS s hp outer _ _ Row(or_introl(conj eq_refl eq_refl)))as Header.
pose proof(YIQ s hp log outer Row L)as Away;set(P:=fun(b:word 64)(n:N)=>b=log/\n=YJ).
assert(G:Yc1 s hp P[outer]).
{ split;[intros r[<-|[]];exact(conj(proj1 Row)Away)|intros r q[<-|[]][<-|[]];congruence]. }
assert(Bd:w2n log+YJ<=dimword 64)by(pose proof(w2n_lt hp);lia).
destruct(YgtY s t hp log outer rows addr P[]Base Al G ltac:(intros c len[-> ->];lia)Row H Fit Bd J Cap(conj eq_refl eq_refl)Query M T K Owned Run)as(top&row&src&Addr&Width&Pt&A&Grow&Id&R&O&I&W&Linked&Empty&Out&Inside&Sep&Name&Locals&Rest).
assert(Keep:forall x,YB tx 72 x ->memory t x=memory s x).
{ exact(YgtQ s t hp log outer addr P[]tx 72 Base Al G ltac:(intros c len[-> ->];lia)Row H Fit Bd J Cap(conj eq_refl eq_refl)Query M T K Tlow ltac:(lia)Older Apart Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_).
assert(Slots:forall off tab,off+8<=72 ->Yan s tx off tab ->Yan t tx off tab).
{ intros off tab Range(Access&Cell);split;[rewrite Dom;exact Access|].
unfold Yj;rewrite Keep;[exact Cell|unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia]. }
assert(Stable:forall k,List.In k[strlit "ts";strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k[<-|[<-|[<-|[]]]];destruct journal_globals_fixed as[Jf Cf];[exact(Yar _ _(proj1 message_transaction_pointer) (Ypz,s)(proj1 M)eq_refl _ _ Run)|exact(Yar _ _(proj2 Jf) (Ypz,s)(proj1 M)eq_refl _ _ Run)|exact(Yar _ _(proj2 Cf) (Ypz,s)(proj1 M)eq_refl _ _ Run)]. }
assert(Dt:YmL t tx top log buf row(src::rows)).
{ refine(conj _(conj _(conj _(conj A(conj Pt(conj _(conj _(conj _(conj _ _))))))))).
- rewrite Stable by(cbn;tauto);exact Ts.
- rewrite Id;exact(Slots 32 _ ltac:(lia)Slot).
- lia.
- lia.
- rewrite Stable by(cbn;tauto);exact J.
- rewrite Stable by(cbn;tauto);exact Cap.
- exact(YeLM s t hp top log buf outer rows row src SD Lbuf Addr Width Id R Linked Sep Rest).
- rewrite W;exact O. }
destruct(YecY s t bs tx hp log buf outer rows msg fence first owns n addr M RunTables Dir Targets Count Low T K Updates Run)as(Nt&Room&Ct).
exists src;refine(conj Addr(conj Width(conj _(conj Nt(conj Room(conj _ _)))))).
- rewrite<-Addr;exact Name.
- exists top,row,(src::rows);refine(conj _(conj _(conj Id(conj Dt(conj _(conj _ _))))));[tauto|lia| | |].
+exact(YecZ s t tx hp log buf outer rows n addr M Dir Count Low T K Updates Run Ptr row src Id).
+exact(YgtS s t tx hp log buf outer rows n addr M Dir Count Low T K Query Updates Run Keys top row src Pt R Id Addr Width).
+exact(YecX s t bs tx hp log buf outer rows msg fence first owns n addr M RunTables Dir Targets Count Low T K Updates Run Inner src top Addr ltac:(lia)).
- intros i Lt;destruct(Ct i Lt)as(a&k&v&Tab&Key&Saved&Cases);exists a,k,v;refine(conj Tab(conj Key(conj Saved _))).
destruct Cases as[(off&Ix&Sl)|[E|(r&Ir&Eq&Size)]].
+left;exists off;split;[exact Ix|apply(Slots off a);[destruct Ix as[<-|[<-|[<-|[]]]];lia|exact Sl]].
+right;left;exact E.
+right;right;exists r;split;[right;exact Ir|auto].
Qed.
Theorem Ygta {F}(s t:state 64 F)bs tx hp log buf outer rows msg fence first owns n addr key ret:mapped s ->Y7 s bs tx msg fence first owns ->YmL s tx hp log buf outer rows ->YsE s log(w2n n)(Ywg s tx(Yx outer)rows) ->Yxz s log(w2n n)outer rows ->Yk1 s log(w2n n)hp outer ->YWE s tx log(w2n n)hp rows ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->88<=w2n log ->88<=w2n tx ->w2n tx+72<=w2n(Yx outer) ->YV tx 72 log YJ ->w2n buf+128<=w2n hp ->Ya s(strlit "outer")(Yx outer) ->Ya s(strlit "addr")addr ->YzJ s hp outer addr ->Ya s(strlit "key")key ->eval s YDH=Some(ValWord(n2w 1)) ->YAz YqD s log ->evaluate(YqD,s)=(Some(panSem.Return ret),t) ->exists fresh,Yx fresh=hp/\Yau fresh=32/\
FLOOKUP(globals t)(strlit "journal_n")=Some(ValWord((n+n2w 1)+n2w 1)%w) /\w2n n+2<=YbH/\
YOI t tx hp log buf(Yx outer)(fresh::rows)(w2n n+2) /\
YsE t log(w2n n+2)(Ywg t tx(Yx outer)(fresh::rows)).
Proof.
intros M RunTables Dir Targets Ptr Keys Inner Count Low Tlow Older Apart Lbuf T K Query Value Guard Updates Run.
destruct(YaD YAh _ s t ret eq_refl Run)as(u&Sel&Tail).
assert(Rsel:reached YqD s YAh s)by(eapply reached_child;[apply reached_root|apply seq_left_run]).
assert(Rtail:reached YqD s YHV u)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact Sel]).
assert(Rmiss:reached YqD s Ypz s).
{ pose proof(branch_run YDH Ypz(Assign Local(strlit "inner")(RField 1(Var Local(strlit "m"))))s(n2w 1)Guard)as Step.
exact(reached_child _ _ _ _ _ _ Rsel Step). }
assert(Sub:forall q st,reached YqD s q st ->YAz q st log).
{ destruct Updates as(Sets&Dels);intros q st Site;split;intros x At;[apply Sets|apply Dels];eapply Yn;eassumption. }
unfold YAh in Sel;rewrite evaluate_eqn in Sel;cbn[evaluate_body]in Sel;rewrite Guard in Sel;change(evaluate(Ypz,s)=(None,u))in Sel.
destruct(YgtZ s u bs tx hp log buf outer rows msg fence first owns n addr M RunTables Dir Targets Ptr Keys Inner Count Low Tlow Older Apart Lbuf T K Query(Sub _ _ Rmiss)Sel)as(fresh&FId&Width&Name&Nu&Room& (mid&row&srcs&Reg&Grow&Id&Du&Pu&Ku&Iu) &Hu).
assert(Fresh:Yf8 srcs hp)by(apply(Reg hp);exists fresh;split;[left;reflexivity|auto]).
destruct Fresh as(src&Ix&Addr&Size).
pose proof Dir as(_&_&Base&Al&H&Fit&J&Cap& (R&L&_) &O).
pose proof(YiS s hp outer _ _ R(or_introl(conj eq_refl eq_refl)))as Header.
set(P:=fun(b:word 64)(n:N)=>b=log/\n=YJ).
assert(G:Yc1 s hp P[outer]).
{ split;[intros r[<-|[]];exact(conj(proj1 R)(YIQ s hp log outer R L))|intros r q[<-|[]][<-|[]];congruence]. }
destruct(YgtY s u hp log outer rows addr P[]Base Al G ltac:(intros c len[-> ->];lia)R H Fit ltac:(pose proof(w2n_lt hp);lia)J Cap(conj eq_refl eq_refl)Query M T K O Sel)as(_&_&created&Created&_&_&_&_&_&_&_&_&_&_&Empty&_&_&_&_&Loc&_).
assert(Next:w2n(n+n2w 1)%w=w2n n+1).
{ unfold word_add;rewrite w2n_n2w;change(w2n(n2w 1:word 64))with 1;apply N.mod_small;change(YbH)with 524288 in Room;change(dimword 64)with 18446744073709551616;lia. }
assert(Actual:YsE u log(w2n n+1)(Ywg u tx(Yx row)srcs)).
{ intros i Lt;destruct(Hu i Lt)as(a&k&v&Tab&Key' &Saved&Cases);exists a,k,v;refine(conj Tab(conj Key'(conj Saved _))).
rewrite Id;destruct Cases as[C|[C|C]];[left;exact C|right;left;exact C|right;right;exact(proj2(Reg a)C)]. }
rewrite<-Next in Actual,Pu,Ku,Iu.
destruct(Yeco u t tx mid log buf row srcs(n+n2w 1)%w src key ret(YQ _ _ _ _ Sel M)Du Ix Actual Pu Ku Iu Nu Low Tlow Apart
ltac:(rewrite Addr;exact Name)ltac:(unfold Ya;rewrite Loc by discriminate;exact Value)ltac:(left;rewrite Addr,<-Created;exact Empty) (Sub _ _ Rtail)Tail)as(Nt&Room2& (stop&out&last&Reg' &More&Id' &D' &P' &K' &I') &Hist).
exists fresh;refine(conj FId(conj Width(conj Nt(conj _(conj _ _)))));[lia| |].
- exists stop,out,last;refine(conj _(conj _(conj(eq_trans Id' Id)(conj D'(conj _(conj _ _))))));[intros a;specialize(Reg a);specialize(Reg' a);tauto|lia| | |];replace(w2n n+2)with(w2n(n+n2w 1)%w+1)by lia;assumption.
- intros i Lt;destruct(Hist i ltac:(lia))as(a&k&v&Tab&Key' &Saved&Cases);exists a,k,v;refine(conj Tab(conj Key'(conj Saved _))).
rewrite<-Id;destruct Cases as[C|[C|C]];[left;exact C|right;left;exact C|right;right;exact(proj1(Reg a)C)].
Qed.
Theorem Ygtb {F}(s t:state 64 F)bs tx floor log kb address lo items hp outer registry count msg fence first owns target ret:mapped s ->Y7 s bs tx msg fence first owns ->YFS s tx floor log kb address lo items hp outer registry count ->88<=w2n log ->w2n log+YJ<=w2n tx ->w2n tx+72<=w2n address ->w2n kb+128<=w2n log ->lo<=w2n hp ->Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->Ya s(strlit "outer")address ->
(eval s YDH=Some(ValWord(n2w 1)) ->w2n target<=w2n log \/YzJ s hp outer target) ->evaluate(YqD,s)=(Some(panSem.Return ret),t) ->exists last sources,FLOOKUP(globals t)journal_key=Some(ValWord last) /\w2n last<=YbH/\
YOI t tx floor log kb address sources(w2n last) /\
YsE t log(w2n last)(Ywg t tx address sources) /\YRk lo sources/\
((w2n last=w2n count+1/\sources=registry) \/
(w2n last=w2n count+2/\exists fresh,Yx fresh=hp/\Yau fresh=32/\sources=fresh::registry)).
Proof.
intros M Tables(N0&Grow&Id&Live&Targets&Ptr&Keys&Inner&Low&Cover&Choice)L After Older Buf Hp Addr K Table Query Run.
subst address.
assert(Inc:forall n:word 64,w2n n<YbH ->w2n(n+n2w 1)%w=w2n n+1).
{ intros n I;apply Yq;change(dimword 64)with 18446744073709551616;unfold YbH in I;lia. }
assert(Weaken:forall rs n,YOI t tx hp log kb(Yx outer)rs n ->YOI t tx floor log kb(Yx outer)rs n).
{ intros rs n(top&row&members&Eq&G&Rest).
exists top,row,members;exact(conj Eq(conj(N.le_trans _ _ _ Grow G)Rest)). }
pose proof Live as(_&_&_&Al&_&_&_&_& (_&_&Each&_) &_).
destruct Choice as[Miss|(src&I&_&Pair)].
- pose proof Tables as(top&_&_&_&H&_&_&_&Tx&Fst&Msg&Bound&_).
pose proof Live as(_&_&_&_&H0&_).
unfold Yo in H,H0;rewrite H0 in H;injection H as<-.
assert(Q:YzJ s hp outer target).
{ destruct(Query Miss)as[Early|Q];[left;exact(YgJa s tx hp log kb outer registry target Live Early)|exact Q]. }
pose proof(YgtU s t tx hp log kb outer registry target kb ret L M Live Table Addr Q K Miss Run)as Updates.
destruct(Ygta s t bs tx hp log kb outer registry msg fence first owns count target kb ret
M Tables Live Targets Ptr Keys Inner N0 L ltac:(lia)Older(or_intror After)ltac:(lia)Table Addr Q K Miss Updates Run)as(fresh&A&Width&C&Cap&Dir&Last).
exists((count+n2w 1)+n2w 1)%w,(fresh::registry);split;[exact C|].
rewrite !Inc by(try rewrite Inc by lia;lia).
replace(w2n count+1+1)with(w2n count+2)by lia.
refine(conj Cap(conj(Weaken _ _ Dir)(conj Last(conj _ _)))).
+apply YetK;[exact Low|now rewrite A].
+right;split;[reflexivity|exists fresh;auto].
- destruct(Each src I)as(Tr&Earlier&Floor&_).
pose proof Live as(_&_&_&_&Ptr0&Fit&J&Capacity&_).
pose proof(YgJT s t log hp src kb ret M Ptr0 Fit J Capacity Tr Pair K Floor Run)as Updates.
destruct(Yecq s t tx hp log kb outer registry count src kb ret M Live I Targets Ptr Keys Inner
N0 L ltac:(lia) (or_intror After)Pair K(YeLF s hp kb src Al Tr Earlier)Updates Run)as(C&Cap&Dir&Last).
exists(count+n2w 1)%w,registry;split;[exact C|].
rewrite Inc by exact Cap.
refine(conj _(conj(Weaken _ _ Dir)(conj Last(conj Low _))));[lia|left;auto].
Qed.
End Qbjp.
Module Qbjq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import alignment.
Import QbTV QbUN Qbji Qbjl QY QT QU QcQ QNb QLX QZ QaD QtH QIf QkZ QQ Qab QJ Qac Qb9 QGS Qb08 QQe QI9 QN Qaq Qas Qip QzO Qae QeQ Qcp Qazp Qaza Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Local Abbreviation js:=(Yi guestFn_jset).
Theorem Ygtc {F}(s t:state 64 F)hp tx log n target key val ret:mapped s ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->88<=w2n log ->w2n log+YJ<=w2n tx ->w2n tx+72<=w2n(Yx target) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->FLOOKUP(globals s)journal_key=Some(ValWord n) ->YaP s hp target ->YzJ s hp target key ->Ya s(strlit "t")(Yx target) ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->Yt2 s tx log ->YgKe s hp tx target ->evaluate(js,s)=(Some(panSem.Return ret),t) ->Yt2 t tx log/\
(forall off,off+8<=72 ->Yj t tx off=Yj s tx off).
Proof.
intros M H Al Fit Low After Before J Cap Count Tr Q T K V Owners Sep Run.
pose proof(YB0 s hp target _ _ Tr(or_introl(conj eq_refl eq_refl)))as(_&_&End).
assert(Bound:w2n log+YJ<=dimword 64)by(pose proof(w2n_lt hp);lia).
pose proof(YIQ s hp log target Tr ltac:(lia))as Away.
pose proof(YgJN s log hp target M H Fit J Cap Tr T ltac:(lia))as U.
destruct(YedF s t hp log n _ ret M H Fit Bound J Cap Count T Run)as(Nt&Room).
destruct(YecS js s s t hp log target key val ret Tr M H Fit Bound J Cap T K V(reached_root _ _)Run)as(en&fin&rv&j&At&SetRun&Exit&_&_&_&_&_&Span&_&Names&_).
set(next:=Yab hp(n2w(Yau target)))in*.
assert(P:Yo en next)by(unfold Yo;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
destruct(YGG(w2n next)en fin _(path_mapped _ _ _ _ M At)ltac:(exists next;split;[exact P|lia])SetRun Logic.I)as(top&Pt&More&Limit).
assert(Ht:Yo t top)by(change(Yo(Yl t)top);rewrite Exit;exact Pt).
destruct(YgtN s t hp log target key val ret Tr H Fit Bound J Cap Away Q M T K V Run)as(_top&_row&_&_&_&_&_&_&_&Keep).
assert(Tx:Yaw(fun b len=>b=tx/\ len=72)target).
{ pose proof Tr as((_&_&_&_&_&_&_&_&pos&z&ls&free&Lay&_) &_).
destruct Lay as((Head&NodeEnd&OrdEnd) &Key&KeyEnd&_).
intros b len c k[-> ->]Seg;destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];left;lia. }
destruct(YgtO s t hp log target key val ret Tr H Fit Bound J Cap Away Q M T K V Run)as(stop&row&Ps&_&_&_&_&_&Peers).
unfold Yo in Ps;rewrite Ht in Ps;injection Ps as<-.
assert(TxKeep:forall off,off+8<=72 ->Yj t tx off=Yj s tx off).
{ intros off Size;unfold Yj;rewrite(Keep tx 72);[reflexivity|lia|lia|lia|right;exact After|exact Tx|].
unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split;[|exact TxKeep].
intros endhp last Hp C off I.
unfold Yo in Hp;rewrite Ht in Hp;injection Hp as<-.
rewrite Nt in C;injection C as<-.
destruct(Owners hp n H Count off I)as(peer&Slot&Ready&Gap&Hist).
exists peer;split.
- rewrite TxKeep;[exact Slot|cbn in I;intuition lia].
- split;[exact(proj1(Peers peer Ready Gap(Sep off peer I Slot Ready)))|split;[exact Gap|]].
pose proof(Yecj js s s t hp log n ret target peer Tr M H Fit ltac:(lia)J Cap Count T Ready Al Hist Low U M(reached_root _ _)Run)as Keys.
assert(Inc:w2n(n+n2w 1)%w=w2n n+1).
{ apply Yq;change(dimword 64)with 18446744073709551616;unfold YbH in Room;lia. }
rewrite Inc;apply(YLi t t log(w2n n+1)(w2n n+1)next top peer peer(N.le_refl _)eq_refl);
[reflexivity|intros k Reg;exact(Y7L next peer k top Reg More)|exact Keys].
Qed.
Theorem Ygtd {F}(s en fin t:state 64 F)hp top tx log n target key val ret:Yo s hp ->88<=w2n log ->w2n log+YJ<=w2n tx ->w2n tx+72<=w2n(Yx target) ->FLOOKUP(globals s)journal_key=Some(ValWord n) ->w2n n<=YbH ->YaP s hp target ->YzJ s hp target key ->Yt2 s tx log ->YgKe s hp tx target ->mapped en ->Yo en top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yz ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->FLOOKUP(globals en)journal_key=Some(ValWord n) ->memaddrs en=memaddrs s ->be en=be s ->(forall a,w2n a+8<=w2n hp ->memory en a=memory s a) ->Ya en(strlit "t")(Yx target) ->Ya en(strlit "key")key ->Ya en(strlit "value")val ->evaluate(js,en)=(Some(panSem.Return ret),fin) ->Yl t=Yl fin ->Yt2 t tx log/\
(forall off,off+8<=72 ->Yj t tx off=Yj s tx off).
Proof.
intros H Low After Before Count Room Tr Q Owners Sep M P A Grow J Cap N D B Old T K V Run Exit.
assert(Row:forall r,YaP s hp r ->YaP en top r).
{ intros r R;apply(YqT en hp top r);[apply(Yeq s en hp r R D B)|lia].
intros b len x Seg W;apply Old;pose proof(YB0 s hp r b len R Seg);unfold YB in W;lia. }
pose proof(YB0 s hp target _ _ Tr(or_introl(conj eq_refl eq_refl)))as(_&_&End).
assert(Tx:forall o,o+8<=72 ->Yj en tx o=Yj s tx o).
{ intros o Bound;unfold Yj;apply Old;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(O:Yt2 en tx log).
{ apply(YeZm s en tx log hp n top n H Count(N.le_refl _)Owners P(proj1 Grow)N D B).
- intros off r I Slot R b len x Seg W;apply Old;pose proof(YB0 s hp r b len R Seg);unfold YB in W;lia.
- exact Tx.
- intros i o Lt Off;unfold Yj;apply Old.
destruct(Yx5 log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(Lb&Rb).
destruct Off;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(S:YgKe en top tx target).
{ intros off peer I Slot R.
destruct(Owners hp n H Count off I)as(q&OldSlot&Ready&_).
rewrite Tx,OldSlot in Slot by(cbn in I;intuition lia);injection Slot as Eq.
rewrite<-(Ya8 en top top q peer(proj1(Row q Ready))(proj1 R)Eq).
exact(Sep off q I OldSlot Ready). }
assert(Qe:YzJ en top target key).
{ destruct Q as[Q|High];[left|right;exact High].
destruct Q as[Z|(Alloc&Fit&Apart)].
- left;unfold Yd7,Yj;rewrite Old;[exact Z|rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
- right;split;[intros b Ib;destruct(Alloc b Ib);split;[lia|assumption]|split;[lia|exact Apart]]. }
destruct(Ygtc en fin top tx log n target key val ret M P A(proj2 Grow)Low After Before J Cap N(Row target Tr)Qe T K V O S Run)as(Done&Keep).
split.
2:{ intros o Size;change(Yj(Yl t)tx o=Yj s tx o);rewrite Exit;exact(eq_trans(Keep o Size)(Tx o Size)). }
intros endhp last Hp C off I.
assert(Pf:Yo fin endhp)by(change(Yo(Yl fin)endhp);rewrite<-Exit;exact Hp).
assert(Cf:FLOOKUP(globals fin)journal_key=Some(ValWord last))by(rewrite<-(f_equal(@globals 64 F)Exit:globals t=globals fin);exact C).
destruct(Done endhp last Pf Cf off I)as(r&Slot&R&Gap&Hist).
exists r;split;[change(Yj(Yl t)tx off=Word(Yx r));rewrite Exit;exact Slot|].
split;[exact(Yib fin t endhp r Exit R)|].
split;[exact Gap|change(Yk1(Yl t)log(w2n last)endhp r);rewrite Exit;exact Hist].
Qed.
End Qbjq.
Module Qbjr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import alignment.
Import extra.
Import QaB QbUN Qbji Qbjq Qbjo QbTb QbTe QbTa QbUP QeH Qag QU QMU QLX QGl Qr8 Qa7 QaD Qxm Qax0 QkZ QQ QbJ Qac Qb9 QGS Qb08 Qawu QQe QaI QN Qas QzO QEg QazY QDo Qae Qcp.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Theorem Ygte {F}(s t:state 64 F)tx hp log buf r prior addr key n ret:mapped s ->YmL s tx hp log buf r prior ->88<=w2n log ->w2n log+YJ<=w2n tx ->w2n tx+72<=w2n(Yx r) ->FLOOKUP(globals s)journal_key=Some(ValWord n) ->Yt2 s tx log ->YgKe s hp tx r ->Ya s(strlit "outer")(Yx r) ->Ya s(strlit "addr")addr ->YzJ s hp r addr ->Ya s(strlit "key")key ->eval s YDH=Some(ValWord(n2w 1)) ->evaluate(YqD,s)=(Some(panSem.Return ret),t) ->Yt2 t tx log.
Proof.
intros M Dir Low After Before Count Owners Sep T K Query KV Guard Run.
destruct(YaD YAh _ s t ret eq_refl Run)as(u&Sel&Tail).
unfold YAh in Sel;rewrite evaluate_eqn in Sel;cbn[evaluate_body]in Sel;rewrite Guard in Sel;change(evaluate(Ypz,s)=(None,u))in Sel.
destruct(YgJX s u tx hp log buf r prior addr M Dir T K Sel)as(Updates&Loc).
destruct(YecP s u tx hp log buf r prior n addr M Dir Count Low T K Updates Sel)as(en&fin&h&rv&Me&_&Ev&Exit&He&Ae&Span&Je&Ce&CountE&Room&Tab&Key&Val&_&Dom&Byte&Old).
destruct Dir as(_&_&Base&Al&H&Fit&J&Cap& (R&L&_) &O).
destruct(Ygtd s en fin u hp h tx log n r addr hp rv H Low After Before Count ltac:(lia)R Query Owners Sep Me He Ae ltac:(lia)Je Ce CountE Dom Byte Old Tab Key Val Ev Exit)as(Ou&Tx).
destruct(YedF en fin h log n _ rv Me He(proj2 Span)ltac:(pose proof(w2n_lt tx);lia)Je Ce CountE Tab Ev)as(Cf&_).
assert(Cu:FLOOKUP(globals u)journal_key=Some(ValWord(n+n2w 1)%w)).
{ rewrite(f_equal(@globals 64 F)Exit:globals u=globals fin);exact Cf. }
pose proof(YB0 s hp r _ _ R(or_introl(conj eq_refl eq_refl)))as(_&_&Header).
set(P:=fun(b:word 64)(n:N)=>b=log/\n=YJ).
assert(G:Yc1 s hp P[r]).
{ split;[intros q[<-|[]];exact(conj(proj1 R)(YIQ s hp log r R L))|intros q p[<-|[]][<-|[]];congruence]. }
destruct(YgtY s u hp log r prior addr P[]Base Al G ltac:(intros c len[-> ->];lia)R H Fit ltac:(pose proof(w2n_lt hp);lia)J Cap(conj eq_refl eq_refl)Query M T K O Sel)as(top&row&src&Created&_&Ptr&_&Grow&_&_&_&_&_&Ready&Empty&_&_&_&Name&_&Peers).
assert(Stable:forall k,Y5t k ->keeps_key k Ydm Ypz=true ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k(_&Table)Checked;exact(Yar _ _ Table(_,s)(proj1 M)Checked _ _ Sel). }
destruct journal_globals_fixed as(Jf&Cf0).
assert(Su:YgKe u top tx src).
{ intros off peer I Slot Tr.
destruct(Owners hp n H Count off I)as(q&OldSlot&ReadyQ&Gap&_).
rewrite Tx,OldSlot in Slot by(cbn in I;intuition lia);injection Slot as Eq.
destruct(Peers q ReadyQ Gap(Sep off q I OldSlot ReadyQ))as(Qu&_&Apart).
rewrite<-(Ya8 u top top q peer(proj1 Qu)(proj1 Tr)Eq);exact Apart. }
exact(YgKh u t top tx log(n+n2w 1)%w src key ret(YQ _ _ _ _ Sel M)Ptr(proj2 Grow)Low After ltac:(rewrite Created;lia)ltac:(rewrite(Stable _ Jf eq_refl);exact J)ltac:(rewrite(Stable _ Cf0 eq_refl);exact Cap)Cu Ready(or_introl Empty)Name ltac:(unfold Ya;rewrite Loc by discriminate;exact KV)Ou Su Tail).
Qed.
Theorem Ygtf {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kb address builder msg fence first lo items hp outer registry count target ret:mapped s ->Ybw s bs pl rows n bo arr tx floor log kb address builder msg fence first lo items ->YFS s tx floor log kb address lo items hp outer registry count ->88<=w2n log ->w2n log+YJ<=w2n tx ->w2n tx+72<=w2n address ->Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->Ya s(strlit "outer")address ->
(eval s YDH=Some(ValWord(n2w 1)) ->w2n target<=w2n log \/YzJ s hp outer target) ->evaluate(YqD,s)=(Some(panSem.Return ret),t) ->Yt2 t tx log.
Proof.
intros M(prior& (rn&_&_&_&_& (top&old&fresh&warm&Lay) &Owners&Ext&_) &_)
(Count&_&Id&Live&_&_&_&Inner&_&Cover&Choice)Low After Before Addr K Table Query Run.
subst address.
pose proof Live as(_&Slot&_&Al&H&Fit&J&Cap& (Ro&_&Each&_) &_).
pose proof Lay as(P&_).
unfold Yo in H,P;rewrite H in P;injection P as<-.
destruct(Ext hp old fresh warm Lay)as(Gr&Ne).
destruct Choice as[Miss|(r&I&W&Pair)].
- destruct(YeZQ s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm outer Lay(proj2 Slot)Ro)as(InO&Apart).
assert(Sep:YgKe s hp tx outer).
{ intros off peer Io Cell R.
pose proof(Y3M s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm off peer Lay Io Cell R)as Ip.
apply(proj2 Gr outer peer);[apply List.in_or_app;right;exact InO|apply List.in_or_app;right;exact Ip|].
exact(fun E=>Apart off peer Io Cell(eq_sym E)). }
assert(Q:YzJ s hp outer target).
{ destruct(Query Miss)as[Early|Q];[left;exact(YgJa s tx hp log kb outer registry target Live Early)|exact Q]. }
exact(Ygte s t tx hp log kb outer registry target kb count ret M Live Low After Before Count Owners Sep Table Addr Q K Miss Run).
- destruct(Each r I)as(Tr&Earlier&_).
destruct(Cover(Yx r)(ex_intro _ r(conj I(conj eq_refl W))))as(q&Iq&Eq).
assert(Iq':List.In q(items++(old++fresh)++warm))by(apply List.in_or_app;left;exact Iq).
pose proof(Ya8 s hp hp q r(proj1(proj1 Gr q Iq'))(proj1 Tr)Eq)as ->.
assert(Sep:YgKe s hp tx r).
{ intros off peer Io Cell R.
pose proof(Y3M s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm off peer Lay Io Cell R)as Ip.
exact(proj2 Gr r peer Iq' (List.in_or_app _ _ _(or_intror Ip)) (Ne r peer Iq Ip)). }
destruct(YaD YAh _ s t ret eq_refl Run)as(u&Sel&Tail).
unfold YAh in Sel;rewrite evaluate_eqn in Sel;cbn[YDH evaluate_body eval]in Sel;rewrite Pair in Sel.
change(evaluate(Assign Local(strlit "inner")(RField 1(Var Local(strlit "m"))),s)=(None,u))in Sel.
destruct(YcY _ _ _ _ Sel)as(value&E& ->);cbn[eval]in E;rewrite Pair in E.
change(Some(ValWord(Yx r))=Some value)in E;injection E as<-.
set(u:=set_var(strlit "inner")(ValWord(Yx r))s)in*.
assert(T:Ya u(strlit "inner")(Yx r))by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Ku:Ya u(strlit "key")kb)by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K).
assert(Ou:Yt2 u tx log).
{ intros p j Hp C off Io;destruct(Owners p j Hp C off Io)as(peer&Cell&R&Gap&Hist).
exists peer;split;[exact Cell|split;[exact(Yib s u p peer eq_refl R)|split;[exact Gap|]]].
change(Yk1(Yl u)log(w2n j)p peer);exact Hist. }
assert(Su:YgKe u hp tx r).
{ intros off peer Io Cell R;exact(Sep off peer Io Cell(Yib u s hp peer eq_refl R)). }
exact(YgKh u t hp tx log count r kb ret M H Fit Low After(proj1(Inner r I))J Cap Count(Yib s u hp r eq_refl Tr)
(YeKy s u hp r kb eq_refl(YeLF s hp kb r Al Tr Earlier))T Ku Ou Su Tail).
Qed.
End Qbjr.
Module Qbjs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import alignment.
Import extra.
Import QaA QbTS QbTY Qbji Qbgr QbTf QbTe QbTa QU QBg QLu QMU Qr8 QZ QaD Qax0 QkZ QQ Qb9 Qbh QaI QaR QN Qas QEg Qazw Qae.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Lemma decided_refl(a:word 64):bool_decide(a=a)=true. Proof. apply bool_decide_spec;reflexivity. Qed.
Theorem Ygtg {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kb address builder msg fence first lo items hp outer registry count target ret X:Y7 s bs tx msg fence first X ->(forall q,List.In q items ->Yaw X q) ->Yao t bs pl rows n bo arr tx log builder msg fence first ->mapped s ->Ybw s bs pl rows n bo arr tx floor log kb address builder msg fence first lo items ->YFS s tx floor log kb address lo items hp outer registry count ->w2n bs+80<=w2n log ->88<=w2n log ->w2n log+YJ<=w2n tx ->w2n tx+72<=w2n address ->Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->Ya s(strlit "outer")address ->
(eval s YDH=Some(ValWord(n2w 1)) ->w2n target<=w2n log \/YzJ s hp outer target) ->evaluate(YqD,s)=(Some(panSem.Return ret),t) ->exists next,(Yum t bs pl rows n bo arr tx log builder msg fence first next/\Y7 t bs tx msg fence first X/\(forall q,List.In q next ->Yaw X q)) /\
(forall r,List.In r items ->exists q,List.In q next/\Yx q=Yx r) /\
(forall last,FLOOKUP(globals t)journal_key=Some(ValWord last) ->w2n last=w2n count+2 ->exists q,List.In q next/\Yx q=hp).
Proof.
intros RX Away RMt M(prior& (rn&_&_&_&_& (top&old&fresh&warm&Lay) &Owners&Ext&_) &_)
(Count&_&Id&Live&Targets&Ptr&Keys&Inner&_&Cover&Choice)BLog Low After Before Addr K Table Query Run.
subst address.
pose proof Live as(_&Slot&Base&Al&H&Fit&J&Cap& (Ro&_&Each&_) &_).
pose proof Lay as(P&_).
unfold Yo in H,P;rewrite H in P;injection P as<-.
destruct(Ext hp old fresh warm Lay)as(_&Ne).
destruct(YgoN s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm items X Lay Ext RX Away)as(Gr&Bounds).
set(owns:=fun b len=>YS bs pl rows n bo arr tx log builder fence first b len \/X b len).
set(active:=(old++fresh)++warm)in*.
assert(Log:owns log YJ)by(left;left;left;right;right;right;left;right;split;reflexivity).
destruct Choice as[Miss|(r&I&W&Pair)].
- destruct(YeZQ s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm outer Lay(proj2 Slot)Ro)as(InO&Apart).
assert(Q:YzJ s hp outer target).
{ destruct(Query Miss)as[Early|Q];[left;exact(YgJa s tx hp log kb outer registry target Live Early)|exact Q]. }
set(rest:=YSM outer active).
assert(Group:Yc1 s hp owns(outer::(items++rest))).
{ apply(YwW s hp owns(items++active));[|exact Gr].
intros q[<-|I0];apply List.in_or_app;[right;exact InO|].
apply List.in_app_or in I0 as[I0|I0];[left;exact I0|right;exact(proj1(proj1(YrU _ _ _)I0))]. }
assert(Diff:forall q,List.In q(items++rest) ->Yx outer<>Yx q).
{ intros q I0;apply List.in_app_or in I0 as[I0|I0];[exact(not_eq_sym(Ne q outer I0 InO))|exact(not_eq_sym(proj2(proj1(YrU _ _ _)I0)))]. }
destruct(YgtJ s t hp log outer target kb ret owns(items++rest)M H Base Al Fit J Cap Ro Q Table Addr Group Diff Bounds Log K Miss Run)as(stop&row&src&Pt&_&Grow&Id&_&New&_&_&Gt&Unique&Keep&_).
exists(src::items);split;[|split;[intros q Iq;exists q;auto using List.in_cons|intros;exists src;split;[left;reflexivity|exact New]]].
refine(YgoM s t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm stop(src::items)(row::rest)X Lay BLog After Pt _ RMt(fun b len a Part=>Keep b len a(or_introl Part))_ _ _).
+intros b len U;destruct(Bounds b len(or_intror U));lia.
+apply(YwW t stop owns(src::row::(items++rest)));[|exact Gt].
intros q[<-|Iq];[left;reflexivity|right];apply List.in_app_or in Iq as[Iq|[<-|Iq]];[right;apply List.in_or_app;left;exact Iq|left;reflexivity|right;apply List.in_or_app;right;exact Iq].
+intros q Iq;destruct(bool_decide(Yx q=Yx outer))eqn:E.
*apply bool_decide_spec in E;exists row;split;[left;reflexivity|congruence].
*exists q;split;[right;apply YrU;split;[exact Iq|intro Eq;rewrite Eq,decided_refl in E;discriminate]|reflexivity].
+intros q m[<-|Iq]Im;[|exact(Ne q m Iq Im)].
destruct(proj1(proj1 Gr m(List.in_or_app _ _ _(or_intror Im))))as(B&_&Wide&Rep).
pose proof(Ycw s hp _ _ _ _ Rep B Wide(Yx m)88(or_introl(conj eq_refl eq_refl))).
rewrite New;intro E;rewrite E in*;lia.
- destruct(Each r I)as(Tr&Earlier&_).
destruct(Cover(Yx r)(ex_intro _ r(conj I(conj eq_refl W))))as(q&Iq&Eq).
assert(Iq':List.In q(items++active))by(apply List.in_or_app;left;exact Iq).
pose proof(Ya8 s hp hp q r(proj1(proj1 Gr q Iq'))(proj1 Tr)Eq)as ->.
set(rest:=YSM r items).
assert(Group:Yc1 s hp owns(r::(rest++active))).
{ apply(YwW s hp owns(items++active));[|exact Gr].
intros q[<-|I0];[exact Iq'|];apply List.in_or_app.
apply List.in_app_or in I0 as[I0|I0];[left;exact(proj1(proj1(YrU _ _ _)I0))|right;exact I0]. }
assert(Diff:forall q,List.In q(rest++active) ->Yx r<>Yx q).
{ intros q I0;apply List.in_app_or in I0 as[I0|I0];[exact(not_eq_sym(proj2(proj1(YrU _ _ _)I0)))|exact(Ne r q Iq I0)]. }
pose proof(YeLF s hp kb r Al Tr Earlier)as Q.
destruct(YgJG s t hp log r kb ret owns(rest++active)M H Fit J Cap Tr Q Pair K Group Diff Bounds Log Run)as(stop&row&Pt&_&Grow&Id&_&_&Gt&Keep&_).
exists(row::rest);split.
+refine(YgoM s t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm stop(row::rest)active
X Lay BLog After Pt _ RMt(fun b len a Part=>Keep b len a(or_introl Part))Gt _ _).
*intros b len U;destruct(Bounds b len(or_intror U));lia.
*intros m Im;exists m;auto.
*intros a m[<-|Ia]Im;[rewrite Id;exact(Ne r m Iq Im)|exact(Ne a m(proj1(proj1(YrU _ _ _)Ia))Im)].
+split.
*intros a Ia;destruct(bool_decide(Yx a=Yx r))eqn:E.
-- apply bool_decide_spec in E;exists row;split;[left;reflexivity|congruence].
-- exists a;split;[right;apply YrU;split;[exact Ia|intro Ea;rewrite Ea,decided_refl in E;discriminate]|reflexivity].
*intros last C Two.
pose proof(YgJT s t log hp r kb ret M H Fit J Cap Tr Pair K ltac:(exact(proj1(proj2(proj2(Each r I)))))Run)as Updates.
destruct(Yecq s t tx hp log kb outer registry count r kb ret M Live I Targets Ptr Keys Inner
Count Low ltac:(lia)(or_intror After)Pair K Q Updates Run)as(Ct&Room&_).
unfold journal_key in C;rewrite Ct in C;injection C as<-.
rewrite Yq in Two by(change(dimword 64)with 18446744073709551616;unfold YbH in Room;lia);lia.
Qed.
End Qbjs.
Module Qbjt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qjp QhH Qbjj Qbjp Qbji Qbjr Qbjs QbMh Qwc QbTa QbNG Qar QU Qr8 Qt6 QaD QQ QaR Qas QEg.
Open Scope N_scope.
Theorem Ygth {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret hp outer registry count ws item:let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
YbG s ws item kb bs pl rows n bo arr tx log builder msg fence first ->Ycf s ws bs ->YgC bs pl bo tx log msg fence items item ->mapped s ->G s ->YFS s tx prior log kb address lo items hp outer registry count ->w2n bs+80<=w2n log ->88<=w2n log ->w2n log+YJ<=w2n tx ->w2n tx+72<=w2n address ->w2n kb+128<=w2n log ->lo<=w2n hp ->Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->Ya s(strlit "outer")address ->
(eval s YDH=Some(ValWord(n2w 1)) ->w2n target<=w2n log \/YzJ s hp outer target) ->evaluate(YqD,s)=(Some(panSem.Return ret),t) ->G t ->Ybw s bs pl rows n bo arr tx prior log kb address builder msg fence first lo items ->G t/\exists next,Ybw t bs pl rows n bo arr tx prior log kb address builder msg fence first lo next/\
Ycf t ws bs/\YbG t ws item kb bs pl rows n bo arr tx log builder msg fence first/\
YgC bs pl bo tx log msg fence next item.
Proof.
intros G builder Cache Placed Gap M Gs State Before L After Older Buf Hp Addr K Table Query Run Gt Rows.
pose proof(Yj0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head t Gt)as RM.
destruct(YgtK s t bs pl rows n bo arr tx prior log kb address builder msg fence first lo items hp outer registry count target ret ws item Cache Placed Gap RM
M Rows State Before L After Older Addr K Table Query Run)as(next& (Ext&Saved) &Old&New).
pose proof(Ygtf s t bs pl rows n bo arr tx prior log kb address builder msg fence first lo items hp outer registry count target ret
M Rows State L After Older Addr K Table Query Run)as Owners.
destruct(Ygtb s t bs tx prior log kb address lo items hp outer registry count msg fence first _ target ret M(proj1(proj1 Gs))State L After Older Buf Hp Addr K Table Query Run)as(last&sources&C&Cap&Dir&Targets&Low&Change).
split;[exact Gt|exists next;split;[|exact Saved];exists sources;split;[exists last|exact Low]].
refine(conj C(conj Cap(conj Dir(conj Targets(conj RM(conj Owners(conj Ext _))))))).
destruct State as(_&_&_&_&_&_&_&_&_&Cover&_).
assert(Kept:forall p,Yf8 registry p ->exists q,List.In q next/\Yx q=p).
{ intros p R;destruct(Cover p R)as(r&I& <-);exact(Old r I). }
destruct Change as[(_& ->)|(Two&fresh&A&_& ->)];[exact Kept|].
intros p(src& [<-|I] &Id&Width).
- rewrite<-Id,A;exact(New last C Two).
- exact(Kept p(ex_intro _ src(conj I(conj Id Width)))).
Qed.
Theorem Ygti {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret hp outer registry count X:let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
Y7 s bs tx msg fence first X ->(forall q,List.In q items ->Yaw X q) ->mapped s ->G s ->YFS s tx prior log kb address lo items hp outer registry count ->w2n bs+80<=w2n log ->88<=w2n log ->w2n log+YJ<=w2n tx ->w2n tx+72<=w2n address ->w2n kb+128<=w2n log ->lo<=w2n hp ->Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->Ya s(strlit "outer")address ->
(eval s YDH=Some(ValWord(n2w 1)) ->w2n target<=w2n log \/YzJ s hp outer target) ->evaluate(YqD,s)=(Some(panSem.Return ret),t) ->G t ->Ybw s bs pl rows n bo arr tx prior log kb address builder msg fence first lo items ->Y7 t bs tx msg fence first X/\exists next,Ybw t bs pl rows n bo arr tx prior log kb address builder msg fence first lo next/\
(forall q,List.In q next ->Yaw X q).
Proof.
intros G builder RX Sep M Gs State Before L After Older Buf Hp Addr K Table Query Run Gt Rows.
pose proof(Yj0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head t Gt)as RM.
destruct(Ygtg s t bs pl rows n bo arr tx prior log kb address builder msg fence first lo items hp outer registry count target ret X RX Sep RM
M Rows State Before L After Older Addr K Table Query Run)as(next& (Ext&RT&Saved) &Old&New).
pose proof(Ygtf s t bs pl rows n bo arr tx prior log kb address builder msg fence first lo items hp outer registry count target ret
M Rows State L After Older Addr K Table Query Run)as Owners.
destruct(Ygtb s t bs tx prior log kb address lo items hp outer registry count msg fence first _ target ret M(proj1(proj1 Gs))State L After Older Buf Hp Addr K Table Query Run)as(last&sources&C&Cap&Dir&Targets&Low&Change).
split;[exact RT|exists next;split;[|exact Saved];exists sources;split;[exists last|exact Low]].
refine(conj C(conj Cap(conj Dir(conj Targets(conj RM(conj Owners(conj Ext _))))))).
destruct State as(_&_&_&_&_&_&_&_&_&Cover&_).
assert(Kept:forall p,Yf8 registry p ->exists q,List.In q next/\Yx q=p).
{ intros p R;destruct(Cover p R)as(r&I& <-);exact(Old r I). }
destruct Change as[(_& ->)|(Two&fresh&A&_& ->)];[exact Kept|].
intros p(src& [<-|I] &Id&Width).
- rewrite<-Id,A;exact(New last C Two).
- exact(Kept p(ex_intro _ src(conj I(conj Id Width)))).
Qed.
End Qbjt.
Module Qbju.
Import Qcz QdD.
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
Import QGo Qjp QbjX QhH Qbji Qbjt Qxl Qwc Qb6 Qqz QbUM QbZf QbhB QbUV QbTa QDN QbNG Qar QY QT QU Qan Qr8 Qm5 QaD QQ Qs4 Qn5 Qai QJ Qb8 QeI Qb9 QaR QN Qas QG QEg QaQ Qae Qbq QaW QdX.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Theorem Ygtj {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop prior kb address lo items hp outer registry count target ret:let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->G s ->Ybw s bs pl rows n bo arr tx prior log kb address builder msg fence first lo items ->YFS s tx prior log kb address lo items hp outer registry count ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->w2n msg+176<=lo ->YcL bs target ->Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->Ya s(strlit "outer")address ->evaluate(YqD,s)=(Some(panSem.Return ret),t) ->G t/\ (w2n target<=w2n log \/YzJ s hp outer target).
Proof.
intros builder G M Gs Rows Selected PL Before After O BA Low Above[Early|Hi]A K T Update.
- split;[|left;lia].
exact(YgKd head s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop prior kb address lo items hp outer registry count target ret
M Gs Rows Selected PL Before After O BA Low Above ltac:(lia)A K T Update).
- pose proof Rows as(_& (_&_&_&_&_& (top&old&fresh&warm&Lay) &_) &_).
pose proof Selected as(_&_&_& (_&Slot&_&_&Ptr&_&_&_& (Ro&_) &_) &_).
pose proof(proj1 Lay)as H;unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-.
set(active:=(old++fresh)++warm).
pose proof Lay as(_&_&_&_&_&_&_&_&_&_&_&Tx&_&Group&_).
assert(SizeOuter:Yau outer=20).
{ destruct(Ybn _ _ _ _(Build_record_table 32 20 24 8)Tx ltac:(cbn[tx_rows List.In];tauto))as(pre&q&post&E&Bind&Size&_).
assert(Iq:List.In q active)by(apply in_or_app;left;apply in_or_app;right;rewrite E;apply in_elt).
assert(Same:Yx outer=Yx q)by(pose proof(proj2 Slot)as So;pose proof(proj2 Bind)as Sq;change(Yj s tx 32=Word(Yx q))in Sq;congruence).
rewrite(Ya8 s hp hp outer q(proj1 Ro)(proj1(proj1 Group q Iq))Same);exact Size. }
split.
+refine(Ygt2 head s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop prior kb address lo items hp outer registry count target ret
M Gs Rows Selected PL Before After O BA Low Above _ A K T Update).
left;rewrite SizeOuter;exact Hi.
+right;right;rewrite SizeOuter;exact Hi.
Qed.
Theorem Ygtk input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v ws item:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let R:=fun s rows'=>Ybw s bs pl rows n bo arr tx prior log kb address builder msg fence first lo rows' in
mapped start ->reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys(Yi guestFn_set_storage)y ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->G y ->R y L ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->YbZ y bs tx ->YcL bs target ->Ya y(strlit "addr")target ->Ya y(strlit "key")kb ->Yba start ws ->Ycf y ws bs ->YbG y ws item kb bs pl rows n bo arr tx log builder msg fence first ->YgC bs pl bo tx log msg fence L item ->w2n kb+128<=w2n pl ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->evaluate(Yi guestFn_set_storage,y)=(Some(panSem.Return v),z) ->lower<=clock z ->G z/\exists next,R z next/\Ycf z ws bs/\
YbG z ws item kb bs pl rows n bo arr tx log builder msg fence first/\YgC bs pl bo tx log msg fence next item.
Proof.
intros D start G builder R Map Sys Path U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy Position Addr Arg Work Placed Cache Sep Kpl Older Above Packet Body Bound.
assert(Keys:account_key_phase true y tx target/\YeW y bs target).
{ destruct Position as[Early|Hi].
- exact(YgVw y bs pl rows n bo arr tx log builder msg fence first target(Yqh y bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gy)))
(proj2(proj1(proj2 Gy)))Iy Early).
- split;left;[exact(conj(proj1 Iy)Hi)|exact(conj(proj2 Iy)Hi)]. }
destruct Keys as(Phase&Block).
destruct(YgKp input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v ws item
D Map Sys Path U P Gy Wy PL Before After ltac:(lia)BA ltac:(lia)Sponge Nib OriginHead Phase Block Addr Arg Work Placed Cache Body Bound)as(en&fin&hp&outer&registry&count&_&Pe&Ce&Me&Ge&We&A&K&T&Selected&Update&Frame).
destruct(Ygtj head en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop prior kb address lo L hp outer registry count target v
Me Ge We Selected PL Before After O BA Low Above Position A K T Update)as(Gf&Query).
assert(Floor:lo<=w2n hp).
{ pose proof(proj1(proj1 Ge))as(top&_&_&_&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
pose proof Selected as(_&_&_& (_&_&_&_&He&_) &_).
unfold Yo in H,He;rewrite He in H;injection H as<-.
specialize(Bounds packet(w2n stop-w2n packet)(or_intror(conj eq_refl eq_refl)));lia. }
destruct(Ygth head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v hp outer registry count ws item
Ce Pe Sep Me Ge Selected Before ltac:(lia)After Older ltac:(lia)Floor A K T(fun _=>Query)Update Gf We)as(_&next&Wf&Pf&Cf&Gap).
split;[exact(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop fin z Frame Gf)|].
exists next;split.
2:{ split;[exact(Yoi fin z ws bs Frame Pf)|].
split;[exact(YcK fin z ws item kb bs pl rows n bo arr tx log builder msg fence first Frame Cf)|exact Gap]. }
exact(YcN fin z bs pl rows n bo arr tx prior log kb address builder msg fence first lo next Before After Frame Wf).
Qed.
Theorem Ygtl input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let R:=fun s rows'=>Ybw s bs pl rows n bo arr tx prior log kb address builder msg fence first lo rows' in
mapped start ->reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys(Yi guestFn_set_storage)y ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->G y ->R y L ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->YbZ y bs tx ->YcL bs target ->Ya y(strlit "addr")target ->Ya y(strlit "key")kb ->Y7 y bs tx msg fence first X ->(forall q,List.In q L ->Yaw X q) ->w2n kb+128<=w2n pl ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->evaluate(Yi guestFn_set_storage,y)=(Some(panSem.Return v),z) ->lower<=clock z ->Y7 z bs tx msg fence first X/\exists next,R z next/\(forall q,List.In q next ->Yaw X q).
Proof.
intros D start G builder R Map Sys Path U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy Position Addr Arg RY Sep Kpl Older Above Packet Body Bound.
assert(Keys:account_key_phase true y tx target/\YeW y bs target).
{ destruct Position as[Early|Hi].
- exact(YgVw y bs pl rows n bo arr tx log builder msg fence first target(Yqh y bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gy)))
(proj2(proj1(proj2 Gy)))Iy Early).
- split;left;[exact(conj(proj1 Iy)Hi)|exact(conj(proj2 Iy)Hi)]. }
destruct Keys as(Phase&Block).
destruct(Ygp2 input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v
D Map Sys Path U P Gy Wy PL Before After ltac:(lia)BA ltac:(lia)Sponge Nib OriginHead Phase Block Addr Arg Body Bound)as(en&fin&hp&outer&registry&count&_&Save&Me&Ge&We&A&K&T&Selected&Update&Frame).
destruct(Ygtj head en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop prior kb address lo L hp outer registry count target v
Me Ge We Selected PL Before After O BA Low Above Position A K T Update)as(Gf&Query).
assert(Floor:lo<=w2n hp).
{ pose proof(proj1(proj1 Ge))as(top&_&_&_&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
pose proof Selected as(_&_&_& (_&_&_&_&He&_) &_).
unfold Yo in H,He;rewrite He in H;injection H as<-.
specialize(Bounds packet(w2n stop-w2n packet)(or_intror(conj eq_refl eq_refl)));lia. }
destruct(Ygti head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v hp outer registry count X(Save X RY)Sep Me Ge Selected Before ltac:(lia)After Older ltac:(lia)Floor A K T(fun _=>Query)Update Gf We)as(RF&next&Wf&Apart).
split;[exact(Ya4 fin z bs tx msg fence first Frame X RF)|].
exists next;split;[|exact Apart].
exact(YcN fin z bs pl rows n bo arr tx prior log kb address builder msg fence first lo next Before After Frame Wf).
Qed.
End Qbju.
Module Qbjv.
Import Qb9H Qcz QdD.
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
Import QbUB QGo Q0x Qjp QbMi QhH QbZ8 QOZ QbMh Qxl Qwc QbT1 Q9Q Qbgv Qbja Qqz QbN6 QbNb QbZM QbTt QbUE QbTu QbTx QDN QbNG QbND Qty QbMe QbUe Qar QY QT Quw Qcc Qvl Qan Qr8 Qap Qh2 Qm5 QaD QAK QdE QQ Qa6 Qab Qai Qao QJ Qb8 QeI Qb9 Qaa QaI QN SiteTracker QG Qaz Qbv Qae QdX Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Local Abbreviation opcode:=(Yi guestFn_op_sstore).
Local Abbreviation original:=(Yi guestFn_get_storage_original).
Lemma Ygtm {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first target:Yao s bs pl rows n bo arr tx log builder msg fence first ->YbZ s bs tx ->YcL bs target ->Ygz s bs target.
Proof.
intros R Reads Pos.
pose proof R as(hp&_&_&_&H&Al&_).
destruct(YfxX s bs target hp H Al(YgVT s bs pl rows n bo arr tx log builder msg fence first target R(proj2 Reads)Pos))as(tab&Slot&h&r&Ph&Addr&Row&K).
destruct(proj2 Reads)as(h0&r0&P0&Slot0&Row0&Size).
assert(r=r0)by(apply(Ya8 s h h0 r r0(proj1 Row)(proj1 Row0));pose proof(proj2 Slot);pose proof(proj2 Slot0);congruence).
subst tab r0;exists h,r;auto 7.
Qed.
Theorem Ygtn input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target r site0 x0 args0:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s L=>Ybw s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yi guestFn_op_sstore)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->Yba start ws ->Ydc h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yak bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(Yi guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->Yrg ev cm kb ->Yj h ev 112=Word cm ->Yj h cm 32=Word target ->Ygz h bs target ->YbG h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->YgC bs pl bo tx log msg fence items cache ->YcL bs target ->Yf9 h tx ->w2n pl+64<=w2n ws ->Ycf h ws bs ->Yks pl bs msg cache ->G h ->R h items ->YbZ h bs tx ->evaluate(opcode,h)=(r,t) ->lower<=clock t ->lreach opcode h site0 x0 ->YN site0(strlit "set_storage")args0 ->G x0/\R x0 items/\YbZ x0 bs tx/\
Ycf x0 ws bs/\exists next,YbG x0 ws next kb bs pl rows n bo arr tx log builder msg fence first/\
YgC bs pl bo tx log msg fence items next/\Yks pl bs msg next/\(forall base,Yo h base ->cache_carry base cache next).
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Position Marks PW Ph Loc Gh Rh Ih Run Time At0 Here0.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys Hit))as M.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(C:=fun u:state 64 HostMemory=>Ycf u ws bs/\exists next,YbG u ws next kb bs pl rows n bo arr tx log builder msg fence first/\
YgC bs pl bo tx log msg fence items next/\Yks pl bs msg next/\(forall base,Yo h base ->cache_carry base cache next)).
set(Inv:=fun u=>G u/\R u items/\YbZ u bs tx/\C u).
assert(LimBs:w2n bs<=scratchStart).
{ pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
change(w2n Yz)with scratchStart in Lim;lia. }
refine(YgL5 h t ev Inv r lower site0 x0 args0 M Ev Fr _ _ _(conj Gh(conj Rh(conj Ih(conj Ph(ex_intro _ cache(conj Cache(conj Sep(conj Loc(fun _ _ _ Clear _=>Clear)))))))))Run Time At0 Here0).
- intros x y Eq(Gx&Rx&Ix&Px&row&Cx&Sx).
exact(conj(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx)
(conj(YcN x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Rx)
(conj(YdO x y bs tx Eq Ix)
(conj(Yoi x y ws bs Eq Px) (ex_intro _ row(conj(YcK x y ws row kb bs pl rows n bo arr tx log builder msg fence first Eq Cx)Sx)))))).
- intros x y Mx Op(Gx&Rx&Ix&Px&row&Cx&Sx).
split;[exact(YNB head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Op Gx)|].
split;[exact(Yyr x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Op Rx)|].
destruct Op as(Gl&Dm&B&W).
split.
2:{ split.
- apply(Yhe x y ws bs row kb pl rows n bo arr tx log builder msg fence first Cx Px);intros;apply W;lia.
- exists row;split;[|exact Sx].
refine(YxV ws row kb bs pl rows n bo arr tx log builder msg fence first x y _ _ Dm B W Cx);intros;now rewrite Gl. }
exact(YgKO x y bs pl rows n bo arr tx log builder msg fence first kb(Yj0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head x Gx)Ix ltac:(lia)Order Gl Dm B(or_introl W)).
- intros site f args x p ls rt v z Split At Here(Gx&Rx&Ix&Px&row&Cx&Sx)En Body Bound.
assert(Keep:(G z/\ R z items) /\(YbZ x bs tx ->YbZ z bs tx) ->C z ->Inv z)by(intros((A&B) &F)Cz;exact(conj A(conj B(conj(F Ix)Cz)))).
destruct Split as[Allowed|[->|[->| ->]]].
+ {
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yz)with scratchStart in Lim;lia).
pose proof(eq_trans(proj2(YpI _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YDd At))Ev)as Ex.
destruct(YIl h x z ev kb bs site f args p ls rt v M Kb Fit ltac:(pose proof(w2n_lt log);lia)At Here Allowed En Body Ex(All site x At))as(Gl&Eff).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
destruct(YfyN head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z
prior kbuf address lo items kb Mx Gx Rx KeyHead K88 Kpl Order PL Gap After O BA Low Gl Dom Byte)as(Gz&Rz&_&CacheZ).
- destruct Eff as[S|W];[left|now right].
intros ptr H;apply S;intro Bad;pose proof(Yur ev ptr Fr Bad);lia.
- split;[exact Gz|split;[exact Rz|split]].
2:{ split;[|exists row;exact(conj(CacheZ ws row Cx)Sx)].
apply(Yhe x z ws bs row kb pl rows n bo arr tx log builder msg fence first Cx Px).
intros a0 L0 H0;destruct Eff as[S|[W|W]].
- apply S;intro Bad;pose proof(Yur ev a0 Fr Bad);lia.
- apply W;right;lia.
- apply W;left;destruct Order;lia. }
refine(YgKO x z bs pl rows n bo arr tx log builder msg fence first kb(Yj0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head x Gx)Ix ltac:(lia)Order Gl Dom Byte _).
destruct Eff as[S|W];[left|now right].
intros ptr H;apply S;intro Bad;pose proof(Yur ev ptr Fr Bad);lia. }
+destruct(proj2(YgK8 head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))Order PL Gap After O BA Low All Gh Rh Cache)x site args p ls rt v z At Here En Body)as(Post&Iwarm&c&d&_& (fl&Car) &L).
apply(Keep(conj Post Iwarm)).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
pose proof(eq_trans(proj2(YpI _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YDd At))Ev)as Ex.
pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)En Yv7)as ->.
set(e:=set_locals ls(dec_clock x))in*.
destruct(Yfyc head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
ev fl c d prior kbuf address lo items v Mx Fr Ex(All site x At) (Yiv x e fl ev c d eq_refl Car)L
Order PL Gap After O BA Low(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x e eq_refl Gx)
(YcN x e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)Body)as(Wz&_&_&_&Cz).
split.
*apply(Yhe x z ws bs row kb pl rows n bo arr tx log builder msg fence first Cx Px).
intros;apply Wz;lia||assumption.
*exists row;split;[|exact Sx].
exact(Cz ws row kb(YcK x e ws row kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)).
+apply Keep.
*exact(YgoX input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep OriginHead KeyHead(YAL pl bs msg cache ltac:(lia)ltac:(pose proof(proj1 Links)as(gp&_&_&_&_&_&gtop&gbt&gtf&gfm&gmf&gfh&_);lia)Loc)Gh Rh At Here En Body Bound).
*exact(Ygt8 input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep PW Ph Loc Gh Rh At Here En Body Bound).
+pose proof(Ygtm x bs pl rows n bo arr tx log builder msg fence first target(Yj0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head x Gx)Ix Position)as Kx.
apply Keep.
2:{ exact(Ygt9 input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep PW Ph Loc Kx Gh Rh At Here En Body Bound). }
destruct(YgVU input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell(YgVT h bs pl rows n bo arr tx log builder msg fence first target(proj1 Links) (proj2 Ih)Position)Cache Sep PW Ph Loc Position Gh Rh At Here En Body Bound Ix Marks)as(Post&CurIx&_);exact(conj Post(fun _=>CurIx)).
Qed.
End Qbjv.
Module Qbjw.
Import Qb9H Qcz QdD.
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
Import QbUF QbgV QGo Qjp QbMi QhH Qbju QbZ8 Qbjv QOZ Qxl Qwc Q9Q Qbgv Qbgw Qb6 Qqz QbhE QbN6 QbNb QbTq QbZM QbTr QbTt QbUE QbTu QbZN QbTx QbUa QDN QbNG QbND Qbgb Qty QiA Qar QY QT Quw Qcc Qvl Qan Qr8 Qap Qh2 Qm5 QaD QaU QAK QdE QQ Qa6 Qab Qai QJ Qb8 QeI Qac Qaa Qm3 QaR QN Qas SiteTracker QG Qaz Qbv QdX Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Local Abbreviation opcode:=(Yi guestFn_op_sstore).
Local Abbreviation original:=(Yi guestFn_get_storage_original).
Theorem Ygto input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior address lo items ev kb a b ws cache cm target r X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s L=>Ybw s bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo L in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yi guestFn_op_sstore)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->Yba start ws ->Ydc h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yak bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(Yi guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->Yrg ev cm kb ->Yj h ev 112=Word cm ->Yj h cm 32=Word target ->Ygz h bs target ->YbG h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->YgC bs pl bo tx log msg fence items cache ->YcL bs target ->Yf9 h tx ->w2n log+YJ<=w2n bo ->w2n log+YJ<=floor ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->w2n pl+64<=w2n ws ->Ycf h ws bs ->Yks pl bs msg cache ->G h ->R h items ->YbZ h bs tx ->evaluate(opcode,h)=(r,t) ->Yaf r ->lower<=clock t ->Y7 h bs tx msg fence first X ->(forall q,List.In q items ->Yaw X q) ->G t/\Y7 t bs tx msg fence first X/\exists L,R t L/\(forall q,List.In q L ->Yaw X q).
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Position Marks LB LF Older Above Packet PW Ph Loc Gh Rh Ih Run Good Time RH Away0.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys Hit))as M.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(RO:=fun u:state 64 HostMemory.HostMemory=>Y7 u bs tx msg fence first X).
set(Inv:=fun u=>G u/\RO u/\exists L,R u L/\(forall q,List.In q L ->Yaw X q)).
refine(YgKT h t ev Inv r lower M Ev Fr _ _(conj Gh(conj RH(ex_intro _ items(conj Rh Away0))))Run Good Time).
- intros x y Mx Op(Gx&RX&L&Rx&Ax).
split;[exact(YNB head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Op Gx)|].
split;[|exists L;exact(conj(Yyr x y bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo L Before After Op Rx)Ax)].
destruct Op as(Gl&Dm&B&W).
refine(Yi0 x y bs tx msg fence first X RX Dm B _ W);intros;now rewrite Gl.
- intros site f args x p ls rt v z In At Here(Gx&RX&L&Rx&Ax)En Body Bound.
assert(Keep:(G z/\ R z items) /\(YbZ x bs tx ->YbZ z bs tx) ->Yb8 x z bs tx msg fence first ->Inv z)by(intros((A&B) &_)Cz;exact(conj A(conj(Cz X RX)(ex_intro _ items(conj B Away0))))).
cbn[YVT List.map List.In]in In.
assert(Split:prefix_call f=true \/f=strlit "warm_storage_key" \/f=strlit "get_storage_original" \/f=strlit "get_storage" \/f=strlit "set_storage").
{ destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];[left;reflexivity|left;reflexivity| | | | ];right;auto. }
destruct Split as[Allowed|[->|[->|[->| ->]]]].
+ {
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yz)with scratchStart in Lim;lia).
pose proof(eq_trans(proj2(YpI _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YDd At))Ev)as Ex.
destruct(YIl h x z ev kb bs site f args p ls rt v M Kb Fit ltac:(pose proof(w2n_lt log);lia)At Here Allowed En Body Ex(All site x At))as(Gl&Eff).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
destruct(YfyN head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z
prior(n2w 0)address lo L kb Mx Gx Rx KeyHead K88 Kpl Order PL Gap After O BA Low Gl Dom Byte)as(Gz&Rz&_&CacheZ).
- destruct Eff as[S|W];[left|now right].
intros ptr H;apply S;intro Bad;pose proof(Yur ev ptr Fr Bad);lia.
- split;[exact Gz|split;[|exists L;exact(conj Rz Ax)]].
pose proof Rx as(_& (_&_&_&_&_&RM&_) &_).
refine(YJp x z kb bs pl rows n bo arr tx log builder msg fence first RM K88 ltac:(lia)Order Gl Dom Byte _ X RX).
intros ptr H Buf Block;destruct Eff as[S|[W|W]];[apply S;intro Bad;pose proof(Yur ev ptr Fr Bad);lia|exact(W ptr Buf)|exact(W ptr Block)]. }
+destruct(proj2(YgK8 head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior(n2w 0)address lo items ev kb a b ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))Order PL Gap After O BA Low All Gh Rh Cache)x site args p ls rt v z At Here En Body)as(Post&Iwarm&c&d&_& (fl&Car) &ML).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
pose proof(eq_trans(proj2(YpI _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YDd At))Ev)as Ex.
pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)En Yv7)as ->.
set(e:=set_locals ls(dec_clock x))in*.
destruct(Yfyc head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
ev fl c d prior(n2w 0)address lo L v Mx Fr Ex(All site x At) (Yiv x e fl ev c d eq_refl Car)ML
Order PL Gap After O BA Low(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x e eq_refl Gx)
(YcN x e bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo L Before After eq_refl Rx)Body)as(Wz&Gz&Rz&_&Cz).
split;[exact Gz|split;[|exists L;exact(conj Rz Ax)]].
exact(YgnQ head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
ev fl c d prior(n2w 0)address lo L v ltac:(lia)Mx Fr Ex(All site x At) (Yiv x e fl ev c d eq_refl Car)ML
Order PL Gap After O BA Low(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x e eq_refl Gx)
(YcN x e bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo L Before After eq_refl Rx)Body X(Ya4 x e bs tx msg fence first eq_refl X RX)).
+apply Keep.
*exact(YgoX input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior(n2w 0)address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep OriginHead KeyHead(YAL pl bs msg cache ltac:(lia)ltac:(pose proof(proj1 Links)as(gp&_&_&_&_&_&gtop&gbt&gtf&gfm&gmf&gfh&_);lia)Loc)Gh Rh At Here En Body Bound).
*exact(proj2(YgoY input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior(n2w 0)address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Gh Rh At Here En Body Bound)).
+assert(Ix:YbZ x bs tx).
{ destruct(YMd h x site args At Here)as(_&u&op&ol&ort&value&end0&Visit&Called&Enter&Read&Resume).
assert(Close:Yl x=Yl end0)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock end0).
{ pose proof(evaluate_clock _ _ _ _ Body)as Le;change(clock z<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eq:clock x=clock end0)by(rewrite Resume;reflexivity);lia. }
destruct(YgKU head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior(n2w 0)address lo items ev kb a b ws cache YoR u read_args M Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Cache Gh Rh Ih Visit Called)as(_&_&Iu).
apply(YdO end0 x bs tx Close).
exact(proj2(YgoX input ctxt s0 k lower sys head h u end0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior(n2w 0)address lo items ev kb a b ws cache cm target YoR read_args op ol ort value
D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep OriginHead KeyHead(YAL pl bs msg cache ltac:(lia)ltac:(pose proof(proj1 Links)as(gp&_&_&_&_&_&gtop&gbt&gtf&gfm&gmf&gfh&_);lia)Loc)Gh Rh Visit Called Enter Read Tz)Iu). }
apply Keep.
2:{ exact(proj2(Ygp8 input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior(n2w 0)address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell(YgVT h bs pl rows n bo arr tx log builder msg fence first target(proj1 Links) (proj2 Ih)Position)Cache Sep PW Ph Loc Position Gh Rh At Here En Body Bound Ix)). }
destruct(YgVU input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior(n2w 0)address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell(YgVT h bs pl rows n bo arr tx log builder msg fence first target(proj1 Links) (proj2 Ih)Position)Cache Sep PW Ph Loc Position Gh Rh At Here En Body Bound Ix Marks)as(Post&CurIx&_);exact(conj Post(fun _=>CurIx)).
+pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yz)with scratchStart in Lim;lia).
destruct(YSr h x ev cm target kb site args p ls rt M Fr Ev Kb Fit Safe Ptr Cell At Here En)as(-> &Addr&KeyArg).
set(y:=set_locals ls(dec_clock x))in*.
destruct(Ygtn input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior(n2w 0)address lo items ev kb a b ws cache cm target r site x args D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Position Marks PW Ph Loc Gh Rh Ih Run Time At Here)as(_&R0&Ix&P0&q&C0&S0&Loc0).
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Site.
pose proof(YcN x y bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo items Before After eq_refl R0)as Ry.
destruct(Ygtk input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v ws q
D Map Sys(Yn _ _ _ _ _ _ Hit Site)U P(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y eq_refl Gx)
(YDf y bs pl rows n bo arr tx prior log(n2w 0)kb address builder msg fence first lo items ltac:(lia)Ry)PL Before After LB BA LF Sponge Nib OriginHead(YdO x y bs tx eq_refl Ix)Position Addr KeyArg Work(Yoi x y ws bs eq_refl P0) (YcK x y ws q kb bs pl rows n bo arr tx log builder msg fence first eq_refl C0)S0 Kpl Older Above Packet Body Bound)as(Gz&_).
destruct(Ygtl input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v X
D Map Sys(Yn _ _ _ _ _ _ Hit Site)U P(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y eq_refl Gx)
(YDf y bs pl rows n bo arr tx prior log(n2w 0)kb address builder msg fence first lo items ltac:(lia)Ry)PL Before After LB BA LF Sponge Nib OriginHead(YdO x y bs tx eq_refl Ix)Position Addr KeyArg(Ya4 x y bs tx msg fence first eq_refl X RX)Away0 Kpl Older Above Packet Body Bound)as(RZ&next&Wz&SepZ).
split;[exact Gz|split;[exact RZ|exists next;split;[|exact SepZ]]].
refine(YDf z bs pl rows n bo arr tx prior log kb(n2w 0)address builder msg fence first lo next _ Wz).
change(w2n(n2w 0:word 64))with 0;lia.
Qed.
End Qbjw.
Module Qbjx.
Import Qb9H QlU Qcz QdD.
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
Import QbUF QGo Qjp QIx QhH QbZO Qbjw QbZ8 Qbjv QbZP QB3 QbMh Qxl QbTI QbZ5 Qwc Qb6 Qqz QbMY QbZU QbZf QbNb QbTq QbTh QbTr QbZ0 QbZN QbTx QbUa QbTa QbTy QbNK QbZi QbZj QDN QbNG QbEk Qty QbTJ QiA Qar QY QT Qag QUe Qfa FirstDirectRows QRq Qvl QayV QayU Qan Qr8 QaJ Qap Qwo Qh2 Qm5 QaD Qaww QdE QQ Qs4 Qn5 Qxn Q5I Qab Qai Qce Qaf Qc2 QJ QaV Qb8 QeI Qac Qah Qaa Q8D QaR QN Qas SiteTracker Qdv QG Qaz Qbv Qae QdX Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Theorem Ygtp input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target X items ws cache watch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys YA s ->lower<=clock(snd(evaluate(main,sys))) ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->Yf9 s tx ->YbZ s bs tx ->YH ev ->w2n rec+104<=w2n ev ->YhG s ev rec ->Ydc s bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals s)Yef=Some(ValWord kb) ->Yrg ev cm kb ->Yj s ev 112=Word cm ->Yj s cm 32=Word target ->YcL bs target ->Yba start ws ->w2n pl+64<=w2n ws ->Ycf s ws bs ->Yks pl bs msg cache ->YbG s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->YgC bs pl bo tx log msg fence items cache ->Ybw s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ->G s ->eval s Yaq=Some(ValWord(n2w 85)) ->evaluate(YA,s)=(None,t) ->Y7 s bs tx msg fence first X ->(forall q,List.In q items ->Yaw X q) ->YKB ev watch ->scratchStart<=w2n watch ->w2n rec<=w2n watch ->Ya5 t ev rec/\Y7 t bs tx msg fence first X/\
exists L,Ybw t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L/\
(forall q,List.In q L ->Yaw X q).
Proof.
intros D start main builder G M Base Sys Path Time U P Sponge Nib OriginHead Kpl PL KeyGap After O BA LowFloor Older Above Packet Marks Reads Fr Gap Live R K0 Safe Ptr Cell Position Work PW Placed Loc Prefix Sep Rows Gs Fetch Run RX Away0 Off High Level.
pose proof(Yn _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp&_&_&_&Hp&_&Top&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(Yfw input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(YHj input ctxt s0 k sys D Sys)as(bs0&Bs0&All).
destruct(All _ _ Path)as(Bs' &_);rewrite Bs in Bs';injection Bs' as<-.
assert(Fresh:reached QG.entry_call start Qc2.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite YFk;constructor]. }
destruct(YG2 start sys Qc2.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)as(kb0&Low&_&Init&Ksys&_).
destruct evm_startup_checks as(_&_&Stable&_).
destruct fresh_checks as(_&_&Keep).
assert(Key:FLOOKUP(globals s)Yef=Some(ValWord kb0)).
{ rewrite(proj2(Yal _ _ Stable _ _ _ _(YP _ _(proj1 M)_ _ Sys)Keep Path));exact Ksys. }
pose proof(path_mapped _ _ _ _ M Site)as Ms.
rewrite K0 in Key;injection Key as<-.
rename K0 into Key.
assert(K88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(Post:=fun items=>Y7 t bs tx msg fence first X/\(forall q,List.In q items ->Yaw X q)).
set(Q:=fun items(x:state 64 HostMemory.HostMemory)=>memaddrs t=memaddrs x ->be t=be x ->
(forall name,List.In name Yl2 ->FLOOKUP(globals t)name=FLOOKUP(globals x)name) ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory x a) ->Post items).
assert(KeepQ:forall items x y,YTB x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q items x ->Q items y).
{ intros L0 x y Frame W H Dm Byte Keys Words.
apply H;[rewrite Dm|rewrite Byte|intros name I;rewrite Keys by exact I|intros q L;rewrite Words by exact L;exact(W q L)];destruct Frame as[Eq|(_&D' &B' &K' &_)];try assumption.
- exact(f_equal(@memaddrs 64 _)Eq).
- exact(f_equal(@be 64 _)Eq).
- now rewrite(f_equal(@globals 64 _)Eq:globals y=globals x).
- apply K';apply in_or_app;now left. }
assert(Result:(exists L,Ybw t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L/\Q L t) /\Ya5 t ev rec).
2:{ destruct Result as((L&Rt&Qt) &St).
destruct(Qt eq_refl eq_refl(fun _ _=>eq_refl)(fun _ _=>eq_refl))as(RtX&AtL).
exact(conj St(conj RtX(ex_intro _ L(conj Rt AtL)))). }
refine(YgJd Q KeepQ main sys s t ev rec bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo
Path Fetch Ms Fr Gap(YcE s ev rec(proj1 Live))Before After _ Run).
intros h y r Body Eq Eval Good.
change(reached main sys(Yi guestFn_op_sstore)h)in Body.
change(evaluate(Yi guestFn_op_sstore,h)=(r,y))in Eval.
pose proof(f_equal(@Yy _)Eq:Yy h=Yy s)as Data.
pose proof(Yol s h bs pl rows n bo arr tx log builder msg fence first ev a b Data(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)R)as Ready.
pose proof(Ys2 s h ev rec Data Live)as Stack.
pose proof(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h Eq Gs)as OrigGh.
assert(Gh:Ybr h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h).
{ exact(conj(proj1 OrigGh)(conj(proj1(proj2 OrigGh))(fun _ _=>eq_refl))). }
pose proof(Ykk input ctxt s0 k sys _ h D Sys Body)as HandlerNib.
pose proof(YcN s h bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items Before After Eq Rows)as Rh.
pose proof(YcK s h ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Prefix)as Ch.
assert(Kh:FLOOKUP(globals h)Yef=Some(ValWord kb))by(rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Key).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Body))as Mh.
assert(Sk:forall p u,reached(Yi guestFn_op_sstore)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros p u At;exact(proj2(All p u(Yn _ _ _ _ _ _ Body At))). }
pose proof(N.le_trans _ _ _ Time(YaO _ _ _ _ Body))as End;rewrite Eval in End.
unfold Yj in Ptr,Cell;rewrite<-(f_equal(@memory 64 _)Eq:memory h=memory s)in Ptr,Cell.
pose proof(Ygtm h bs pl rows n bo arr tx log builder msg fence first target(proj1 Ready) (YdO s h bs tx Eq Reads)Position)as QueryH.
destruct(Ygto input ctxt s0 k lower sys h h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first address lo items ev kb a b ws cache cm target r X D M Sys Body U P Sponge Nib HandlerNib Work Ready(proj1(proj1(proj1 Stack)))Fr Kh Kh K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia)
(fun q u L=>Sk q u(Yac _ _ _ _ L))Safe Ptr Cell QueryH Ch Sep Position(proj2(Ygw s h tx msg Eq)Marks)O LowFloor Older Above Packet PW(Yoi s h ws bs Eq Placed)Loc Gh Rh(YdO s h bs tx Eq Reads)Eval Good End(Ya4 s h bs tx msg fence first Eq X RX)Away0)as(Gy&RY&L0&Ry&Ay).
split.
{ exists L0;split;[exact Ry|].
intros Dm Byte Keys Words;split;[|exact Ay].
pose proof RY as(top&_&_&_&H&A&Lim&_).
refine(Ytw y t bs tx msg fence first X top top RY _).
constructor;[exact H|unfold Yo;rewrite Keys by(cbn;tauto);exact H|exact A|exact(conj(N.le_refl _)Lim)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dm|exact Byte|].
intros addr Bound;apply Words;exact(N.le_trans _ _ _ Bound Lim). }
enough(Ya5 y ev rec/\memory y watch=memory h watch)as StW by exact(proj1 StW).
assert(ArgsKeys:forall x,Yl x=Yl s ->Ybr h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->YbZ x bs tx ->account_key_phase true x tx target/\YeW x bs target).
{ intros x Ex Gx Ix;destruct Position as[Early|Hi].
- exact(YgVw x bs pl rows n bo arr tx log builder msg fence first target(Yj0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h x Gx)
(proj2(proj1(proj2 Gx)))Ix Early).
- split;left;[exact(conj(proj1 Ix)Hi)|exact(conj(proj2 Ix)Hi)]. }
pose proof(proj2(ArgsKeys h Eq Gh(YdO s h bs tx Eq Reads)))as BlockKey.
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yz)with scratchStart in Top;lia).
assert(RoomSk:w2n(YE bs)+52<=scratchStart)by(change(w2n Yz)with scratchStart in Top;lia).
pose proof(proj1(proj2(proj1 Stack)))as(base&cap&sp&_&_&Sp&LeSp&_).
assert(BelowSp:w2n sp<=w2n watch)by lia.
refine(YgW2 h y ev rec r lower kb bs watch sp Sp Off High Mh Fr Kh Fit RoomSk(fun q u L=>Sk q u(Yac _ _ _ _ L))_(proj1(proj1 Stack))Eval Good End).
intros site f args x p ls rt v z[<-|[<-|[<-|[<-|[]]]]]At Here Px Sx En Call Bound.
- destruct(proj2(YgK8 h h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b ws cache Mh Ready(proj1(proj1(proj1 Stack)))Fr Kh Kh K88 Kpl(Sk _ _(reached_root _ _))Order PL KeyGap After ltac:(lia)BA ltac:(lia)
(fun q u L=>Sk q u(Yac _ _ _ _ L))Gh Rh Ch)x site args p ls rt v z At Here En Call)as(_&_&c&d&Tables).
split;[exact(Yfyr x z bs pl rows n bo arr tx log builder msg fence first ev rec c d args p ls rt v(path_mapped _ _ _ _ Mh(Yac _ _ _ _ At))Fr Px Tables(Sk _ _(Yac _ _ _ _ At))Order En Call)|].
pose proof(path_mapped _ _ _ _ Mh(Yac _ _ _ _ At))as Mx.
pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)En Yv7)as ->.
destruct Tables as(Rx&_&Links).
pose proof(YhM x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ Rx eq_refl eq_refl eq_refl eq_refl)as Rx'.
exact(YfaX(set_locals ls(dec_clock x))z ev bs pl rows n bo arr tx log builder msg fence first v
Mx Rx' (proj1 Px)Fr Links(Sk _ _(Yac _ _ _ _ At))Order Call watch High).
- destruct(YgK9 h h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b site args ws cache Mh Ready(proj1(proj1(proj1 Stack)))Fr Kh Kh K88 Kpl(Sk _ _(reached_root _ _))Order PL KeyGap After ltac:(lia)BA ltac:(lia)
(fun q u L=>Sk q u(Yac _ _ _ _ L))Gh Rh Ch At Here)as(_&Gx&_&Cx&Keys&Shape).
subst site.
pose proof(YVS h x ev cm target kb Mh Fr(proj1(proj1(proj1 Stack)))Kh Fit Safe Ptr Cell At)as T.
destruct(YMc x target args p ls rt(Yc2 _ _ _ _(proj1 Mh)At)T Here En)as(-> &Addr).
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Visit.
set(c:=set_locals ls(dec_clock x))in*.
split.
+exact(YgJ2 input ctxt s0 k lower sys c z bs pl rows n bo arr tx log builder msg fence first target v ws cache kb ev rec
D M Base Sys(Yn _ _ _ _ _ _ Body Visit)U P Work Bs0 ltac:(lia)Fr(Yqw x c ev rec eq_refl Px)
(Yj0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h c(Yco h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx))
(YcK x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)
(Yio x c bs target eq_refl(Keys target BlockKey))Addr Call Bound).
+exact(YgVA input ctxt s0 k lower sys c z bs pl rows n bo arr tx log builder msg fence first target v ws cache kb sp watch
D M Base Sys(Yn _ _ _ _ _ _ Body Visit)U P Work Bs0 ltac:(lia)Sx High BelowSp(Yj0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h c(Yco h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx))
(YcK x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)
(Yio x c bs target eq_refl(Keys target BlockKey))Addr Call Bound).
-
assert(Ix:YbZ x bs tx).
{ destruct(YMd h x site args At Here)as(_&u&op&ol&ort&value&end0&Visit&Called&Enter&Read&Resume).
assert(Close:Yl x=Yl end0)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock end0).
{ pose proof(evaluate_clock _ _ _ _ Call)as Le;change(clock z<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eclk:clock x=clock end0)by(rewrite Resume;reflexivity);lia. }
destruct(YgKU h h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b ws cache YoR u read_args Mh Ready(proj1(proj1(proj1 Stack)))Fr Kh Kh K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia) (fun q u L=>Sk q u(Yac _ _ _ _ L))Ch Gh Rh(YdO s h bs tx Eq Reads)Visit Called)as(_&_&Iu).
apply(YdO end0 x bs tx Close).
exact(proj2(YgVV input ctxt s0 k lower sys h h u end0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b ws cache cm target YoR read_args op ol ort value
D M Sys Body U P Sponge Nib Work Ready(proj1(proj1(proj1 Stack)))Fr Kh K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia) (fun q u L=>Sk q u(Yac _ _ _ _ L))Safe Ptr Cell BlockKey Ch Sep HandlerNib Kh(YAL pl bs msg cache ltac:(lia)ltac:(lia)Loc)Gh Rh Visit Called Enter Read Tz)Iu). }
exact(YgVW input ctxt s0 k lower sys h h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b ws cache cm target site args p ls rt v sp watch rec D M Sys Body U P Sponge Nib HandlerNib Work Ready(proj1(proj1(proj1 Stack)))Fr Kh Kh K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia)
(fun q u L=>Sk q u(Yac _ _ _ _ L))Safe Ptr Cell BlockKey Ch Sep PW(Yoi s h ws bs Eq Placed)Loc Position Gh Rh At Here En Call Bound Ix Base Bs0 Sx High BelowSp Px).
-
destruct(YgW3 input ctxt s0 k lower sys h h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b ws cache cm target r site x args D M Sys Body U P Sponge Nib HandlerNib Work Ready(proj1(proj1(proj1 Stack)))Fr Kh Kh K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia)
(fun q u L=>Sk q u(Yac _ _ _ _ L))Safe Ptr Cell BlockKey Ch Sep
Position PW(Yoi s h ws bs Eq Placed)Loc(proj2(Ygw s h tx msg Eq)Marks)Gh Rh(YdO s h bs tx Eq Reads)Eval End At Here)as(Gx&Rx&Ix&_).
destruct(YSr h x ev cm target kb site args p ls rt Mh Fr(proj1(proj1(proj1 Stack)))Kh Fit Safe Ptr Cell At Here En)as(-> &Addr&KeyArg).
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Visit.
set(c:=set_locals ls(dec_clock x))in*.
pose proof(Yco h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)as Gc.
pose proof(YcN x c bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items Before After eq_refl Rx)as Rc.
assert(Pair:account_key_phase true c tx target/\YeW c bs target).
{ pose proof(YdO x c bs tx eq_refl Ix)as Ic.
destruct Position as[Early|Hi].
- exact(YgVw c bs pl rows n bo arr tx log builder msg fence first target(Yj0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h c Gc)
(proj2(proj1(proj2 Gc)))Ic Early).
- split;left;[exact(conj(proj1 Ic)Hi)|exact(conj(proj2 Ic)Hi)]. }
destruct Pair as(Phase&Block).
destruct(YgVX input ctxt s0 k lower sys h c z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first first kb address lo items target v
D M Sys(Yn _ _ _ _ _ _ Body Visit)U P Gc(YDf c bs pl rows n bo arr tx first log(n2w 0)kb address builder msg fence first lo items ltac:(lia)Rc)PL Before After ltac:(lia)BA ltac:(lia)Sponge Nib HandlerNib Phase Block Addr KeyArg Call Bound)as(mid&lastWrite&WidthQuery&KeepQuery&KeepWord&Mm&Gm&Rm&Target&KeyM&Outer&Tail&Exit).
destruct(YgJV h mid lastWrite bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first first kb address lo items target v
Mm Gm Rm Before After Target KeyM Outer Tail)as(en&fin&hp0&outer&registry&count&WidthLookup&Frame&Me&Ge&Re&A&K&T&Selected&Update&Finish).
destruct(YgVe en fin bs pl rows n bo arr tx log buf msg fence first first kb address lo items hp0 outer registry count target v ev rec Me Re Selected After
ltac:(destruct Position;[left;lia|now right])A K T(WidthLookup(WidthQuery(YgJ3 x args ls rt(Yc2 _ _ _ _(proj1 Mh)At)En)))Fr(Yqw mid en ev rec Frame(KeepQuery ev rec Fr(Yqw x c ev rec eq_refl Px)))Update)as(St&Words).
split;[exact(Yqw fin z ev rec(eq_trans Exit Finish)St)|].
rewrite(f_equal(@memory 64 _) (eq_trans Exit Finish):memory z=memory fin), (Words watch High).
rewrite(f_equal(@memory 64 _)Frame:memory en=memory mid).
exact(KeepWord sp watch Sx BelowSp High).
Qed.
End Qbjx.
Module Qbjy.
Import Qb9H Qcz QdD.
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
Import QbUF QGo Q0x Qjp QbMi QhH Qbju QbZ8 Qbjv QOZ QbMh Qxl Qwc QbT1 Q9Q Qbgv Qbja Qqz QbN6 QbNb QbTq QbZM QbTr QbTt QbUE QbTu QbZN QbTx QbUa QDN QbNG QbND Qty QiA Qar QY QT Quw Qcc Qvl Qan Qr8 Qap Qh2 Qm5 QaD QaU QAK QdE QQ Qa6 Qab Qai QJ Qb8 QeI Qac Qaa QN SiteTracker QG Qaz Qbv Qae QdX Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Local Abbreviation opcode:=(Yi guestFn_op_sstore).
Local Abbreviation original:=(Yi guestFn_get_storage_original).
Theorem Ygtq input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior address lo items ev kb a b ws cache cm target r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s L=>Ybw s bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo L in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yi guestFn_op_sstore)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->Yba start ws ->Ydc h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yak bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(Yi guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->Yrg ev cm kb ->Yj h ev 112=Word cm ->Yj h cm 32=Word target ->Ygz h bs target ->YbG h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->YgC bs pl bo tx log msg fence items cache ->YcL bs target ->Yf9 h tx ->w2n log+YJ<=w2n bo ->w2n log+YJ<=floor ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->w2n pl+64<=w2n ws ->Ycf h ws bs ->Yks pl bs msg cache ->G h ->R h items ->YbZ h bs tx ->evaluate(opcode,h)=(r,t) ->Yaf r ->lower<=clock t ->G t/\exists L,R t L/\Ycf t ws bs/\exists next,YbG t ws next kb bs pl rows n bo arr tx log builder msg fence first/\
YgC bs pl bo tx log msg fence L next/\Yks pl bs msg next/\(forall base,Yo h base ->cache_carry base cache next).
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Position Marks LB LF Older Above Packet PW Ph Loc Gh Rh Ih Run Good Time.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys Hit))as M.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(C:=fun(u:state 64 HostMemory)L=>Ycf u ws bs/\exists next,YbG u ws next kb bs pl rows n bo arr tx log builder msg fence first/\
YgC bs pl bo tx log msg fence L next/\Yks pl bs msg next/\(forall base,Yo h base ->cache_carry base cache next)).
set(Inv:=fun u=>G u/\exists L,R u L/\C u L).
assert(LimBs:w2n bs<=scratchStart).
{ pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
change(w2n Yz)with scratchStart in Lim;lia. }
refine(YgKT h t ev Inv r lower M Ev Fr _ _(conj Gh(ex_intro _ items(conj Rh(conj Ph(ex_intro _ cache(conj Cache(conj Sep(conj Loc(fun _ _ _ Clear _=>Clear)))))))))Run Good Time).
- intros x y Mx Op(Gx&L&Rx&Px&row&Cx&Sx).
split;[exact(YNB head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Op Gx)|].
exists L;split;[exact(Yyr x y bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo L Before After Op Rx)|].
destruct Op as(Gl&Dm&B&W).
split.
+apply(Yhe x y ws bs row kb pl rows n bo arr tx log builder msg fence first Cx Px);intros;apply W;lia.
+exists row;split;[|exact Sx].
refine(YxV ws row kb bs pl rows n bo arr tx log builder msg fence first x y _ _ Dm B W Cx);intros;now rewrite Gl.
- intros site f args x p ls rt v z In At Here(Gx&L&Rx&Px&row&Cx&Sx)En Body Bound.
assert(Keep:(G z/\ R z items) /\(YbZ x bs tx ->YbZ z bs tx) ->C z items ->Inv z)by(intros((A&B) &_)Cz;exact(conj A(ex_intro _ items(conj B Cz)))).
cbn[YVT List.map List.In]in In.
assert(Split:prefix_call f=true \/f=strlit "warm_storage_key" \/f=strlit "get_storage_original" \/f=strlit "get_storage" \/f=strlit "set_storage").
{ destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];[left;reflexivity|left;reflexivity| | | | ];right;auto. }
destruct Split as[Allowed|[->|[->|[->| ->]]]].
+ {
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yz)with scratchStart in Lim;lia).
pose proof(eq_trans(proj2(YpI _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YDd At))Ev)as Ex.
destruct(YIl h x z ev kb bs site f args p ls rt v M Kb Fit ltac:(pose proof(w2n_lt log);lia)At Here Allowed En Body Ex(All site x At))as(Gl&Eff).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
destruct(YfyN head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z
prior(n2w 0)address lo L kb Mx Gx Rx KeyHead K88 Kpl Order PL Gap After O BA Low Gl Dom Byte)as(Gz&Rz&_&CacheZ).
- destruct Eff as[S|W];[left|now right].
intros ptr H;apply S;intro Bad;pose proof(Yur ev ptr Fr Bad);lia.
- split;[exact Gz|exists L;split;[exact Rz|split;[|exists row;exact(conj(CacheZ ws row Cx)Sx)]]].
apply(Yhe x z ws bs row kb pl rows n bo arr tx log builder msg fence first Cx Px).
intros a0 L0 H0;destruct Eff as[S|[W|W]].
+apply S;intro Bad;pose proof(Yur ev a0 Fr Bad);lia.
+apply W;right;lia.
+apply W;left;destruct Order;lia. }
+destruct(proj2(YgK8 head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior(n2w 0)address lo items ev kb a b ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))Order PL Gap After O BA Low All Gh Rh Cache)x site args p ls rt v z At Here En Body)as(Post&Iwarm&c&d&_& (fl&Car) &ML).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
pose proof(eq_trans(proj2(YpI _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YDd At))Ev)as Ex.
pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)En Yv7)as ->.
set(e:=set_locals ls(dec_clock x))in*.
destruct(Yfyc head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
ev fl c d prior(n2w 0)address lo L v Mx Fr Ex(All site x At) (Yiv x e fl ev c d eq_refl Car)ML
Order PL Gap After O BA Low(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x e eq_refl Gx)
(YcN x e bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo L Before After eq_refl Rx)Body)as(Wz&Gz&Rz&_&Cz).
split;[exact Gz|exists L;split;[exact Rz|split]].
*apply(Yhe x z ws bs row kb pl rows n bo arr tx log builder msg fence first Cx Px).
intros;apply Wz;lia||assumption.
*exists row;split;[|exact Sx].
exact(Cz ws row kb(YcK x e ws row kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)).
+apply Keep.
*exact(YgoX input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior(n2w 0)address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep OriginHead KeyHead(YAL pl bs msg cache ltac:(lia)ltac:(pose proof(proj1 Links)as(gp&_&_&_&_&_&gtop&gbt&gtf&gfm&gmf&gfh&_);lia)Loc)Gh Rh At Here En Body Bound).
*exact(Ygt8 input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior(n2w 0)address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep PW Ph Loc Gh Rh At Here En Body Bound).
+assert(Ix:YbZ x bs tx).
{ destruct(YMd h x site args At Here)as(_&u&op&ol&ort&value&end0&Visit&Called&Enter&Read&Resume).
assert(Close:Yl x=Yl end0)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock end0).
{ pose proof(evaluate_clock _ _ _ _ Body)as Le;change(clock z<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eq:clock x=clock end0)by(rewrite Resume;reflexivity);lia. }
destruct(YgKU head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior(n2w 0)address lo items ev kb a b ws cache YoR u read_args M Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Cache Gh Rh Ih Visit Called)as(_&_&Iu).
apply(YdO end0 x bs tx Close).
exact(proj2(YgoX input ctxt s0 k lower sys head h u end0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior(n2w 0)address lo items ev kb a b ws cache cm target YoR read_args op ol ort value
D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep OriginHead KeyHead(YAL pl bs msg cache ltac:(lia)ltac:(pose proof(proj1 Links)as(gp&_&_&_&_&_&gtop&gbt&gtf&gfm&gmf&gfh&_);lia)Loc)Gh Rh Visit Called Enter Read Tz)Iu). }
pose proof(Ygtm x bs pl rows n bo arr tx log builder msg fence first target(Yj0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head x Gx)Ix Position)as Kx.
apply Keep.
2:{ exact(Ygt9 input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior(n2w 0)address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep PW Ph Loc Kx Gh Rh At Here En Body Bound). }
destruct(YgVU input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior(n2w 0)address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell(YgVT h bs pl rows n bo arr tx log builder msg fence first target(proj1 Links) (proj2 Ih)Position)Cache Sep PW Ph Loc Position Gh Rh At Here En Body Bound Ix Marks)as(Post&CurIx&_);exact(conj Post(fun _=>CurIx)).
+pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yz)with scratchStart in Lim;lia).
destruct(YSr h x ev cm target kb site args p ls rt M Fr Ev Kb Fit Safe Ptr Cell At Here En)as(-> &Addr&KeyArg).
set(y:=set_locals ls(dec_clock x))in*.
destruct(Ygtn input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior(n2w 0)address lo items ev kb a b ws cache cm target r site x args D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Position Marks PW Ph Loc Gh Rh Ih Run Time At Here)as(_&R0&Ix&P0&q&C0&S0&Loc0).
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Site.
pose proof(YcN x y bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo items Before After eq_refl R0)as Ry.
destruct(Ygtk input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v ws q
D Map Sys(Yn _ _ _ _ _ _ Hit Site)U P(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y eq_refl Gx)
(YDf y bs pl rows n bo arr tx prior log(n2w 0)kb address builder msg fence first lo items ltac:(lia)Ry)PL Before After LB BA LF Sponge Nib OriginHead(YdO x y bs tx eq_refl Ix)Position Addr KeyArg Work(Yoi x y ws bs eq_refl P0) (YcK x y ws q kb bs pl rows n bo arr tx log builder msg fence first eq_refl C0)S0 Kpl Older Above Packet Body Bound)as(Gz&next&Wz&Pz&Cz&Sz).
split;[exact Gz|exists next;split;[|exact(conj Pz(ex_intro _ q(conj Cz(conj Sz Loc0))))]].
refine(YDf z bs pl rows n bo arr tx prior log kb(n2w 0)address builder msg fence first lo next _ Wz).
change(w2n(n2w 0:word 64))with 0;lia.
Qed.
End Qbjy.
Module Qbjz.
Import Qb9H QlU Qcz QdD.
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
Import QbUF Qij QGo Q0x Qjp QIx QhH QbZO Qbjy QbZ8 Qbjv QbZP QB3 QbMh Qxl QbTI QbZ5 Qwc QbT1 Qqz QbMY QbZU QbZf QbNb QbTq QbTh QbTr QbZ0 QbZN QbTx QbUa QbTa QbTy QbNK QbZi QbZj QDN QbNG QbEk Qty QbTJ QiA Qar QY QT Qag QUe Qfa FirstDirectRows QRq Qvl QayV QayU Qan Qr8 QaJ Qap Qwo Qh2 Qm5 QaD Qaww QdE QQ Qs4 Qn5 Q5I Qab Qai Qce Qaf Qc2 QJ QaV Qb8 QeI Qac Qah Qaa Q8D QN SiteTracker Qdv QG Qaz Qbv Qae QdX Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Theorem Ygtr input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target ws cache items watch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys YA s ->lower<=clock(snd(evaluate(main,sys))) ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->(exists p,reached main sys p head) ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->Yf9 s tx ->YbZ s bs tx ->YH ev ->w2n rec+104<=w2n ev ->YhG s ev rec ->Ydc s bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals s)Yef=Some(ValWord kb) ->Yrg ev cm kb ->Yj s ev 112=Word cm ->Yj s cm 32=Word target ->YcL bs target ->Yba start ws ->w2n pl+64<=w2n ws ->Ycf s ws bs ->Yks pl bs msg cache ->YbG s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->YgC bs pl bo tx log msg fence items cache ->Ybw s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ->G s ->eval s Yaq=Some(ValWord(n2w 85)) ->evaluate(YA,s)=(None,t) ->YKB ev watch ->scratchStart<=w2n watch ->w2n rec<=w2n watch ->G t/\Ya5 t ev rec/\exists L,Ybw t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L/\
Ycf t ws bs/\exists next,YbG t ws next kb bs pl rows n bo arr tx log builder msg fence first/\
YgC bs pl bo tx log msg fence L next/\Yks pl bs msg next/\
(forall base,Yo s base ->cache_carry base cache next).
Proof.
intros D start main builder G M Base Sys Path Time U P Sponge Nib OriginHead HeadPath Kpl PL KeyGap After O BA LowFloor Older Above Packet Marks Reads Fr Gap Live R K0 Safe Ptr Cell Position Work PW Placed Loc Prefix Sep Rows Gs Fetch Run Off High Level.
pose proof(Yn _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp&_&_&_&Hp&_&Top&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(Yfw input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(YHj input ctxt s0 k sys D Sys)as(bs0&Bs0&All).
destruct(All _ _ Path)as(Bs' &_);rewrite Bs in Bs';injection Bs' as<-.
assert(Fresh:reached QG.entry_call start Qc2.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite YFk;constructor]. }
destruct(YG2 start sys Qc2.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)as(kb0&Low&_&Init&Ksys&_).
destruct evm_startup_checks as(_&_&Stable&_).
destruct fresh_checks as(_&_&Keep).
assert(Key:FLOOKUP(globals s)Yef=Some(ValWord kb0)).
{ rewrite(proj2(Yal _ _ Stable _ _ _ _(YP _ _(proj1 M)_ _ Sys)Keep Path));exact Ksys. }
pose proof(path_mapped _ _ _ _ M Site)as Ms.
rewrite K0 in Key;injection Key as<-.
rename K0 into Key.
destruct HeadPath as(phead&AtHead).
assert(KeyHead:FLOOKUP(globals head)Yef=Some(ValWord kb)).
{ rewrite(proj2(Yal _ _ Stable _ _ _ _(YP _ _(proj1 M)_ _ Sys)Keep AtHead));exact Ksys. }
assert(K88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(Post:=fun items=>Ycf t ws bs/\exists next,YbG t ws next kb bs pl rows n bo arr tx log builder msg fence first/\
YgC bs pl bo tx log msg fence items next/\Yks pl bs msg next/\(forall base,Yo s base ->cache_carry base cache next)).
set(Q:=fun items(x:state 64 HostMemory.HostMemory)=>G x/\ (memaddrs t=memaddrs x ->be t=be x ->
(forall name,List.In name Yl2 ->FLOOKUP(globals t)name=FLOOKUP(globals x)name) ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory x a) ->Post items)).
assert(KeepQ:forall items x y,YTB x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q items x ->Q items y).
{ intros L0 x y Frame W(Gx&H);split.
{ destruct Frame as[Eq|(Mx&Dm&Byte&Keys&Idx)].
- exact(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx).
- exact(Yvb head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Dm Byte Keys Idx W Gx). }
intros Dm Byte Keys Words.
apply H;[rewrite Dm|rewrite Byte|intros name I;rewrite Keys by exact I|intros q L;rewrite Words by exact L;exact(W q L)];destruct Frame as[Eq|(_&D' &B' &K' &_)];try assumption.
- exact(f_equal(@memaddrs 64 _)Eq).
- exact(f_equal(@be 64 _)Eq).
- now rewrite(f_equal(@globals 64 _)Eq:globals y=globals x).
- apply K';apply in_or_app;now left. }
assert(Result:(exists L,Ybw t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L/\Q L t) /\Ya5 t ev rec).
2:{ destruct Result as((L&Rt& (Gt&Qt)) &St).
split;[exact Gt|split;[exact St|]].
exists L;exact(conj Rt(Qt eq_refl eq_refl(fun _ _=>eq_refl)(fun _ _=>eq_refl))). }
refine(YgJd Q KeepQ main sys s t ev rec bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo
Path Fetch Ms Fr Gap(YcE s ev rec(proj1 Live))Before After _ Run).
intros h y r Body Eq Eval Good.
change(reached main sys(Yi guestFn_op_sstore)h)in Body.
change(evaluate(Yi guestFn_op_sstore,h)=(r,y))in Eval.
pose proof(f_equal(@Yy _)Eq:Yy h=Yy s)as Data.
pose proof(Yol s h bs pl rows n bo arr tx log builder msg fence first ev a b Data(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)R)as Ready.
pose proof(Ys2 s h ev rec Data Live)as Stack.
pose proof(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h Eq Gs)as Gh.
pose proof(YcN s h bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items Before After Eq Rows)as Rh.
pose proof(YcK s h ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Prefix)as Ch.
assert(Kh:FLOOKUP(globals h)Yef=Some(ValWord kb))by(rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Key).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Body))as Mh.
assert(Sk:forall p u,reached(Yi guestFn_op_sstore)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros p u At;exact(proj2(All p u(Yn _ _ _ _ _ _ Body At))). }
pose proof(N.le_trans _ _ _ Time(YaO _ _ _ _ Body))as End;rewrite Eval in End.
unfold Yj in Ptr,Cell;rewrite<-(f_equal(@memory 64 _)Eq:memory h=memory s)in Ptr,Cell.
pose proof(Ygtm h bs pl rows n bo arr tx log builder msg fence first target(proj1 Ready) (YdO s h bs tx Eq Reads)Position)as QueryH.
destruct(Ygtq input ctxt s0 k lower sys head h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first address lo items ev kb a b ws cache cm target r D M Sys Body U P Sponge Nib OriginHead Work Ready(proj1(proj1(proj1 Stack)))Fr Kh KeyHead K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia)
(fun q u L=>Sk q u(Yac _ _ _ _ L))Safe Ptr Cell QueryH Ch Sep Position(proj2(Ygw s h tx msg Eq)Marks)O LowFloor Older Above Packet PW(Yoi s h ws bs Eq Placed)Loc Gh Rh(YdO s h bs tx Eq Reads)Eval Good End)as(Gy&L0&Ry&Py&next&Cy&Sn&Locations&Carry).
split.
{ exists L0;split;[exact Ry|split;[exact Gy|]].
intros Dm Byte Keys Words.
assert(Ws:FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals y)(strlit "ws")).
{ rewrite(Yar _ _(proj1 ws_pointer_after_init) (YA,s)(proj1 Ms)eq_refl _ _ Run).
pose proof(proj1 Prefix)as(_&_&_&_&_&Ws&_).
pose proof(proj1 Cy)as(_&_&_&_&_&Wy&_).
exact(eq_trans Ws(eq_sym Wy)). }
split.
- apply(Yhe y t ws bs next kb pl rows n bo arr tx log builder msg fence first Cy Py).
intros;apply Words;assert(Lim:w2n hp<=scratchStart)by exact Top;lia.
- exists next;split.
2:{ split;[exact Sn|split;[exact Locations|]].
intros base Hbase;apply(Carry base).
unfold Yo;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Hbase. }
exact(YxV ws next kb bs pl rows n bo arr tx log builder msg fence first y t Keys Ws Dm Byte Words Cy).
}
enough(Ya5 y ev rec/\memory y watch=memory h watch)as StW by exact(proj1 StW).
assert(ArgsKeys:forall x,Yl x=Yl s ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->YbZ x bs tx ->account_key_phase true x tx target/\YeW x bs target).
{ intros x Ex Gx Ix;destruct Position as[Early|Hi].
- exact(YgVw x bs pl rows n bo arr tx log builder msg fence first target(Yj0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head x Gx)
(proj2(proj1(proj2 Gx)))Ix Early).
- split;left;[exact(conj(proj1 Ix)Hi)|exact(conj(proj2 Ix)Hi)]. }
pose proof(proj2(ArgsKeys h Eq Gh(YdO s h bs tx Eq Reads)))as BlockKey.
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yz)with scratchStart in Top;lia).
assert(RoomSk:w2n(YE bs)+52<=scratchStart)by(change(w2n Yz)with scratchStart in Top;lia).
pose proof(proj1(proj2(proj1 Stack)))as(base&cap&sp&_&_&Sp&LeSp&_).
assert(BelowSp:w2n sp<=w2n watch)by lia.
refine(YgW2 h y ev rec r lower kb bs watch sp Sp Off High Mh Fr Kh Fit RoomSk(fun q u L=>Sk q u(Yac _ _ _ _ L))_(proj1(proj1 Stack))Eval Good End).
intros site f args x p ls rt v z[<-|[<-|[<-|[<-|[]]]]]At Here Px Sx En Call Bound.
- destruct(proj2(YgK8 head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b ws cache Mh Ready(proj1(proj1(proj1 Stack)))Fr Kh KeyHead K88 Kpl(Sk _ _(reached_root _ _))Order PL KeyGap After ltac:(lia)BA ltac:(lia)
(fun q u L=>Sk q u(Yac _ _ _ _ L))Gh Rh Ch)x site args p ls rt v z At Here En Call)as(_&_&c&d&Tables).
split;[exact(Yfyr x z bs pl rows n bo arr tx log builder msg fence first ev rec c d args p ls rt v(path_mapped _ _ _ _ Mh(Yac _ _ _ _ At))Fr Px Tables(Sk _ _(Yac _ _ _ _ At))Order En Call)|].
pose proof(path_mapped _ _ _ _ Mh(Yac _ _ _ _ At))as Mx.
pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)En Yv7)as ->.
destruct Tables as(Rx&_&Links).
pose proof(YhM x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ Rx eq_refl eq_refl eq_refl eq_refl)as Rx'.
exact(YfaX(set_locals ls(dec_clock x))z ev bs pl rows n bo arr tx log builder msg fence first v
Mx Rx' (proj1 Px)Fr Links(Sk _ _(Yac _ _ _ _ At))Order Call watch High).
- destruct(YgK9 head h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b site args ws cache Mh Ready(proj1(proj1(proj1 Stack)))Fr Kh KeyHead K88 Kpl(Sk _ _(reached_root _ _))Order PL KeyGap After ltac:(lia)BA ltac:(lia)
(fun q u L=>Sk q u(Yac _ _ _ _ L))Gh Rh Ch At Here)as(_&Gx&_&Cx&Keys&Shape).
subst site.
pose proof(YVS h x ev cm target kb Mh Fr(proj1(proj1(proj1 Stack)))Kh Fit Safe Ptr Cell At)as T.
destruct(YMc x target args p ls rt(Yc2 _ _ _ _(proj1 Mh)At)T Here En)as(-> &Addr).
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Visit.
set(c:=set_locals ls(dec_clock x))in*.
split.
+exact(YgJ2 input ctxt s0 k lower sys c z bs pl rows n bo arr tx log builder msg fence first target v ws cache kb ev rec
D M Base Sys(Yn _ _ _ _ _ _ Body Visit)U P Work Bs0 ltac:(lia)Fr(Yqw x c ev rec eq_refl Px)
(Yj0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx))
(YcK x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)
(Yio x c bs target eq_refl(Keys target BlockKey))Addr Call Bound).
+exact(YgVA input ctxt s0 k lower sys c z bs pl rows n bo arr tx log builder msg fence first target v ws cache kb sp watch
D M Base Sys(Yn _ _ _ _ _ _ Body Visit)U P Work Bs0 ltac:(lia)Sx High BelowSp(Yj0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx))
(YcK x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)
(Yio x c bs target eq_refl(Keys target BlockKey))Addr Call Bound).
-
assert(Ix:YbZ x bs tx).
{ destruct(YMd h x site args At Here)as(_&u&op&ol&ort&value&end0&Visit&Called&Enter&Read&Resume).
assert(Close:Yl x=Yl end0)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock end0).
{ pose proof(evaluate_clock _ _ _ _ Call)as Le;change(clock z<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eclk:clock x=clock end0)by(rewrite Resume;reflexivity);lia. }
destruct(YgKU head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b ws cache YoR u read_args Mh Ready(proj1(proj1(proj1 Stack)))Fr Kh KeyHead K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia) (fun q u L=>Sk q u(Yac _ _ _ _ L))Ch Gh Rh(YdO s h bs tx Eq Reads)Visit Called)as(_&_&Iu).
apply(YdO end0 x bs tx Close).
exact(proj2(YgVV input ctxt s0 k lower sys head h u end0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b ws cache cm target YoR read_args op ol ort value
D M Sys Body U P Sponge Nib Work Ready(proj1(proj1(proj1 Stack)))Fr Kh K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia) (fun q u L=>Sk q u(Yac _ _ _ _ L))Safe Ptr Cell BlockKey Ch Sep OriginHead KeyHead(YAL pl bs msg cache ltac:(lia)ltac:(lia)Loc)Gh Rh Visit Called Enter Read Tz)Iu). }
exact(YgVW input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b ws cache cm target site args p ls rt v sp watch rec D M Sys Body U P Sponge Nib OriginHead Work Ready(proj1(proj1(proj1 Stack)))Fr Kh KeyHead K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia)
(fun q u L=>Sk q u(Yac _ _ _ _ L))Safe Ptr Cell BlockKey Ch Sep PW(Yoi s h ws bs Eq Placed)Loc Position Gh Rh At Here En Call Bound Ix Base Bs0 Sx High BelowSp Px).
-
destruct(YgW3 input ctxt s0 k lower sys head h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b ws cache cm target r site x args D M Sys Body U P Sponge Nib OriginHead Work Ready(proj1(proj1(proj1 Stack)))Fr Kh KeyHead K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia)
(fun q u L=>Sk q u(Yac _ _ _ _ L))Safe Ptr Cell BlockKey Ch Sep
Position PW(Yoi s h ws bs Eq Placed)Loc(proj2(Ygw s h tx msg Eq)Marks)Gh Rh(YdO s h bs tx Eq Reads)Eval End At Here)as(Gx&Rx&Ix&_).
destruct(YSr h x ev cm target kb site args p ls rt Mh Fr(proj1(proj1(proj1 Stack)))Kh Fit Safe Ptr Cell At Here En)as(-> &Addr&KeyArg).
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Visit.
set(c:=set_locals ls(dec_clock x))in*.
pose proof(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)as Gc.
pose proof(YcN x c bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items Before After eq_refl Rx)as Rc.
assert(Pair:account_key_phase true c tx target/\YeW c bs target).
{ pose proof(YdO x c bs tx eq_refl Ix)as Ic.
destruct Position as[Early|Hi].
- exact(YgVw c bs pl rows n bo arr tx log builder msg fence first target(Yj0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc)
(proj2(proj1(proj2 Gc)))Ic Early).
- split;left;[exact(conj(proj1 Ic)Hi)|exact(conj(proj2 Ic)Hi)]. }
destruct Pair as(Phase&Block).
destruct(YgVX input ctxt s0 k lower sys head c z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first first kb address lo items target v
D M Sys(Yn _ _ _ _ _ _ Body Visit)U P Gc(YDf c bs pl rows n bo arr tx first log(n2w 0)kb address builder msg fence first lo items ltac:(lia)Rc)PL Before After ltac:(lia)BA ltac:(lia)Sponge Nib OriginHead Phase Block Addr KeyArg Call Bound)as(mid&lastWrite&WidthQuery&KeepQuery&KeepWord&Mm&Gm&Rm&Target&KeyM&Outer&Tail&Exit).
destruct(YgJV head mid lastWrite bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first first kb address lo items target v
Mm Gm Rm Before After Target KeyM Outer Tail)as(en&fin&hp0&outer&registry&count&WidthLookup&Frame&Me&Ge&Re&A&K&T&Selected&Update&Finish).
destruct(YgVe en fin bs pl rows n bo arr tx log buf msg fence first first kb address lo items hp0 outer registry count target v ev rec Me Re Selected After
ltac:(destruct Position;[left;lia|now right])A K T(WidthLookup(WidthQuery(YgJ3 x args ls rt(Yc2 _ _ _ _(proj1 Mh)At)En)))Fr(Yqw mid en ev rec Frame(KeepQuery ev rec Fr(Yqw x c ev rec eq_refl Px)))Update)as(St&Words).
split;[exact(Yqw fin z ev rec(eq_trans Exit Finish)St)|].
rewrite(f_equal(@memory 64 _) (eq_trans Exit Finish):memory z=memory fin), (Words watch High).
rewrite(f_equal(@memory 64 _)Frame:memory en=memory mid).
exact(KeepWord sp watch Sx BelowSp High).
Qed.
End Qbjz.
Module Qbk0.
Import Qcz QdD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy QbjT Qbjh Qbjx Qbjz QbZk QbZ8 QbNr QbY6 Q6P QbbE QB3 QbRc QbXw QbW5 Qwc Q8Y Qbjg QbNs QbZ0 QbNG Qyq Qty Qar QO6 QT QUe Qes Qan Qxq QbQG Qn9 Qcx QaJ QZ QfQ QaF QaD QoT QQ QbO Qs5 Qai QJ QeI QeN QN QG Qaz QdX.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import SourceSemantics Parameters.
Theorem Ygts input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let Live:=fun x:state 64 HostMemory=>YjM x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
let main:=Yi guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys YA s ->lower<=clock(snd(evaluate(main,sys))) ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Ycr s bs tx msg fence first((ev,rec)::tail) ->Yd9 s ->YeQ bs pl rows n bo arr tx log builder msg fence first s ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->(exists p,reached main sys p head) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->w2n(YE bs)+64<=w2n log ->w2n kb+128<=w2n pl ->eval s Yaq=Some(ValWord(n2w 85)) ->evaluate(YA,s)=(None,t) ->G s ->FLOOKUP(globals s)Yef=Some(ValWord kb) ->Yf9 s tx ->YbZ s bs tx ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->Yyi s ev msg bs ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfB s bs pl rows n bo arr tx log buf address msg fence first lo ->YfB t bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros D start G builder Live main M Base U P Sys Site Time N X C Copy(Ix& (child&r&a&b&Fr&Lo&Gap&St&L) &_)Sponge Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Fetch Call Before Key Marks Reads Older Above Packet Target Layout((Res&Pack) &Clear&Capacity).
pose proof Layout as(ws&cache&initial&Work&PW&Placed&Loc&Prefix&Sep0&Rows0).
pose proof(proj1(proj1 X))as(E&R&_).
pose proof St as(E' &R' &_).
unfold YF in E,E';rewrite E in E';injection E' as<-;rewrite R in R';injection R' as<-.
assert(Align:YhG s ev rec).
{ split;[exact(proj1 X)|].
specialize(Copy ev E);unfold Yyk in Copy;apply andb_true_iff in Copy as(A&_);apply N.eqb_eq in A.
eexists;exact(conj(Ybp s ev 32)A). }
destruct(YgVD s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) (proj1 Ix)Target)as(cm&target&Ptr&Cell&SlotSafe&Lookup).
destruct Target as(pm&addr&Ep&Ec&K0&_).
rewrite Ptr in Ep;injection Ep as<-;rewrite Cell in Ec;injection Ec as<-.
destruct(Ykg s ev rec 112 Fr Gap(proj1 X)eq_refl)as(_&_&_&Lev&_).
assert(Off112:YKB ev(ev+n2w 112)%w).
{ intros i I Eq;apply(f_equal w2n)in Eq.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
cbn[List.In]in I;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(YK9 s s ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo(Pack ev E))as(L0&Live0&Safe).
destruct(Yg1J s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo initial L0 Rows0 Live0)as(items&Rows&Both).
assert(Sep:YgC bs pl bo tx log msg fence items cache).
{ intros base len c width J Seg;apply(Sep0 base len c width);[|exact Seg].
destruct J as[J|[J|[J|[J|[J|[J|[J|(row&Hit&S)]]]]]]];try tauto.
do 7 right;exists row;exact(conj(proj1(Both row Hit))S). }
pose proof(YgtH s bs tx msg fence first ev rec tail C(Res ev E))as RX.
destruct(Ygtp input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target(YcJ s ev)items ws cache(ev+n2w 112)%w
D M Base Sys Site Time U P Sponge Nib OriginHead Early PL KeyGap After O BA Low
Older Above Packet Marks Reads Fr Gap Align L Key SlotSafe Ptr Cell K0
Work PW Placed Loc Prefix Sep Rows Before Fetch Call RX(fun q I=>Safe q(proj2(Both q I)))Off112 ltac:(lia)Lev)as((Et&_) &RT&advanced&RowsT&Apart).
assert(Id:forall e,YF t e ->e=ev).
{ intros e Ae;unfold YF in Ae,Et;rewrite Et in Ae;now injection Ae. }
pose proof(proj1(proj1(proj2 X)))as Full.
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Limit&_).
change(w2n hp<=scratchStart)in Limit.
assert(Keep:forall x,Yed s ev x ->scratchStart<=w2n x ->memory t x=memory s x).
{ intros watch Owned High.
destruct(YEw s root stack ev rec tail l hp N X Hp Limit watch Owned High)as(_&Hand&_&Level&_).
refine(proj2(YgW5 input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target initial ws cache watch
D M Base Sys Site Time U P Sponge Nib OriginHead Early PL KeyGap After ltac:(lia)BA ltac:(lia)Marks Reads Fr Gap Align L Key SlotSafe Ptr Cell K0
Work PW Placed Loc Prefix Sep0 Rows0 Before Fetch Call _ High Level Hand)).
intros i I Eq;subst watch.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(Off:forall j,j<=232 ->w2n(ev+n2w j)%w=w2n ev+j)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
destruct(YyH s ev rec hp _(YeM s ev rec Full)Fr Hp Owned)as[H|[H|[H|H]]];try apply(f_equal w2n)in H;cbn[List.In]in I;rewrite !Off in H by lia;lia. }
pose proof(Y8b s t ev rec Fr Full Keep)as Stable.
split;[split|split].
4:{ exact(Yg0x s t ev rec E Id Capacity Fr Full Keep). }
- intros e Ae header data cap Slot Data Size Small Heap;rewrite(Id e Ae)in Slot.
assert(Alloc:YcJ t ev data(8*cap)).
{ right;exists header,cap;auto 8. }
pose proof(Stable _ _ Alloc)as Old.
split;[exact(proj1(Ygsr s bs tx msg fence first ev rec tail hp Hp C(Res ev E)_ _ Old))|].
exists(YcJ s ev);exact(conj RT Old).
- intros e Ae;rewrite(Id e Ae).
refine(Y3O t ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo advanced RowsT _).
intros q I region len c z Alloc Seg;exact(Apart q I region len c z(Stable region len Alloc)Seg).
- intros e Ae;rewrite(Id e Ae);destruct(Ygtr input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target ws cache initial(ev+n2w 112)%w
D M Base Sys Site Time U P Sponge Nib OriginHead HeadPath Early PL KeyGap After O BA Low
Older Above Packet Marks Reads Fr Gap Align L Key SlotSafe Ptr Cell K0
Work PW Placed Loc Prefix Sep0 Rows0 Before Fetch Call Off112 ltac:(lia)Lev)as(_&_&_&_&_&next&Ct&_&_&Carry).
exact(Ygss s t bs pl tx msg fence first ev rec tail hp ws cache next Hp C(Res ev E)
(proj1 Prefix)Loc(Clear ev E) (Carry hp Hp) (proj1 Ct)Stable).
Qed.
Theorem Ygtt input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let Live:=fun x:state 64 HostMemory=>YjM x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
let main:=Yi guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys YA s ->lower<=clock(snd(evaluate(main,sys))) ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Ycr s bs tx msg fence first((ev,rec)::tail) ->Yd9 s ->YeQ bs pl rows n bo arr tx log builder msg fence first s ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->(exists p,reached main sys p head) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->w2n(YE bs)+64<=w2n log ->w2n kb+128<=w2n pl ->eval s Yaq=Some(ValWord(n2w 85)) ->evaluate(YA,s)=(None,t) ->G s ->FLOOKUP(globals s)Yef=Some(ValWord kb) ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->YeA bs tx msg fence first s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfB s bs pl rows n bo arr tx log buf address msg fence first lo ->YfB t bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros D start G builder Live main M Base U P Sys Site Time N X C Copy Joint Sponge Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Fetch Call Before Key Older Above Packet Saved.
pose proof(proj1(proj1 X))as(E&_).
pose proof(proj2(proj2(proj1(proj1 Joint))))as Reads.
destruct(proj1 Saved ev E)as(pm&addr&Ptr&Cell& [K|K] &Place).
- refine(Ygts input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l
D M Base U P Sys Site Time N X C Copy Joint Sponge Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Fetch Call Before Key(proj1(proj2 Saved))Reads Older Above Packet _).
exists pm,addr;auto.
- refine(YgtI input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l
D M Base U P Sys Site Time N X C Copy Joint Sponge Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Fetch Call Before Key(proj1(proj2 Saved))Reads Older Above Packet _).
exists pm,addr;auto.
Qed.
End Qbk0.
Module Qbk1.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QY QT QU QAT Q2j QXf QQ Qkk QN Qae Qad.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
 
Theorem Ygtu {F}(s t:state 64 F)(tab okeys onodes oord b ev cursor:word 64)ocap size stride value ret:YmV s tab okeys onodes oord ocap size stride ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")b ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yo s cursor ->Yj s ev 136=Word tab ->Yj t ev 136=Word tab ->forall base len,Yev t ev base len ->Yev s ev base len \/w2n cursor<=w2n base.
Proof.
intros(keys&nodes&ord&pos&next&root&tag&cap&Post&KN&Mapped&Shape&Nc&Ev&C2&Cb&Sb&Bsz&Width&An&Hi&Floor&Place)M T K V Run.
destruct(Yf7k cap stride Cb Sb)as(Fit&Large).
assert(Small:cap<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
intros Ptr Pub Out base len(d&k&n&o&c&Sl&K0&N0&O0&C0&Bound&Low& -> &End).
rewrite Out in Sl;injection Sl as<-.
assert(Back:forall pos' next' root' tag',Yf7H t tab keys nodes ord pos' next' root' size stride cap(fun i=>0<w2n i<w2n next')tag' ->Yev s ev k len).
{ intros pos' next' root' tag' (_&Head' &Lay' &_).
destruct Post as(_&Head&Lay&_).
pose proof Lay as(_&_&_&_&_&_&_&_&Ks&Ns&_&Os).
pose proof Lay' as(_&_&_&_&_&_&_&_&Kt&Nt&_&Ot).
exists tab,k,n,o,c;refine(conj Pub(conj _(conj _(conj _(conj _(conj Bound(conj Low(conj eq_refl End)))))))).
- rewrite(proj2 Ks),<-(proj2 Kt);exact K0.
- rewrite(proj2 Ns),<-(proj2 Nt);exact N0.
- rewrite(proj2 Os),<-(proj2 Ot);exact O0.
- rewrite(proj2(Head 80 _(or_intror(or_intror(or_introl eq_refl))))),<-(proj2(Head' 80 _(or_intror(or_intror(or_introl eq_refl)))));exact C0. }
destruct(N.lt_ge_cases(w2n next)cap)as[Lt|Ge].
- destruct(Yf7P s t tab keys nodes ord pos next root b tag size stride cap value ret Post KN Mapped Shape Lt Ev Small Bsz Width M T K V Run)as(Dt& (pos' &next' &root' &tag' &Post' &KN' &Mapped' &Shape' &Nc' &Ev' &_&_&_)).
left;exact(Back pos' next' root' tag' Post').
- assert(Eq:w2n next=cap)by lia.
destruct Shape as[(N1&_&_)|(Rr&Np)];[lia|].
destruct Post as(O&Head&Lay&Rs).
destruct Floor as(hp&Hpg&Lo&Up).
assert(PlaceX:(w2n Yz<=w2n nodes/\w2n nodes+(cap+1)*32<=dimword 64) \/w2n nodes+(cap+1)*32<=w2n hp).
{ destruct Place as[(_&_&_&_&P1&P2)|(_&_&NO& (hp2&Hpg2&L2&_))];[left;exact(conj P1 P2)|right].
rewrite Hpg in Hpg2;injection Hpg2 as<-;lia. }
assert(Small2:2*cap<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(Yf7f s t tab keys nodes ord pos next root b hp(fun i=>0<w2n i<w2n next)tag size stride cap value ret
Lay Head KN Mapped Eq ltac:(lia)ltac:(lia)Small2 Bsz Width Hpg Lo Up Hi An PlaceX Fit Large ltac:(intros i L;exact L)O Rr Rs M T K V Run)as(Dt& [Same|(bit&root' &ns&os&hp' &Bb&Rr' &Arr&Post')]).
+left;exact(Back pos next root tag Same).
+right;destruct Post' as(_&_&Lay' &_).
pose proof Lay' as(_&_&_&_&_&_&_&_&Kt&_).
rewrite(proj2 Kt)in K0;injection K0 as<-.
unfold Yo in Ptr;rewrite Ptr in Hpg;injection Hpg as<-;lia.
Qed.
End Qbk1.
Module Qbk2.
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
Import QbXV Qbk1 QbYS QDc QbXS QEM Qd0 Qcs QY QT QDA QzS QAT Qcc Qsq QZ Qap QfQ QaF QAK QQ Qiw Qab Qbl Qao QJ Qkk QN QyQ SiteTracker QcY QhO Qae Qam Qad.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation opcode:=(Yi guestFn_op_selfdestruct).
Theorem Ygtv {F}(s h x t:state 64 F)ev rec tx msg hp site args body ls rt ret:mapped h ->YF h ev ->YH ev ->Yo s hp ->Ycu s ev rec ->covered_step s x tx msg ->memaddrs x=memaddrs s ->
(forall tab,Yj s ev 136=Word tab ->forall a,YxY s tab ev a ->memory x a=memory s a) ->Ygg x ->lreach opcode h site x ->YN site(strlit "htab_set")args ->QJ.entry_call x(strlit "htab_set")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return ret),t) ->YgRB x t ev/\
(forall base len,Yev t ev base len ->Yev s ev base len \/w2n hp<=w2n base).
Proof.
intros M Ev Fr H(tab&ok&on&oo&oc&size&stride&Pub&R&Order&
(l&data&n&cap&L&Vec&Low&Gap&_) &BoundRec&Above&_)Step Dom Keep Heap At Here(vs&Args&Look&Tick)Run.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mu.
pose proof(eq_trans(proj2(YpI _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YvW At))Ev)as Eu.
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mu)setter_decl Look)as Eq;subst body.
rewrite(proj1 Mu)in Look;destruct(Y0y _ _ _ Look)as(d&key&val& -> &T&K&V).
pose proof(YfF _ _ _ _ _ _ At Here)as In;rewrite deletion_arguments in In.
destruct In as[<-|[]].
destruct(Qd0.mmap_nth _ _ _ 0%nat _ Args eq_refl)as(w& [= <-] &Arg).
assert(Slot:Yj x ev 136=Word tab).
{ unfold Yj;rewrite(Keep tab Pub _(or_intror(or_introl eq_refl)));exact Pub. }
change(eval x(Ygp 136)=Some(ValWord d))in Arg.
rewrite(YeI x ev 136 tab Eu(Ycg x ev 136 Mu Fr ltac:(lia)eq_refl)Slot)in Arg.
injection Arg as<-.
set(y:=set_locals ls(dec_clock x)).
pose proof(YGa s x y tx msg Step(YMv x y tx msg eq_refl eq_refl eq_refl))as Sy.
assert(My:mapped y)by exact Mu.
pose proof Heap as(cursor&P&Lo&Max&A).
assert(Py:Yo y cursor)by exact P.
destruct(Sy hp H)as(z&Z&Le&Cover).
pose proof(Yc3 y cursor z Py Z)as Id;subst z.
assert(Ry:YmV y tab ok on oo oc size stride).
{ apply(YUN s y tab ok on oo oc size stride R Dom).
- intros low(q&Q&Bound&_);pose proof(Yc3 s hp q H Q)as Eq;subst q.
exists cursor;exact(conj Py(conj(N.le_trans _ _ _ Bound Le)Max)).
- intros p B;exact(Keep tab Pub p(or_intror(or_intror B))). }
specialize(Above l L).
assert(High:forall p,w2n tab+88<=w2n p ->memory t p=memory x p).
{ intros p Roof.
apply(Yf7n y t tab ok on oo key p oc size stride(Word val)ret Ry My T K V Run).
- change(w2n Yz)with scratchStart;unfold YrW in Order;lia.
- unfold YFl,Yth,YrW in*;lia. }
assert(Record:forall i,i<=136 ->Yj t ev i=Yj x ev i).
{ intros i Small;unfold Yj;apply High.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
- split;[apply Record;lia|].
intros q S i I;unfold Yj in S;rewrite(Keep tab Pub _(or_introl eq_refl))in S.
unfold Yj in L;rewrite L in S;injection S as<-.
unfold Yj;apply High;rewrite Yq by(pose proof(w2n_lt ev);cbn in I;lia);lia.
- intros base len Seg.
destruct(Ygtu y t tab ok on oo key ev cursor oc size stride(Word val)ret
Ry My T K V Run Py Slot(eq_trans(Record 136 ltac:(lia))Slot)base len Seg)as[Prev|Fresh];[left|right;lia].
destruct Prev as(d&keys&nodes&ord&c&S&K0&N0&O0&C0&Rest).
change(Yj x ev 136=Word d)in S;rewrite Slot in S;injection S as<-.
assert(Header:forall i,i<88 ->Yj y tab i=Yj s tab i).
{ intros i Small;unfold Yj;apply(Keep tab Pub);right;right;left.
pose proof(w2n_lt ev);rewrite Yq by lia;lia. }
exists tab,keys,nodes,ord,c;rewrite<- !Header by lia;auto 8.
Qed.
End Qbk2.
Module Qbk3.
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
Import QbXV QEM Qcs QY QT QU QXR Qb9z QzS QAT Qsq QZ QQ Qkk QN QyQ Qae Qad.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
 
Lemma Ygtw {F}(s:state 64 F)ev hp tab ok on oo oc size stride a:Yo s hp ->Yj s ev 136=Word tab ->YrW tab ok on oo ev stride oc ->YmV s tab ok on oo oc size stride ->w2n a+8<=scratchStart ->
(forall base len,Yev s ev base len ->w2n a+8<=w2n base \/w2n base+len<=w2n a) ->YNI s tab stride a.
Proof.
intros Ptr Pub(Lo&ON&NK&KT&_)R Low Clear keys nodes ord cap K N O C Small.
pose proof R as(keys' &nodes' &ord' &pos&next&root&tag&cap' & (O' &Head&Lay&Rs) &KN&Mapped&Shape&Nc&Ev&C2&Cb&Sb&Bsz&Width&An&Hi&Floor&Place).
pose proof Lay as(_&_&_&_&_&_&_&_&Ks&Ns&_&Os).
assert(V80:Yj s tab 80=panSem.Word(n2w cap'))by exact(proj2(Head 80 _(or_intror(or_intror(or_introl eq_refl))))).
rewrite V80 in C;injection C as Eq.
rewrite !N.mod_small in Eq by(change(dimword 64)with 18446744073709551616 in*;lia);subst cap.
rewrite(proj2 Ks)in K;injection K as<-.
rewrite(proj2 Ns)in N;injection N as<-.
rewrite(proj2 Os)in O;injection O as<-.
change(w2n Yz)with scratchStart in*.
destruct Place as[(Ek&En&Eo&Ec&Hn&_)|(Sk&KE&NO&top&Pt&End&Limit)].
- subst ok on oo oc;unfold Yth;repeat split;left;lia.
- change(w2n top<=scratchStart)in Limit.
pose proof(Yc3 s hp top Ptr Pt)as Id;subst top.
assert(Seg:Yev s ev keys'(w2n ord'+(cap'+1)*8-w2n keys')).
{ exists tab,keys',nodes',ord',cap'.
refine(conj Pub(conj(proj2 Ks)(conj(proj2 Ns)(conj(proj2 Os)(conj V80(conj Cb(conj _(conj eq_refl _))))))));lia. }
specialize(Clear _ _ Seg).
unfold Yth;repeat split;lia.
Qed.
Theorem Ygtx {F}(s x t:state 64 F)ev tx msg hp a tab ok on oo oc size stride key value ret:Yo s hp ->Yj s ev 136=Word tab ->YrW tab ok on oo ev stride oc ->YmV s tab ok on oo oc size stride ->covered_step s x tx msg ->memaddrs x=memaddrs s ->
(forall a,YQt s tab a ->memory x a=memory s a) ->mapped x ->Ygg x ->Ya x(strlit "t")tab ->Ya x(strlit "key")key ->FLOOKUP(locals x)(strlit "value")=Some(Val value) ->evaluate(Yi guestFn_htab_set,x)=(Some(panSem.Return ret),t) ->
(exists h,Yo x h/\w2n a+8<=w2n h) ->
(forall base len,Yev s ev base len ->w2n a+8<=w2n base \/w2n base+len<=w2n a) ->memory t a=memory x a.
Proof.
intros H Pub Order R Step Dom Keep M(h&P&Lo&Max&A)T K V Run(h' &P' &Bound)Clear.
pose proof(Yc3 x h h' P P')as Eq0;subst h'.
destruct(Step hp H)as(z&Z&Le&Cover).
pose proof(Yc3 x h z P Z)as Id;subst z.
assert(Rx:YmV x tab ok on oo oc size stride).
{ apply(YUN s x tab ok on oo oc size stride R Dom);[|exact Keep].
intros low(q&Q&PriorBound&_);pose proof(Yc3 s hp q H Q)as Eq;subst q.
exists h;exact(conj P(conj(N.le_trans _ _ _ PriorBound Le)Max)). }
apply(Yf9P x t tab ok on oo key a oc size stride value ret Rx M T K V Run).
- exists h;exact(conj P(conj Bound Max)).
- assert(Hd:forall off,off<88 ->Yj x tab off=Yj s tab off).
{ intros off Small;unfold Yj;apply Keep;left.
pose proof Order as(_&_&_&_&Room);pose proof(w2n_lt ev).
rewrite Yq by lia;lia. }
intros keys nodes ord cap A1 A2 A3 A4 Small.
rewrite Hd in A1,A2,A3,A4 by lia.
exact(Ygtw s ev hp tab ok on oo oc size stride a H Pub Order R(N.le_trans _ _ _ Bound Max)Clear keys nodes ord cap A1 A2 A3 A4 Small).
Qed.
End Qbk3.
Module Qbk4.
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
Import QkL Qjp QCV QhH QbNr QbY6 QfM Q6P QbRc QbXw QbY7 QbXy QbNs QbNG Qyq Qar Qd2 Qes Qr8 QbQG Qn9 QZ QaF Q0E QaD Qgv QbO Qbk Qs5 QeN QaR QN.
Open Scope N_scope.
Local Opaque evaluate Yh dispatcher guestAst.
Import ListNotations.
Section Prefix.
Context {F:Type}(s pre:state 64 F)(ev bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
 
Definition Ygty kb:Prop:=forall ws item L,Ycf s ws bs ->YgC bs pl bo tx log msg fence L item ->Ybw s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L ->YbG s ws item kb bs pl rows n bo arr tx log builder msg fence first ->Ybw pre bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L/\
YbG pre ws item kb bs pl rows n bo arr tx log builder msg fence first.
Lemma Ygtz start t root stack rec tail l kb:w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Ycr s bs tx msg fence first((ev,rec)::tail) ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfB s bs pl rows n bo arr tx log buf address msg fence first lo ->YgSz s pre ev bs pl rows n bo arr tx log buf address msg fence first lo t ->
(forall a,Yex ev rec a ->(forall i,List.In i YjD ->a<>(ev+n2w i)%w) ->YeF ev rec a ->cellP s ev rec a(memory s a) ->YkD s pre bs tx msg fence first ev rec a) ->Ygty kb ->YfB t bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros Before After N X C(ws&item&L0&Work&PW&Placed&Loc&Prefix&Gap0&Live)
((Res&Pack) &Clear&Capacity)Tail Watch Step.
pose proof(proj1(proj1 X))as(E&R&_).
destruct(YaN _ _ _ N)as((Fr&Gap&_) &_).
destruct(proj1 Prefix)as(hp&Hp&_&Hi&_).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
pose proof(proj1(proj1(proj2 X)))as Full.
assert(Keep:forall x,Yed s ev x ->scratchStart<=w2n x ->YeT s t bs tx msg fence first/\memory t x=memory s x/\YF t ev/\
(forall L,Ybw pre bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L ->Ybw t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L) /\
(forall w q k,YbG pre w q k bs pl rows n bo arr tx log builder msg fence first ->YbG t w q k bs pl rows n bo arr tx log builder msg fence first)).
{ intros x Own High.
destruct(Y6j s root stack ev rec tail l hp x N X Hp Hi Own High)as(Cls&Away&Cell).
destruct(YEw s root stack ev rec tail l hp N X Hp Hi x Own High)as(_&Hand&_).
exact(Tail rec x Fr Gap Cls Away Hand(Watch x Cls Away Hand Cell)). }
assert(Header:Yed s ev(ev+n2w 88)%w).
{ destruct Full as(tab&keys&nodes&ord&max&size&stride&Name&_).
left;exists tab;split;[exact Name|now left]. }
destruct(Keep _ Header ltac:(rewrite Off by lia;lia))as(Transfer&_&Et&Row&CacheEnd).
assert(Id:forall e,YF t e ->e=ev).
{ intros e Ae;unfold YF in Ae,Et;rewrite Et in Ae;now injection Ae. }
pose proof(Y8b s t ev rec Fr Full(fun x A H=>proj1(proj2(Keep x A H))))as Stable.
destruct(YK9 s s ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo(Pack ev E))as(items&Rows&Apart).
destruct(Yg1J s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L0 items Live Rows)as(L&Common&Sub).
assert(SubGap:YgC bs pl bo tx log msg fence L item).
{ intros b len c k I Seg;refine(Gap0 b len c k _ Seg).
destruct I as[A|[A|[A|[A|[A|[A|[A|(r&Ir&Sg)]]]]]]];try solve[tauto].
do 7 right;exists r;exact(conj(proj1(Sub r Ir))Sg). }
destruct(Step ws item L Placed SubGap Common Prefix)as(Preserved&Cached).
pose proof(CacheEnd ws item kb Cached)as Ct.
split;[split|split].
4:{ exact(Yg0x s t ev rec E Id Capacity Fr Full(fun x A H=>proj1(proj2(Keep x A H)))). }
- intros e Ae header data cap Slot Data Size Small Heap;rewrite(Id e Ae)in Slot.
assert(Alloc:YcJ t ev data(8*cap)).
{ right;exists header,cap;auto 8. }
pose proof(Stable _ _ Alloc)as Old.
assert(Owned:exists owns,Y7 s bs tx msg fence first owns/\owns data(8*cap)).
{ destruct Old as[Del|(q&c&S&D0&Z&Low&High&Eq)].
- destruct C as(owns&Rt&O);exists owns;exact(conj Rt(proj1(O ev rec(or_introl eq_refl)_ _ Del))).
- rewrite Eq;exact(proj2(Res ev E q data c S D0 Z Low High)). }
destruct Owned as(owns&Rt&Own).
destruct(Transfer owns Rt)as(more&T&Add).
split;[|exists more;exact(conj T(Add _ _ Own))].
destruct Old as[Del|(q&c&S&D0&Z&Low&High&Eq)].
+destruct C as(other&Ro&O);exact(proj2(O ev rec(or_introl eq_refl)_ _ Del)).
+exact(proj1(Res ev E q data c S D0 Z Low High)).
- intros e Ae;rewrite(Id e Ae).
refine(Y3O t ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L _ _).
+exact(Row L Preserved).
+intros r I b len c z Alloc Seg;exact(Apart r(proj2(Sub r I))b len c z(Stable b len Alloc)Seg).
- intros e Ae(w&q&b&len&c&z&Cache&Alloc&Seg&Rest);rewrite(Id e Ae)in Alloc.
destruct(live_cache_unique t ws item w q(proj1 Ct)Cache)as(Ew&Eq);subst w q.
apply(Clear ev E);exists ws,item,b,len,c,z;exact(conj(proj1 Prefix)(conj(Stable b len Alloc)(conj Seg Rest))).
Qed.
End Prefix.
End Qbk4.
Module Qbk5.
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
Import Qjp QhH Q6P QbNs QbNG Qyq Qar Qr8 QbQG Qn9 QaF Qbk QN Qas.
Open Scope N_scope.
Local Opaque evaluate Yh dispatcher guestAst.
Import ListNotations.
 
Definition Ygu0 {F}(s:state 64 F)bs pl bo tx log msg fence L item:Prop:=YgC bs pl bo tx log msg fence L item/\
forall ev,YF s ev ->forall r,List.In r L ->Yaw(YcJ s ev)r.
Section Prefix.
Context {F:Type}(s pre:state 64 F)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Definition Ynj kb:Prop:=forall ws item L,Ycf s ws bs ->Ygu0 s bs pl bo tx log msg fence L item ->Ybw s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L ->YbG s ws item kb bs pl rows n bo arr tx log builder msg fence first ->Ybw pre bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L/\
YbG pre ws item kb bs pl rows n bo arr tx log builder msg fence first.
Lemma Y7i start ev kb:storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfB s bs pl rows n bo arr tx log buf address msg fence first lo ->YF s ev ->exists ws item L,Ycf s ws bs/\Ygu0 s bs pl bo tx log msg fence L item/\
Ybw s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L/\
YbG s ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros(ws&item&L0&Work&PW&Placed&Loc&Prefix&Gap0&Live)
((_&Pack) &Clear&_)E.
destruct(YK9 s s ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo(Pack ev E))as(items&Rows&Apart).
destruct(Yg1J s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L0 items Live Rows)as(L&Common&Sub).
assert(SubGap:YgC bs pl bo tx log msg fence L item).
{ intros b len c k I Seg;refine(Gap0 b len c k _ Seg).
destruct I as[A|[A|[A|[A|[A|[A|[A|(r&Ir&Sg)]]]]]]];try solve[tauto].
do 7 right;exists r;exact(conj(proj1(Sub r Ir))Sg). }
exists ws,item,L;refine(conj Placed(conj(conj SubGap _) (conj Common Prefix))).
intros parent A r I.
assert(parent=ev)by(unfold YF in A,E;rewrite E in A;now injection A).
subst parent;exact(Apart r(proj2(Sub r I))).
Qed.
End Prefix.
End Qbk5.
Module Qbk6.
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
Import Qij Q0x Qbk4 QDc QOZ QbMY QDN Qar QT Qag QU QRo Qe5 Qf5 Qcc QaJ QbD Qap QaF QaD QaU QQ Qbk Qab QaE Qce Qao QJ QaV Qac QoF Qil QN QGf QbEw SiteTracker Qat Qae.
Import Qbk5.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh dispatcher guestAst.
Section Layout.
Context {F:Type}(s:state 64 F)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Step:=(fun x:state 64 F=>Ynj s x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Local Abbreviation opcode:=(Yi guestFn_op_selfdestruct).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YJ<=w2n tx.
Lemma Y7P(x y:state 64 F):Yln x y ->Step x ->Step y.
Proof.
intros(G&D&B&W)Old ws item L Placed Gap Seed Prefix.
destruct(Old ws item L Placed Gap Seed Prefix)as(Rows&Cache).
split.
- pose proof Rows as(prior& (rn&_&_&_&_& (hp&old&fresh&warm&H&A&Max&_) &_) &_).
refine(YwG x y hp hp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rows _ _ Before After).
+constructor;[exact H|unfold Yo;rewrite G;exact H|exact A|exact(conj(N.le_refl _)Max)|now rewrite G|now rewrite G|exact D|exact B|].
intros a End;apply W;change(w2n hp<=scratchStart)in Max;lia.
+intros;now rewrite G.
- refine(YxV ws item kb bs pl rows n bo arr tx log builder msg fence first x y _ _ D B W Cache);intros;now rewrite G.
Qed.
Lemma layout_same(x y:state 64 F):Yl y=Yl x ->Step x ->Step y.
Proof.
intros Eq;apply Y7P;apply(YfgK x x y Eq);repeat split;intros;reflexivity.
Qed.
Definition Ygu1 main(start:state 64 F)lower:Prop:=forall h site f args x body ls rt v z,reached main start opcode h ->Yl h=Yl s ->List.In f YMx ->lreach opcode h site x ->YN site f args ->Step x ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Step z.
Theorem Ygu2 main(start t:state 64 F)lower ev rec:mapped start ->Ya5 s ev rec ->reached main start YA s ->eval s Yaq=Some(ValWord(n2w 255)) ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->lower<=clock(snd(evaluate(main,start))) ->Ygu1 main start lower ->evaluate(YA,s)=(None,t) ->Step t.
Proof.
intros Map Live Site Fetch Fe Gap Lo Time Writers Call.
pose proof(path_mapped _ _ _ _ Map Site)as M.
assert(Body:forall h y r,reached main start opcode h ->Yl h=Yl s ->evaluate(opcode,h)=(r,y) ->Yaf r ->Step y).
{ intros h y r Hit Eq Run Good.
pose proof(N.le_trans _ _ _ Time(YaO _ _ _ _ Hit))as End;rewrite Run in End.
assert(Ev:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact(proj1 Live)).
refine(YgRZ h y ev Step r lower(path_mapped _ _ _ _ Map Hit)Ev Fe _ _ _ Run Good End).
- intros x z _;exact(Y7P x z).
- intros site f args x p ls rt v z Name At Here Px.
exact(Writers h site f args x p ls rt v z Hit Eq Name At Here Px).
- apply(layout_same s h Eq);intros ws item L _ _ Rows Cache;exact(conj Rows Cache). }
set(op:=255)in Fetch.
assert(Kind:List.In op Yfb7)by(right;now left).
set(Q:=fun y:state 64 F=>Step y/\YF y ev/\
FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord rec) /\Ybh y).
set(en:=YaZ s(n2w op)).
pose proof(YiN main start s t _(proj1 M)Site Fetch Call)as Dispatch.
assert(Pcl:forall x y,Yl y=Yl x ->Q x ->Q y).
{ intros x y SF(W&St).
split;[exact(layout_same x y SF W)|].
unfold YF,Ybh in*;now rewrite(f_equal(@globals 64 _)SF:globals y=globals x). }
assert(Post:forall h y r,reached main start(Yi(YuI op))h ->Yl h=Yl s ->evaluate(Yi(YuI op),h)=(r,y) ->Yaf r ->Q y).
{ intros h y r Visit Eq Eval Good.
split;[exact(Body h y r Visit Eq Eval Good)|].
destruct Live as(Ev&Cur& (w&W) &_).
pose proof(f_equal(@globals 64 _)Eq:globals h=globals s)as G.
assert(Code:code h=Yh)by(rewrite(f_equal(@code 64 _)Eq:code h=code s);exact(proj1 M)).
unfold YF in*.
assert(Keep:forall(key:mlstring)allow,List.forallb(entry_ok key allow)(functions guestAst)=true ->keeps_key key allow(Yi(YuI op))=true ->FLOOKUP(globals y)key=FLOOKUP(globals h)key).
{ intros key allow Table Ok;exact(Yar _ _ Table(Yi(YuI op),h)Code Ok r y Eval). }
split;[rewrite(Keep _ _(proj1 active_writer_table)ltac:(reflexivity));cbn[snd];rewrite G;exact Ev|].
split;[rewrite(Keep _ _(proj2 active_writer_table)ltac:(reflexivity));cbn[snd];rewrite G;exact Cur|].
exists w;rewrite(Keep _ _ empty_key_call_graph ltac:(reflexivity));cbn[snd];rewrite G;exact W. }
assert(Act:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->Q z).
{ intros z r Run Good.
assert(Hop:Ya en(strlit "op")(n2w op)).
{ unfold Ya,en,YaZ;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(YzH main start en z op _ _ ret(YUp op Kind) (YUo op Kind)(proj1 M)Hop Dispatch Run)as(h&y&val&Visit&Eq&Eval&Fin).
exact(Pcl y z Fin(Post h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YzG main start en z op _ _ exn(YUp op Kind) (YUo op Kind)(proj1 M)Hop Dispatch Run)as(h&y&Visit&Eq&Eval&Fin).
exact(Pcl y z Fin(Post h y _ Visit Eq Eval eq_refl)).
}
destruct(YaL YI YA s)as(k&W).
destruct(Yha s t _ k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- destruct(Act z _ Run Logic.I)as(Wz&Ez&_);exact(layout_same z(set_locals(locals s)z)eq_refl Wz).
- destruct(Act z _ Run eq_refl)as(Qz&Ez&Cz&Bz).
pose proof(YQ _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhz caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&last&v&_&Arg&Exec&Fin).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(YtI entry last ev rec err v Mz Bz Ez Fe Cz Lo Gap Arg Exec)as(Keys&Words).
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom&_&Be&_).
apply(layout_same last t Fin).
intros ws item L Placed Sep Seed Prefix.
destruct(layout_same z entry eq_refl Qz ws item L Placed Sep Seed Prefix)as(Rows&Cache).
split.
+apply(Yfx9 bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L Before After entry last YmF _ Rows Exec).
*intros key In;apply Keys;apply in_or_app;now left.
*intros key In;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt")).
refine(Yar key allow _(YmF,entry)(proj1 Mz)_ _ _ Exec);destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity.
*intros;apply Words;lia.
+refine(YxV ws item kb bs pl rows n bo arr tx log builder msg fence first entry last _ _ Dom Be _ Cache).
*intros key I;apply Keys;apply in_or_app;now left.
*exact(Yar _ _(proj1 ws_pointer_after_init) (Yi guestFn_frame_exception,entry)(proj1 Mz)eq_refl _ _ Exec).
*intros;apply Words;lia.
Qed.
End Layout.
End Qbk6.
Module Qbk7.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjh Qbe Qjt Qbk4 Qbk6 QbXn QfM QbcL QbTk Qyq QiA Qar QT QU Qan QZ Qaj QaD QgB QQ QbO Qab Qai Qao QJ QaV Qaa QN SiteTracker QG Qad.
Import Qbk5.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yi guestFn_op_selfdestruct).
Theorem Ygu3 input ctxt s0 k sys(en z o:S)ret lower kb bs pl rows n bo arr tx log buf address msg fence first lo target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=fun x:S=>Ynj o x bs pl rows n bo arr tx log buf address msg fence first lo kb in
reached QG.entry_call start main sys ->reached main sys(Yi guestFn_is_account_alive)en ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->YdR en bs pl rows n bo arr tx log builder msg fence first ->Ya en(strlit "addr")target ->(w2n Yz<=w2n target/\w2n target+20<=dimword 64) ->C en ->evaluate(Yi guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->C z.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Layout Ix Addr Mode Live Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
rewrite evaluate_eqn in Run;cbn[Yi body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as<-.
assert(Fn:FLOOKUP Yh(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yi guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Enter with QJ.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached main sys(Yi guestFn_get_account_optional)x)by(eapply reached_child;[exact Visit|cbn[Yi body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yi guestFn_get_account_optional)in Run end.
destruct(evaluate(Yi guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_&&_)%bool in Run;[|discriminate Run].
pose proof(YaO _ _ _ _ At)as T;rewrite B in T;cbn[snd]in T.
pose proof(Yis en x bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
destruct(Yf5 x bs tx target(proj2(proj2 I))(or_introl Mode))as(Kp&Kb).
assert(Mid:C y).
{ intros ws item L Placed Gap Seed Prefix.
destruct(layout_same o bs pl rows n bo arr tx log buf address msg fence first lo kb Before After en x eq_refl Live
ws item L Placed Gap Seed Prefix)as(Rows&Cache).
destruct Layout as(w&row&_&Work&_&_&_&Original&_).
destruct(live_cache_unique o ws item w row(proj1 Prefix)(proj1 Original))as(-> & ->).
split.
- exact(YgJl input ctxt s0 k x y _ lower bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L
D(Yn _ _ _ _ _ _ Sys At)U P B ltac:(lia)Sponge Before After target Kp Kb eq_refl Rows).
- exact(Ygc6 input ctxt s0 k sys x y _ lower ws item kb bs pl rows n bo arr tx log builder msg fence first
D Sys At U P B ltac:(lia)Work Sponge target Kp Kb eq_refl Cache). }
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YQ _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(Ydq _(YbV 12)_ Check u last _(proj1 My)Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom&_&Byte&_).
apply(Y7P o bs pl rows n bo arr tx log buf address msg fence first lo kb Before After y _);[|exact Mid].
refine(conj(f_equal snd Data)(conj Dom(conj Byte _))).
intros q _;exact(f_equal(fun g=>fst g q)Data).
Qed.
Theorem Ygu4 input ctxt s0 k sys(h x z o:S)root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=fun y:S=>Ynj o y bs pl rows n bo arr tx log buf address msg fence first lo kb in
reached QG.entry_call start main sys ->reached main sys opcode h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->mapped h ->Ycd o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->lreach opcode h site x ->YN site(strlit "is_account_alive")args ->QJ.entry_call x(strlit "is_account_alive")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->C x ->C z.
Proof.
intros D start main builder C Sys Hit U P Time Sponge Before After Layout M B At Here En Run Old.
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Into.
destruct(YTw h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B Sponge At Here)as(Ix&Addr& ->).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yh(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yi guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in*end.
destruct(YaN _ _ _(proj1 B))as((Fr&_&_) &_).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yz<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yz)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
exact(Ygu3 input ctxt s0 k sys y z o v lower kb bs pl rows n bo arr tx log buf address msg fence first lo(ev+n2w 240)%w
D Sys(Yn _ _ _ _ _ _ Hit Into)U P Time Sponge Before After Layout(Yis x y bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)eq_refl(conj Hi Fit) (layout_same o bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x y eq_refl Old)Run).
Qed.
End Qbk7.
Module Qbk8.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjh Qjt QbMX Qhe Qbk4 Qbk6 QbhM QbVB QfM QHV Qee Qb6 QbjO QbjP Qyq QiA Qar QT QU Qan Qaj QaD QgB QQ Qa6 Qab Qai Qao QJ Qac Qaa QN SiteTracker QG.
Import Qbk5.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yi guestFn_op_selfdestruct).
Theorem Ygu5 input ctxt s0 k sys(h x z o:S)root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=fun y:S=>Ynj o y bs pl rows n bo arr tx log buf address msg fence first lo kb in
reached QG.entry_call start main sys ->reached main sys opcode h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->mapped h ->Ycd o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->Yl h=Yl o ->YcB bs tx msg fence first o ev ->Yak bs tx ->lreach opcode h site x ->YN site(strlit "get_account")args ->QJ.entry_call x(strlit "get_account")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->C x ->C z.
Proof.
intros D start main builder C Sys Hit U P Time Sponge Before After Layout M B Eq Loc Order At Here En Run Bound Old.
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Into.
destruct(YgpK input ctxt s0 k h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower body ls rt v z
D(Yn _ _ _ _ _ _ Sys Hit)U P M Eq B Loc Sponge Order At Here En Run Bound)as(key&Key&Ix&Addr& ->).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in*end.
pose proof(Yn _ _ _ _ _ _ Hit Into)as Path.
pose proof(Yis x y bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
assert(A:Ya y(strlit "addr")key)by reflexivity.
intros ws item items Placed Gap Seed Prefix.
destruct(layout_same o bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x y eq_refl Old
ws item items Placed Gap Seed Prefix)as(Rows&Cache).
destruct Layout as(w&row&_&Work&_&_&_&Original&_).
destruct(live_cache_unique o ws item w row(proj1 Prefix)(proj1 Original))as(-> & ->).
destruct Key as[Sep|New].
- assert(Mode:Yd6 y bs tx key).
{ destruct Sep as[Low|Hi];[exact(YoS y bs pl rows n bo arr tx log builder msg fence first key I Low)|now left]. }
destruct(Yf5 y bs tx key(proj2(proj2 I))Mode)as(Kp&Kb).
split.
+exact(YgLt input ctxt s0 k y z v lower bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items
D(Yn _ _ _ _ _ _ Sys Path)U P Run Bound Sponge Before After key Kp Kb A Rows).
+exact(Yfx5 input ctxt s0 k sys y z v lower ws item kb bs pl rows n bo arr tx log builder msg fence first
D Sys Path U P Run Bound Work Sponge key Kp Kb A Cache).
- assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(Ylf y bs tx msg fence first key(Yca x y _ _ _ _ _ _(Ya4 x y _ _ _ _ _ eq_refl)New)(proj2(proj2 I)))as(Tx&Bl).
split.
+exact(Ygsn input ctxt s0 k lower sys y z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items key v
D M0 Sys Path U P Rows Before After Sponge Tx Bl A Run Bound).
+exact(Ygsm input ctxt s0 k lower sys y z ws item kb bs pl rows n bo arr tx log builder msg fence first key v
D M0 Sys Path U P Cache Work Sponge Tx Bl A Run Bound).
Qed.
End Qbk8.
Module Qbk9.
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
Import Qjt QbVN Qbk4 Qbk6 QbXn QbVJ Qar QY QT QU Qcx QZ QaD QQ QbO Qab Qao QJ Ql9 QN Qas SiteTracker Qad.
Import Qbk5.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yh guestAst evaluate.
Import extra.
Import alignment.
Section Warm.
Context {F:Type}(o:state 64 F)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Step:=(fun x:state 64 F=>Ynj o x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Local Abbreviation opcode:=(Yi guestFn_op_selfdestruct).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YJ<=w2n tx.
Lemma Ygu6(h x z:state 64 F)root stack ev rec tail l a b site args body ls rt v:mapped h ->Ycd o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->lreach opcode h site x ->YN site(strlit "warm_address")args ->QJ.entry_call x(strlit "warm_address")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->Step x ->Step z.
Proof.
intros M B At Here En Run Old.
destruct(destruct_warm_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B At Here)as(Bx&Addr& ->).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yh(strlit "warm_address")=Some([(strlit "addr",One)],(Yi guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in*end.
pose proof(Ygc o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Bx)as(N&Ix&LF&LH).
destruct(YaN _ _ _ N)as((Fr&_&_) &_).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yz<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yz)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
pose proof LF as((Act&_) &RM& (fl&Rows) &Links).
pose proof RM as(hp&old&fresh&warm&Lay).
pose proof Lay as(Hp&Al&Lim&_).
pose proof(YxR y bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA&_&Bytes&_&Row&_&_).
assert(S168:Yj y ev 168=Word(Yx a))by(rewrite TA;apply Ybp).
assert(S152:Yj y msg 152=Word(Yx a))by(rewrite TA,(proj1 Links);apply Ybp).
assert(Key:Ya y(strlit "addr")(ev+n2w 240)%w)by reflexivity.
intros ws item items Placed Gap Seed Prefix.
destruct(layout_same o bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x y eq_refl Old
ws item items Placed Gap Seed Prefix)as(Rs&Cs).
split.
- exact(warm_address_rows y z ev a hp _ v bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items
Fr Mx Act S168 Row Hp Lim Key Run S152 Hi ltac:(rewrite Bytes;exact Fit)Before After Rs).
- exact(YgME y z ev bs pl rows n bo arr tx log builder msg fence first ws item kb hp a _ v
Fr Row Hp Al Lim Bytes Hi Fit Cs Mx Act S168 S152 Key Run).
Qed.
End Warm.
End Qbk9.
Module QD4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import alignment.
Import extra.
Import QaA Qij QlS QcI Qjp Qbji Qbjl Qbiu Qb8d QbTf QbNG QY QT Qag QU QBg QOo QIS QLu QGl Qr8 QZ QaD QaH Qd6 QQ QgH Qab QJ Qb9 QWM Qbh QaI QN Qaq Qas QG QaQ Qae Qcp Qad QMj.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
 
Definition YtZ(log:word 64)L item:=Yaw(fun b len=>(b=log/\len=YJ) \/exists r,List.In r L/\YZ r b len)item.
Lemma Ygu7 bs pl bo tx log msg fence L item:YgC bs pl bo tx log msg fence L item ->YtZ log L item.
Proof.
intros Gap b len c k[J|I];apply(Gap b len c k);[do 3 right;left;exact J|do 7 right;exact I].
Qed.
Lemma Ygu8 {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hq o2 f2 w2 ws item kb:YbG s ws item kb bs pl rows n bo arr tx log builder msg fence first ->Ygq s bs pl rows n bo arr tx log builder msg fence first hq o2 f2 w2 ->forall r,List.In r((o2++f2)++w2) ->forall b len c k,YZ r b len ->YZ item c k ->YV b len c k.
Proof.
intros(_&_&_&hp&old&fresh&warm&Lay&Sep)Lay2 r I b len c k Sg Seg.
pose proof Lay as(_&_&_&_&_&_&_&_&_&_&Bl&Tl&Wl&Gr&_).
pose proof Lay2 as(_&_&_&_&_&_&_&_&_&_&Bo&To&Wo&Gr2&_).
assert(RdA:forall x,List.In x((old++fresh)++warm) ->Ybd s hp x)by(intros x J;exact(proj1(proj1 Gr x J))).
assert(RdB:forall x,List.In x((o2++f2)++w2) ->Ybd s hq x)by(intros x J;exact(proj1(proj1 Gr2 x J))).
assert(Eo:o2=old)by(apply(Yye s bs _ hq hp o2 old Bo Bl);intros x J;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;left;exact J).
assert(Ef:f2=fresh)by(apply(Yye s tx _ hq hp f2 fresh To Tl);intros x J;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;right;exact J).
assert(Ew:w2=warm)by(apply(Yye s msg _ hq hp w2 warm Wo Wl);intros x J;[apply RdB|apply RdA];apply in_or_app;right;exact J).
subst o2 f2 w2.
pose proof(Sep r I c k b len(or_intror Seg)Sg)as Away.
unfold YV in*;tauto.
Qed.
 
Lemma Ygu9 {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm items ws item kb:let owns:=Ymu ws item bs pl rows n bo arr tx log builder fence first in
YbG s ws item kb bs pl rows n bo arr tx log builder msg fence first ->88<=w2n ws ->w2n ws+40<=w2n bs ->YtZ log items item ->Yum s bs pl rows n bo arr tx log builder msg fence first items ->Ygq s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->Yc1 s hp owns(items++(old++fresh)++warm) /\
(forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
Proof.
intros owns C Low Span Gap Ext Lay.
destruct(Ext hp old fresh warm Lay)as((Items&Pair) &_).
split.
- split;[|exact Pair].
intros q I;destruct(Items q I)as(R&A);split;[exact R|].
intros b len c k[Orig|[(-> & ->)|S]]Seg.
+exact(A b len c k Orig Seg).
+assert(Early:YS bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))by(left;left;right;right;right;right;right;split;reflexivity).
specialize(A _ _ _ _ Early Seg);unfold YV in*;change(w2n(n2w 88:word 64))with 88 in A;lia.
+assert(Away:YV c k b len).
{ apply List.in_app_or in I as[Inner|Rest].
- apply(Gap c k b len);[right;exists q;auto|exact S].
- apply(Ygu8 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ws item kb C Lay q Rest c k b len Seg S). }
unfold YV in*;tauto.
- pose proof Lay as(H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
pose proof(proj1 C)as(h&P&_&_&Base&Ready).
unfold Yo in H;rewrite P in H;injection H as<-.
intros b len[I|I];[exact(Bounds b len I)|exact(Yk3 s h ws item Base Ready b len I)].
Qed.
Theorem YguA {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm top next updated ws item kb prior:let full:=Ymu ws item bs pl rows n bo arr tx log builder fence first in
let owns:=YS bs pl rows n bo arr tx log builder fence first in
let items:=(old++fresh)++warm in
Ygq s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->YbG s ws item kb bs pl rows n bo arr tx log builder msg fence first ->88<=w2n ws ->w2n ws+40<=w2n bs ->YtZ log prior item ->Yao t bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->memaddrs t=memaddrs s ->be t=be s ->w2n hp<=w2n top ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yo t top ->
(forall b len a,full b len ->YV b len log YJ ->YB b len a ->memory t a=memory s a) ->Yc1 t top full(next++updated) ->
(forall m,List.In m items ->exists q,List.In q updated/\Yx q=Yx m) ->
(forall r m,List.In r next ->List.In m items ->Yx r<>Yx m) ->YbG t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros full owns items Lay Cache Low Span Gap(h&os&fs&warm2&Post)Ws D B Grow Before After Pt Hold Group Cover Ne.
assert(Keep:forall b len a,owns b len ->YV b len log YJ ->YB b len a ->memory t a=memory s a)by(intros b len a I;exact(Hold b len a(or_introl I))).
pose proof Lay as(_&_&_&_&Tx&Fm&Mf&Fh&_&_&Bl&Tl&Wl&_).
pose proof Post as(Ph&_&_&_&_&_&_&_&_&_&Bo&To&Wo&Gr&_).
unfold Yo in Pt,Ph;rewrite Pt in Ph;injection Ph as<-.
assert(Cells:forall o spec,List.In spec(owner_rows o) ->Yj t(owner_record o bs tx msg)(record_offset spec)=Yj s(owner_record o bs tx msg)(record_offset spec)).
{ intros o spec I;pose proof(YeXS o spec I)as Fit.
pose proof(w2n_lt hp);unfold Yj;destruct o;cbn[owner_record]in*.
- apply(Keep bs 80);[left;left;left;split;reflexivity|left;exact Before|].
unfold YB;rewrite Yq by lia;lia.
- apply(Keep tx 72);[left;right;split;reflexivity|right;exact After|].
unfold YB;rewrite Yq by lia;lia.
- apply(Keep fence(w2n first-w2n fence));[right;split;reflexivity|right;lia|].
unfold YB;rewrite Yq by lia;lia. }
assert(From:forall q,List.In q((os++fs)++warm2) ->exists m,List.In m items/\Yx q=Yx m).
{ intros q I;apply List.in_app_or in I as[I|I].
- apply List.in_app_or in I as[I|I].
+destruct(Yf0P s t bs _ _ _ Bl Bo(Cells block_fields)q I)as(m&Im&E).
exists m;split;[apply List.in_or_app;left;apply List.in_or_app;left;exact Im|exact E].
+destruct(Yf0P s t tx _ _ _ Tl To(Cells transaction_fields)q I)as(m&Im&E).
exists m;split;[apply List.in_or_app;left;apply List.in_or_app;right;exact Im|exact E].
- destruct(Yf0P s t msg _ _ _ Wl Wo(Cells warm_fields)q I)as(m&Im&E).
exists m;split;[apply List.in_or_app;right;exact Im|exact E]. }
destruct Cache as((h&H&A&Cap&Base&Ready) &Key&Buf&_).
pose proof(proj1 Lay)as P.
unfold Yo in H,P;rewrite P in H;injection H as<-.
split.
- exists top;split;[exact Pt|].
pose proof Post as(_&Al&Max&_).
refine(conj Al(conj Max(conj Base _))).
refine(Yiz s t hp top ws item Ready Grow Ws D B _).
intros b len a Reg Cell;apply(Hold b len a(or_intror Reg));[|exact Cell].
destruct Reg as[(-> & ->)|Seg];[left;lia|].
pose proof(Gap log YJ b len ltac:(tauto)Seg);unfold YV in*;tauto.
- split;[exact Key|split;[exact Buf|]].
exists top,os,fs,warm2;split;[exact Post|].
intros q I b len c k Reg Seg.
destruct(From q I)as(m&Im&E);destruct(Cover m Im)as(r&Ir&Eq).
assert(Ir':List.In r(next++updated))by(apply List.in_or_app;right;exact Ir).
pose proof(Ya8 t top top q r(proj1(proj1 Gr q I))(proj1(proj1 Group r Ir'))(eq_trans E(eq_sym Eq)))as ->.
exact(proj2(proj1 Group r Ir')b len c k(or_intror Reg)Seg).
Qed.
Local Abbreviation js:=(Yi guestFn_jset).
Theorem YguB {F}(s t:state 64 F)hp log target key val ret owns peers:mapped s ->Yo s hp ->w2n hp<=w2n Yz ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->YaP s hp target ->YzJ s hp target key ->Ya s(strlit "t")(Yx target) ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->Yc1 s hp owns(target::peers) ->
(forall q,List.In q peers ->Yx target<>Yx q) ->
(forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->owns log YJ ->evaluate(js,s)=(Some(panSem.Return ret),t) ->exists top row,Yo t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yz/\
Yx row=Yx target/\Yau row=Yau target/\
YaP t top row/\Yc1 t top owns(row::peers) /\
(forall b len a,owns b len ->YV b len log YJ ->YB b len a ->memory t a=memory s a) /\
(forall q b len a,List.In q peers ->YZ q b len ->YB b len a ->memory t a=memory s a).
Proof.
intros M H Fit J Cap Tr Q T K V Group Ne Bounds Log Run.
pose proof(proj2(proj1 Group target(or_introl eq_refl)))as Safe.
assert(Away:Yaw(fun b n=>b=log/\n=YJ)target).
{ intros b n c k[-> ->]D;exact(Safe _ _ _ _ Log D). }
destruct(Bounds _ _ Log)as(_&_&End).
destruct(YgtN s t hp log target key val ret Tr H Fit ltac:(pose proof(w2n_lt hp);lia)J Cap Away Q M T K V Run)as(top&row&P&A&Grow&Id&Width&Done&Apart&Keep).
assert(Each:forall q b len,List.In q peers ->YZ q b len ->
(88<=w2n b/\24<=len/\w2n b+len<=w2n hp) /\YV b len log YJ/\
Yaw(fun c k=>c=b/\k=len)target).
{ intros q b len I Seg.
destruct(proj1 Group q(or_intror I))as((Base&W&Wide&Rep) &Gap).
split;[exact(Ycw s hp _ _ _ _ Rep Base Wide b len Seg)|].
split;[specialize(Gap _ _ _ _ Log Seg);unfold YV in*;tauto|].
intros x n c k[-> ->]D;exact(proj2 Group target q(or_introl eq_refl)(or_intror I)(Ne q I)b len c k Seg D). }
assert(Peers:forall q b len a,List.In q peers ->YZ q b len ->YB b len a ->memory t a=memory s a).
{ intros q b len a I Seg W;destruct(Each q b len I Seg)as((L&N&E) &Gap&S);exact(Keep b len a L N E Gap S W). }
exists top,row;refine(conj P(conj A(conj Grow(conj Id(conj Width(conj Done(conj _(conj _ Peers)))))))).
- apply YeZM.
+destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
exact(YkI s t hp top owns peers(YwW s hp owns(target::peers)peers(fun q I=>or_intror I)Group)(proj1 Grow)D B Peers).
+exact(proj1 Done).
+intros b n c k O D.
refine(Apart b n(proj2(proj2(Bounds _ _ O)))_ b n c k(conj eq_refl eq_refl)D).
intros x m d l[-> ->]S;exact(Safe _ _ _ _ O S).
+intros q I _.
assert(Gap:Yaw(YZ q)row).
{ intros b n c k Seg D;destruct(Each q b n I Seg)as((_&_&E) &_&S).
exact(Apart b n E S b n c k(conj eq_refl eq_refl)D). }
exact(conj Gap(apart_sym q row Gap)).
- intros b len a O Gap W;destruct(Bounds _ _ O)as(L&N&E).
refine(Keep b len a L N E Gap _ W);intros x m c k[-> ->]S;exact(Safe _ _ _ _ O S).
Qed.
Theorem YguC {F}(start s t:state 64 F)off tab key value ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ws item kb:mapped start ->w2n bs+80<=w2n log ->88<=w2n log ->w2n log+YJ<=w2n tx ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->List.In off[16;48;64] ->Yan s tx off tab ->Ybw s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->88<=w2n ws ->w2n ws+40<=w2n bs ->YbG s ws item kb bs pl rows n bo arr tx log builder msg fence first ->YtZ log L item ->Yao t bs pl rows n bo arr tx log builder msg fence first ->Ya s(strlit "value")value ->reached QG.entry_call start(Yi guestFn_jset)s ->evaluate(Yi guestFn_jset,s)=(Some(panSem.Return ret),t) ->
(forall hp r,Yo s hp ->Yx r=tab ->YaP s hp r ->YzJ s hp r key) ->YbG t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Before Low After T K Ioff Slot(prior& (rn&N&_&D&_& (hp&old&fresh&warm&Lay) &O&Ext&_) &_)Base Span Cache Gap RM V At Run Q.
pose proof Lay as(H&Al&Fit&_&_&_&_&_&_&_&_&Tx&_).
destruct D as(_&_&_&_&_&_& (_&_&_&_&_&_&J&Cap&_) &_).
destruct(O hp rn H N off Ioff)as(r&Sr&Tr&_).
assert(Ar:Yx r=tab)by(rewrite(proj2 Slot)in Sr;injection Sr;auto).
subst tab.
destruct(Ygu9 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L ws item kb Cache Base Span Gap Ext Lay)as(Gr&Bounds).
pose proof(proj2(Ext hp old fresh warm Lay))as Ne.
pose proof(Y3M s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm off r Lay Ioff Sr Tr)as Ir.
set(active:=(old++fresh)++warm)in*.
set(rest:=YSM r active).
set(owns:=Ymu ws item bs pl rows n bo arr tx log builder fence first).
assert(Log:owns log YJ)by(left;left;left;right;right;right;left;right;split;reflexivity).
assert(Group:Yc1 s hp owns(r::(L++rest))).
{ apply(YwW s hp owns(L++active));[|exact Gr].
intros q[<-|I];apply List.in_or_app;[right;exact Ir|].
apply List.in_app_or in I as[I|I];[left;exact I|right;exact(proj1(proj1(YrU _ _ _)I))]. }
assert(Diff:forall q,List.In q(L++rest) ->Yx r<>Yx q).
{ intros q I;apply List.in_app_or in I as[I|I];[exact(not_eq_sym(Ne q r I Ir))|exact(not_eq_sym(proj2(proj1(YrU _ _ _)I)))]. }
assert(Post:forall top row,Yo t top ->w2n hp<=w2n top ->Yx row=Yx r ->Yc1 t top owns(row::(L++rest)) ->
(forall b len a,owns b len ->YV b len log YJ ->YB b len a ->memory t a=memory s a) ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->memaddrs t=memaddrs s ->be t=be s ->YbG t ws item kb bs pl rows n bo arr tx log builder msg fence first).
{ intros top row Pt Grow Id Gt Keep Ws Dom Byte.
assert(Cover:forall m,List.In m active ->exists q,List.In q(row::rest) /\Yx q=Yx m).
{ intros m I;destruct(classic(Yx m=Yx r))as[E|E].
- exists row;split;[left;reflexivity|congruence].
- exists m;split;[right;apply YrU;auto|reflexivity]. }
assert(G:Yc1 t top owns(L++row::rest)).
{ apply(YwW t top owns(row::(L++rest)));[|exact Gt].
intros q I;apply List.in_app_or in I as[I|[<-|I]];[right;apply List.in_or_app;left;exact I|left;reflexivity|right;apply List.in_or_app;right;exact I]. }
exact(YguA s t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm top L(row::rest)ws item kb L
Lay Cache Base Span Gap RM Ws Dom Byte Grow Before After Pt Keep G Cover Ne). }
pose proof(Q hp r H eq_refl Tr)as Query.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YguB s t hp log r key value ret owns(L++rest)Ms H Fit J Cap Tr Query T K V Group Diff Bounds Log Run)as(top&row&Pt&_&Grow&Id&_&_&Gt&Keep&_).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exact(Post top row Pt(proj1 Grow)Id Gt Keep(Yar _ _(proj1 ws_pointer_after_init) (Yi guestFn_jset,s)(proj1 Ms)eq_refl _ _ Run)Dom Byte).
Qed.
Theorem YguD {F}(start s t:state 64 F)off tab key value ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ws item kb:let Rows:=fun x:state 64 F=>Ybw x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
let Cache:=fun x:state 64 F=>YbG x ws item kb bs pl rows n bo arr tx log builder msg fence first in
mapped start ->w2n bs+80<=w2n log ->88<=w2n log ->w2n log+YJ<=w2n tx ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->List.In off[16;48;64] ->Yan s tx off tab ->Rows s ->88<=w2n ws ->w2n ws+40<=w2n bs ->Cache s ->YtZ log L item ->reached QG.entry_call start(Yi guestFn_jset)s ->evaluate(Yi guestFn_jset,s)=(Some(panSem.Return ret),t) ->w2n log+YJ<=w2n tab ->
(forall hp r,Yo s hp ->Yx r=tab ->YaP s hp r ->YYu hp r key) ->Rows t/\Cache t/\
(forall b len a,YS bs pl rows n bo arr tx log builder fence first b len ->YB b len a ->~(w2n log<=w2n a<w2n log+YJ) ->memory t a=memory s a).
Proof.
intros Rows Cache M Before Low After T K V Off Slot R Base Span C Gap Site Run Floor Q.
destruct(Ygs4 start s t off tab key value ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L
M ltac:(lia)Low Before After Site Run T K V Off Slot R Floor Q)as(Rt&Keep).
pose proof Rt as(_& (_&_&_&_&_&RM&_) &_).
refine(conj Rt(conj _ Keep)).
refine(YguC start s t off tab key value ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ws item kb
M Before Low After T K Off Slot R Base Span C Gap RM V Site Run _).
intros hp r H A Tr;destruct(Q hp r H A Tr)as[High|Res];[now right|left;now right].
Qed.
End QD4.
Module QmR.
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
Import QkL QbZc Qb6 QY Qsq Qm5 Q2A QeI Qb9 QWp QnS QaI QaR Qas QaQ Qae Qbq QaW.
Open Scope N_scope.
 
Definition YiO {F}(x:state 64 F)bs tx msg fence first ca:Prop:=aligned 3 ca/\
exists owns,Y7 x bs tx msg fence first owns/\owns ca 24.
Section Keys.
Context {F:Type}(x y:state 64 F)(bs tx msg fence first ca:word 64).
Local Abbreviation Key:=(fun z=>YiO z bs tx msg fence first ca).
Lemma Yqv:Yb8 x y bs tx msg fence first ->Key x ->Key y.
Proof.
intros Pass(Al&owns&R&Own);split;[exact Al|exists owns;auto].
Qed.
Lemma YguE:Key x ->YbZ x bs tx ->Ye6 x tx 8 20 ca/\Ye6 x bs 72 20 ca.
Proof. intros(Al&R)Ix;exact(YUH x bs tx msg fence first ca R Al Ix). Qed.
 
Lemma YguF spec hp row:Key x ->List.In spec tx_rows ->record_key_size spec=20 ->Yj x tx(record_offset spec)=panSem.Word(Yx row) ->Yo x hp ->Ybd x hp row ->YIZ hp row ca.
Proof.
intros(Al&owns& (top&old&fresh&warm&Ptr&_&_&_&_&_&_&_&_&_&_&T&_&Group&_&Bounds) &Own)Member Size Slot H Ready.
pose proof(Yc3 x hp top H Ptr)as Eq;subst top.
destruct(Ybn x tx tx_rows fresh spec T Member)as(pre&actual&post&Ord& (Field&Bytes&_)).
assert(I:List.In actual((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Ord;apply in_elt).
destruct(proj1 Group actual I)as(R&Apart).
assert(Eq:row=actual)by(apply(Ya8 x hp hp row actual Ready R);pose proof(proj2 Field)as B;rewrite Slot in B;now injection B).
subst actual;destruct(Bounds ca 24 Own)as(_&_&End).
refine(YeeK hp row ca 3 Al ltac:(lia)End _).
intros b len c n[-> ->]Seg;exact(Apart ca 24 c n Own Seg).
Qed.
End Keys.
End QmR.
Module QJj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import alignment.
Import extra.
Import QaA Qjp Qhe QD4 Qee QbNG QY QT QFQ QFt QU Qsq Qr8 QaD QQ Qab QJ Qb9 QtF Qaa QN Qaq Qas QG QaQ Qea Qbq QaW Qm5 QmR.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:= (Yi guestFn_modify_state_commit).
Local Abbreviation jset:= (Yi guestFn_jset).
Local Definition spec:=Build_record_table 16 20 24 32.
Lemma YLg bs tx msg fence first(s:S)key:Ycv bs tx msg fence first s key ->YcL bs key \/YiO s bs tx msg fence first key.
Proof. intros[K|(Al&_&O)];[now left|right;exact(conj Al O)]. Qed.
Theorem YguG(start en s t:S)ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ws item kb key:let Rows:=fun x:S=>Ybw x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
let Cache:=fun x:S=>YbG x ws item kb bs pl rows n bo arr tx log builder msg fence first in
mapped start ->w2n bs+80<=w2n log ->88<=w2n log ->w2n log+YJ<=w2n tx ->reached QG.entry_call start commit en ->Ya en(strlit "addr")key ->reached commit en jset s ->evaluate(jset,s)=(Some(panSem.Return ret),t) ->Yb1 s tx ->(YcL bs key \/YiO s bs tx msg fence first key) ->Rows s ->88<=w2n ws ->w2n ws+40<=w2n bs ->Cache s ->YtZ log L item ->Rows t/\Cache t/\
(forall b len a,YS bs pl rows n bo arr tx log builder fence first b len ->YB b len a ->~(w2n log<=w2n a<w2n log+YJ) ->memory t a=memory s a).
Proof.
intros Rows Cache M Before Low After At Addr Site Run Fields Read R Base Span C Gap.
pose proof R as(_& (_&_&_&_&_& (hp&old&fresh&warm&Lay) &_) &_).
pose proof Lay as(H&Al&_&_&_&_&_&_&_&Ts&_&Bind&_&Gr&_).
pose proof(proj1(path_mapped _ _ _ _ M At))as Code.
destruct(YyK en s tx Code Site Ts)as(tab&arg&value&Dom&Slot&T&K&V).
pose proof(Yx8 en s key Code Addr Site)as Exact.
change(FLOOKUP(locals s)(strlit "key")=Some(ValWord key))in Exact.
assert(arg=key)by(unfold Ya in K;rewrite Exact in K;now injection K).
subst arg.
assert(Member:List.In spec tx_rows)by(right;now left).
pose proof(Fields spec tab Member Slot)as Bound.
refine(YguD start s t 16 tab key value ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ws item kb
M Before Low After T K V(or_introl eq_refl) (conj Dom Slot)R Base Span C Gap(Yn _ _ _ _ _ _ At Site)Run ltac:(lia)_).
intros top r P Id Tr.
pose proof(Yc3 s hp top H P)as Eq;subst top.
subst tab.
destruct Read as[Sep|Created].
2:{ right;exact(YguF s bs tx msg fence first key spec hp r Created Member eq_refl Slot H(proj1 Tr)). }
destruct(Ybn s tx tx_rows fresh spec Bind Member)as(pre&actual&post&Ord& (Field&Bytes&_)).
assert(I:List.In actual((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Ord;apply in_elt).
assert(r=actual)by(apply(Ya8 s hp hp r actual(proj1 Tr)(proj1(proj1 Gr actual I)));pose proof(proj2 Field)as B;change(Yj s tx 16=Word(Yx actual))in B;rewrite Slot in B;now injection B).
subst actual;change(Yau r=20)in Bytes.
destruct Sep as[Small|High].
- right;pose proof Tr as((_&_&_&_&_&_&_&End&pos&_&_&_&Layout&_) &_).
assert(SmallKey:w2n key+Yau r+7<=w2n(Yx r))by lia.
exact(proj2(YdCt s(Yx r)hp _ _ _ pos _ key _ _ Layout End Al(or_introl SmallKey))).
- left;rewrite Bytes;exact High.
Qed.
Theorem YguH(start en s t:S)ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ws item kb key:let Rows:=fun x:S=>Ybw x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
let Cache:=fun x:S=>YbG x ws item kb bs pl rows n bo arr tx log builder msg fence first in
mapped start ->w2n bs+80<=w2n log ->88<=w2n log ->w2n log+YJ<=w2n tx ->reached QG.entry_call start commit en ->Ya en(strlit "addr")key ->reached commit en jset s ->evaluate(jset,s)=(Some(panSem.Return ret),t) ->Yb1 s tx ->Ycv bs tx msg fence first s key ->Rows s ->88<=w2n ws ->w2n ws+40<=w2n bs ->Cache s ->YgC bs pl bo tx log msg fence L item ->Rows t/\Cache t/\
(forall b len a,YS bs pl rows n bo arr tx log builder fence first b len ->YB b len a ->~(w2n log<=w2n a<w2n log+YJ) ->memory t a=memory s a).
Proof.
intros Rows Cache M Before Low After At Addr Site Run Fields Read R Base Span C Gap.
exact(YguG start en s t ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ws item kb key
M Before Low After At Addr Site Run Fields(YLg _ _ _ _ _ _ _ Read)R Base Span C(Ygu7 bs pl bo tx log msg fence L item Gap)).
Qed.
End QJj.
Module QbkA.
Import alignment.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaA Qbd QcK Qa9 Qbh QaI QN Qaq Qas Qae Qbq QaW Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yh.
Import lemmas.
Definition YguI {F}(s t:state 64 F)bs tx msg hp owns:=
(forall addr,YB bs 80 addr \/YB tx 72 addr \/YB msg 176 addr ->memory t addr=memory s addr) /\
forall old fresh warm,List.Forall2(YaR s bs)(block_rows++[YaF])old ->List.Forall2(YaR s tx)tx_rows fresh ->List.Forall2(YaR s msg)message_access_rows warm ->Yc1 s hp owns((old++fresh)++warm) ->forall r b n addr,List.In r((old++fresh)++warm) ->YZ r b n ->YB b n addr ->memory t addr=memory s addr.
Lemma YguJ {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:Yao s bs pl rows n bo arr tx log builder msg fence first ->Yo s hp ->Yo t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yz ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->YguI s t bs tx msg hp(YS bs pl rows n bo arr tx log builder fence first) ->Yao t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros(h&old&fresh&warm&H&Ah&Hi&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds)Ptr Stop Al Span BG TG Dom Byte(Keep&Group).
unfold Yo in H;rewrite Ptr in H;injection H as<-.
exists stop,old,fresh,warm;split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;left;split;lia]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(YiG _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;right;left;split;lia]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;right;right;split;lia]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
*split;[|split;[exact Unique|intros b len O;specialize(Bounds b len O);lia]].
exact(YkI s t hp stop _ _ Gr(proj1 Span)Dom Byte(Group old fresh warm Block Tx Warm Gr)).
Qed.
End QbkA.
Module QbkB.
Import alignment.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaA Qbd QcK Qa9 Qbh QaI QN Qaq Qas Qae Qbq QaW Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yh.
Import lemmas.
Import QaQ QbkA QhF Qb5 Qb9 Qby Qap QZ QY.
Import List.
Import ListNotations.
Import Ql7 Qbo QaH Qm3.
Definition YIq {F}(s t:state 64 F)msg:=memaddrs t=memaddrs s/\be t=be s/\
(forall i,i=152 \/i=160 ->Yj t msg i=Yj s msg i) /\
forall hp,Yo s hp ->exists stop,Yo t stop/\w2n hp<=w2n stop/\
forall ws,List.Forall2(YaR s msg)message_access_rows ws ->
(forall r,List.In r ws ->Ybd s hp r) ->forall r,List.In r ws ->forall b len a,YZ r b len ->YB b len a ->memory t a=memory s a.
Lemma YOg {F}(s t u:state 64 F)msg:YIq s t msg ->YIq t u msg ->YIq s u msg.
Proof.
intros(D&B&H&A)(E&C&J&W).
refine(conj(eq_trans E D)(conj(eq_trans C B)(conj(fun i I=>eq_trans(J i I)(H i I))_))).
intros hp P;destruct(A hp P)as(top&Pt&Le&Keep);destruct(W top Pt)as(stop&Ps&Le' &Last).
exists stop;split;[exact Ps|split;[lia|]].
intros ws Rows Live.
specialize(Keep ws Rows Live).
assert(Rows':List.Forall2(YaR t msg)message_access_rows ws).
{ inversion Rows as[|? a ? ? Ha Tail];subst;inversion Tail as[|? b ? ? Hb End];subst;inversion End;subst.
constructor;[|constructor;[|constructor]];unfold YaR,Yan in*;rewrite D,H by(cbn;auto);assumption. }
assert(Ready:forall r,List.In r ws ->Ybd t top r).
{ intros r I;destruct(Live r I)as(Base&Width&Wide&Rep).
refine(conj Base(conj Width(conj Wide _))).
exact(YlA s t hp top _ _ _(table_lanes r)_ Rep Le Width eq_refl D B(Keep r I)). }
intros r I b len a Seg Cell;exact(eq_trans(Last ws Rows' Ready r I b len a Seg Cell)(Keep r I b len a Seg Cell)).
Qed.
Lemma YguK {F}(s t:state 64 F)msg:memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->YIq s t msg.
Proof.
intros E G D B;refine(conj D(conj B(conj _ _))).
- intros i _;unfold Yj;now rewrite E.
- intros hp P;exists hp;split;[unfold Yo;rewrite G;exact P|split;[lia|intros;now rewrite E]].
Qed.
Lemma YguL {F}(s t:state 64 F)msg hp stop:table_heap_frame s t hp stop ->w2n msg+176<=w2n hp ->YIq s t msg.
Proof.
intros[Ptr Pt Al Span BG TG D B K]Fit.
refine(conj D(conj B(conj _ _))).
- intros i I;unfold Yj;apply K;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros h P;unfold Yo in Ptr;rewrite P in Ptr;injection Ptr as<-.
exists stop;split;[exact Pt|split;[lia|]].
intros ws Rows Live r InR b len a Seg[Low End].
pose proof(YP4 s h r b len(Live r InR)Seg);apply K;lia.
Qed.
End QbkB.
Module QbkC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbd Qb3l QY QT QU QZ QQ Qoy QaR Qaq Qas Qip QbkB QaQ Qae Qbq QaW QbJp.
Open Scope N_scope.
Local Abbreviation body:= (Yi guestFn_get_code).
Import lemmas.
Theorem YguM {F}(s t:state 64 F)bs tx msg fence first owns spec dst key value ret:Y7 s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->
((List.In spec tx_rows/\Yj s tx(record_offset spec)=Word dst) \/
(List.In spec(block_rows++[YaF]) /\Yj s bs(record_offset spec)=Word dst)) ->mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YIq s t msg.
Proof.
intros R Owner Hit M T K V Run.
pose proof R as(hp&old&fresh&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(conj Dom(conj Byte(conj _ _))).
- assert(Target:exists q,List.In q((old++fresh)++warm) /\dst=Yx q).
{ destruct Hit as[(I&Slot)|(I&Slot)].
- destruct(Ybn s tx _ _ spec Tx I)as(xs&q&ys&Eq& (_&Field) &_).
exists q;split;[apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt|congruence].
- destruct(Ybn s bs _ _ spec Block I)as(xs&q&ys&Eq& (_&Field) &_).
exists q;split;[apply in_or_app;left;apply in_or_app;left;rewrite Eq;apply in_elt|congruence]. }
destruct Target as(q&I& ->).
destruct(Bounds _ _ Owner)as(Lo&Size&Hi).
intros i Off;apply(Ykr s t hp q key value ret(proj1(proj1 Gr q I))Ptr Max M T K V Run fence _ _ Lo Size Hi(proj1(Yfk owns q)(proj2(proj1 Gr q I))_ _ Owner)).
unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros h H;unfold Yo in H;rewrite Ptr in H;injection H as<-.
destruct(YGG(w2n hp)s t _ M(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Max)))Run Logic.I)as(top&Pt&More&Cap).
exists top;split;[exact Pt|split;[exact More|]].
destruct Hit as[(I&Slot)|(I&Slot)].
+exact(YfpZ s t bs tx msg fence first owns spec dst key value ret R I Slot M T K V Run hp).
+exact(YerC s t bs tx msg fence first owns spec dst key value ret R I Slot M T K V Run hp).
Qed.
End QbkC.
Module QbkD.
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
Import Qeb QaA Qbd QY QT QU QnK QQ Qgl Qac QaI QN Qas QbkB QbkC QaQ Qbq QaW.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Lemma YguN {F}(s t:state 64 F)msg:Yl t=Yl s ->YIq s t msg.
Proof.
intro E;exact(YguK s t msg(f_equal(@memory _ _)E)(f_equal(@globals _ _)E)(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)).
Qed.
Lemma YguO {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr:Yao s bs pl rows n bo arr tx log builder msg fence first ->mapped s ->Ya s(strlit "addr")addr ->evaluate(YdZ 8 "addr",s)=(None,t) ->YIq s t msg.
Proof.
intros R0 M K Run.
pose proof R0 as(h0&os&fs&ws&H0&_&_&_&_&_&_&_&_&TG&_&Tx0&_).
destruct(Ybn s tx tx_rows fs(Build_record_table 8 20 24 32)Tx0(or_introl eq_refl))as(pre&item&post&Eq& (Slot&_)).
destruct(Ylk s t 8 "addr" tx(Yx item)addr(proj1 M)TG Slot K Run)as(en&fin&rv&Tab&Key&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Cell:Yj en tx 8=Word(Yx item)).
{ change(Yj(Yl en)tx 8=Word(Yx item));rewrite Entry;exact(proj2 Slot). }
refine(YOg s en t msg(YguN _ _ _ Entry)
(YOg en fin t msg _(YguN _ _ _ Exit))).
refine(YguM en fin bs tx msg fence first(YS bs pl rows n bo arr tx log builder fence first)
(Build_record_table 8 20 24 32)_ addr(n2w 1)rv(Ycm s en bs pl rows n bo arr tx log builder msg fence first Entry R0)_(or_introl(conj(or_introl eq_refl)Cell))Me Tab Key V Body).
right;auto.
Qed.
Lemma YguP {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:Yao s bs pl rows n bo arr tx log builder msg fence first ->mapped s ->evaluate(Yi guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->YIq s t msg.
Proof.
intros R M Run.
pose proof R as(h&os&fs&ws&_&_&_&_&_&_&_&_&BG&_&Bl&_).
assert(Mem:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybn s bs _ os YaF Bl Mem)as(pre0&item0&post0&_& (Slot&_)).
destruct(YoV s t bs _ ret(proj1 M)BG Slot Run)as(en&fin&rv&key&Entry&Exit&Input&T&K&V&Body).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Cell:Yj en bs 72=Word(Yx item0)).
{ change(Yj(Yl en)bs 72=Word(Yx item0));rewrite Entry;exact(proj2 Slot). }
refine(YOg s en t msg(YguN _ _ _ Entry)
(YOg en fin t msg _(YguN _ _ _ Exit))).
refine(YguM en fin bs tx msg fence first(YS bs pl rows n bo arr tx log builder fence first)YaF _ key(n2w 1)rv(Ycm s en bs pl rows n bo arr tx log builder msg fence first Entry R)_(or_intror(conj Mem Cell))Me T K V Body).
right;auto.
Qed.
End QbkD.
Module QbkE.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QaA QY QT QFQ QU QZ QaD QQ QQ2 Qab Qbs QJ QeI Qn0 Qi5 Q0V QaI QJ1 Qm3 Qaq Qas QbkB QbkD QbkC QaQ Qae Qea QlH QaW.
Open Scope N_scope.
Lemma YguQ {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop buf bytes:Yao s bs pl rows n bo arr tx log builder msg fence first ->Yo s hp ->Yo t stop ->w2n hp<=w2n stop ->YS bs pl rows n bo arr tx log builder fence first buf bytes ->w2n buf+bytes<=w2n tx ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n buf \/w2n buf+bytes<=w2n a) ->memory t a=memory s a) ->YIq s t msg.
Proof.
intros(top&old&fresh&warm&Ptr&_&_&BT&TF&FM&MF&FH&_&_&Bl&Tx&Warm&Gr&_)H P Le Own Before D B Keep.
unfold Yo in H,Ptr;rewrite H in Ptr;injection Ptr as<-.
refine(conj D(conj B(conj _ _))).
- intros off[->| ->];unfold Yj;apply Keep;try right;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros h Ph;unfold Yo in Ph;rewrite H in Ph;injection Ph as<-.
exists stop;split;[exact P|split;[exact Le|]].
intros ws Binding Live r I base len addr Seg[Low End].
assert(Same:ws=warm)by(exact(Yhx s hp hp msg _ _ _ Binding Warm Live(fun q J=>proj1(proj1 Gr q(in_or_app _ _ _(or_intror J)))))).
subst ws;destruct(proj1 Gr r(in_or_app _ _ _(or_intror I)))as(Ready&Apart).
specialize(Apart buf bytes base len Own Seg).
pose proof(YP4 s hp r base len Ready Seg).
unfold YV in Apart;apply Keep;lia.
Qed.
Local Abbreviation commit:= (Yi guestFn_modify_state_commit).
Local Abbreviation jset:= (Yi guestFn_jset).
Local Definition account_row:=Build_record_table 16 20 24 32.
Import panProps.
Local Opaque evaluate.
Theorem YguR {F}(en s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:let R:=fun st=>Yao st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R s ->YbZ s bs tx ->Yb1 s tx ->
(forall spec,List.In spec tx_rows ->Yf1 s tx spec) ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->reached commit en jset s ->
(forall z hp row key,Ya s(strlit "key")key ->reached jset s(Yi guestFn_htab_set)z ->Yo z hp ->Yj z tx 16=Word(Yx row) ->Ybd z hp row ->Ya z(strlit "key")key ->Yau row=20 ->w2n tx+72<=w2n(Yx row) ->YM7 z hp row key) ->evaluate(jset,s)=(Some(panSem.Return ret),t) ->YIq s t msg.
Proof.
intros R Map Tables Reads Floor Links Before After Log Cap Visit Supported Run.
pose proof Tables as(hp&old&fresh&warm&Ptr&Al&Limit&BsTx&TxFence&Fence&Msg&First&Block&Ts&_).
destruct(YyK en s tx(proj1 Map)Visit Ts)as(tab&key&value&_&Field&T&K&V).
destruct(YDE jset s s t hp log tab key value ret(path_mapped _ _ _ _ Map Visit)Ptr Limit ltac:(pose proof(w2n_lt hp);lia)Log Cap T K V(reached_root _ _)Run)as(z&last&rv&stop&count&At&Eval&End&_&Tab&Key&Value&Align&Span&_&Names&Domain&Byte&Write).
assert(Stop:Yo z stop)by(unfold Yo;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Layout:R z/\YbZ z bs tx).
{ apply(Yfui s z bs pl rows n bo arr tx log builder msg fence first
hp stop Tables Reads Ptr Stop Align Span Before After);try assumption.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- intros addr Low Away;exact(Write addr(or_introl Low)Away). }
assert(Own:YS bs pl rows n bo arr tx log builder fence first log YJ).
{ left;left;unfold Ybq;right;right;right;left;right;split;reflexivity. }
destruct(YTZ s z bs pl rows n bo arr tx log builder msg fence first
hp stop log YJ Tables Ptr Stop(proj1 Span)Own After Domain Byte(fun addr Low Away=>Write addr(or_introl Low)ltac:(lia)))as(Cells&RowFrame).
assert(Slot:Yj z tx 16=Word tab)by(rewrite Cells by(lia);exact Field).
assert(Member:List.In account_row tx_rows)by(right;left;reflexivity).
refine(YOg s z t msg _(YOg z last t msg _(YguN last t msg End))).
- exact(YguQ s z bs pl rows n bo arr tx log builder msg fence first hp stop log YJ Tables Ptr Stop(proj1 Span)Own After Domain Byte(fun a Low Outside=>Write a(or_introl Low)ltac:(lia))).
- refine(YguM z last bs tx msg fence first(YS bs pl rows n bo arr tx log builder fence first)account_row tab key value rv(proj1 Layout)_(or_introl(conj Member Slot))
(path_mapped _ _ _ _(path_mapped _ _ _ _ Map Visit)At)Tab Key Value Eval).
right;auto.
Qed.
End QbkE.
Module QbkF.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QaA Qhe QZk Qb6 Qbeb QXe QY QT QFQ QFt QU QaD QaH QQ QgH QQ2 Qab Qbs QJ QeI Qgl Qac Qah Qb9 QiI Qi5 Q0V QaI QTW QbLd Qaq Qas QaQ Qae Qea QlH QaW Qcp.
Open Scope N_scope.
Local Abbreviation commit:= (Yi guestFn_modify_state_commit).
Local Abbreviation jset:= (Yi guestFn_jset).
Local Definition account_row:=Build_record_table 16 20 24 32.
Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.
Import QmR QbkB QbkD QbkE QbkC.
Theorem YguS {F}(en s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret ca:let R:=fun st=>Yao st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R s ->YbZ s bs tx ->Yb1 s tx ->
(forall spec,List.In spec tx_rows ->Yf1 s tx spec) ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->reached commit en jset s ->Ya en(strlit "addr")ca ->YiO s bs tx msg fence first ca ->evaluate(jset,s)=(Some(panSem.Return ret),t) ->R t/\YbZ t bs tx/\Yb1 t tx/\
(forall spec,List.In spec tx_rows ->Yf1 t tx spec) /\
Yb8 s t bs tx msg fence first/\
YIq s t msg.
Proof.
intros R Map Tables Reads Floor Links Before After Log Cap Visit Addr NewKey Run.
pose proof Tables as(hp&old&fresh&warm&Ptr&Al&Limit&BsTx&TxFence&Fence&Msg&First&Block&Ts&_).
destruct(YyK en s tx(proj1 Map)Visit Ts)as(tab&key&value&_&Field&T&K&V).
destruct(YDE jset s s t hp log tab key value ret(path_mapped _ _ _ _ Map Visit)Ptr Limit ltac:(pose proof(w2n_lt hp);lia)Log Cap T K V(reached_root _ _)Run)as(z&last&rv&stop&count&At&Eval&End&_&Tab&Key&Value&Align&Span&_&Names&Domain&Byte&Write).
assert(Stop:Yo z stop)by(unfold Yo;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Layout:R z/\YbZ z bs tx).
{ apply(Yfui s z bs pl rows n bo arr tx log builder msg fence first
hp stop Tables Reads Ptr Stop Align Span Before After);try assumption.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- intros addr Low Away;exact(Write addr(or_introl Low)Away). }
assert(Own:YS bs pl rows n bo arr tx log builder fence first log YJ).
{ left;left;unfold Ybq;right;right;right;left;right;split;reflexivity. }
destruct(YTZ s z bs pl rows n bo arr tx log builder msg fence first
hp stop log YJ Tables Ptr Stop(proj1 Span)Own After Domain Byte(fun addr Low Away=>Write addr(or_introl Low)ltac:(lia)))as(Cells&RowFrame).
assert(Slot:Yj z tx 16=Word tab)by(rewrite Cells by(lia);exact Field).
assert(Member:List.In account_row tx_rows)by(right;left;reflexivity).
destruct(YyY z bs pl rows n bo arr tx log builder msg fence first
account_row tab(proj1 Layout)Member Slot)as(h&row&Hp&Hi&Address&RowBinding&Ready&Apart).
unfold Yo in Stop,Hp;rewrite Stop in Hp;injection Hp as<-;subst tab.
pose proof(Yx8 en s ca(proj1 Map)Addr Visit)as Exact.
change(FLOOKUP(locals s)(strlit "key")=Some(ValWord ca))in Exact.
assert(EqKey:key=ca)by(unfold Ya in K;rewrite Exact in K;now injection K).
subst key.
assert(Pass:Yb8 s z bs tx msg fence first).
{ intros X RX;refine(proj1(YgUT s z bs pl rows n bo arr tx log builder msg fence first
hp stop Tables Ptr Stop Align Span Before After _ _ Domain Byte _ X RX)).
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- intros addr Low Away;exact(Write addr(or_introl Low)Away). }
pose proof(YguF z bs tx msg fence first ca account_row stop row(Yqv s z _ _ _ _ _ _ Pass NewKey)Member eq_refl Slot Stop Ready)as Query.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Map Visit)At)as MapZ.
assert(Row:YaP z stop row).
{ destruct(RowFrame account_row Member(Links account_row Member))as(h&current&H&Current&Linked).
change(Yj z tx 16=Word(Yx current))in Current.
rewrite Slot in Current;injection Current as Address.
assert(Eq:current=row)by(exact(Ya8 z h stop current row(proj1 Linked)Ready(eq_sym Address))).
subst current;exact(conj Ready(proj2 Linked)). }
assert(Keep:forall base off q,(base=bs/\off=72 \/base=tx/\off=8) ->Yan z base off(Yx q) ->YaP z stop q ->Yaw(YS bs pl rows n bo arr tx log builder fence first)q ->Yaw(YZ q)row).
{ intros base off q Which ReadSlot ReadRow _.
exact(YfuT z bs pl rows n bo arr tx log builder msg fence first
stop account_row row(proj1 Layout)Stop Member ltac:(discriminate)Slot Ready base off q Which ReadSlot ReadRow). }
destruct(Ygi2 z last bs pl rows n bo arr tx log builder msg fence first
transaction_fields account_row row stop ca value rv(proj1 Layout)Member Slot Row Stop Align Hi
Query(proj2 Layout)Keep MapZ Tab Key Value Eval)as(TablesLast&ReadsLast).
destruct(Ygi1 z last bs pl rows n bo arr tx log builder msg fence first
stop account_row row ca value rv(proj1 Layout)Member Slot Row Stop Align Hi
Query MapZ Tab Key Value Eval)as(_&CellsLast&LinkedLast&Message).
split;[exact(Ycm last t bs pl rows n bo arr tx log builder msg fence first End TablesLast)|].
split;[exact(YdO last t bs tx End ReadsLast)|split;[|split;[|split]]].
- apply(YhK s t tx Floor);intros spec MemberSpec.
change(Yj(Yl t)tx(record_offset spec)=Yj s tx(record_offset spec)).
rewrite End;change(Yj last tx(record_offset spec)=Yj s tx(record_offset spec)).
now rewrite CellsLast,Cells by(exact(transaction_field_fits spec MemberSpec)).
- intros spec MemberSpec.
exact(YBi last t tx spec(f_equal(@Yy F)End)
(f_equal(@memaddrs 64 F)End)(f_equal(@be 64 F)End)
(LinkedLast spec MemberSpec(or_intror(RowFrame spec MemberSpec(Links spec MemberSpec))))).
- intros X RX.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(Yij z bs tx msg fence first base X(proj1 Layout) (Pass X RX))as Group.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(Q:Yf2p z(Yx row)ca)by(exists stop,row;exact(conj Stop(conj eq_refl(conj Row Query)))).
destruct(Yf2s z last bs tx msg fence first account_row(Yx row)ca value rv
O BsR TxR MsgR MapZ Group Member Q Slot Tab Key Value Eval)as(Post&_).
exact(Ya4 last t _ _ _ _ _ End X(YdY last bs tx msg fence first O X(fun ptr len I=>or_intror I)Post)).
- refine(YOg s z t msg _(YOg z last t msg _(YguN last t msg End))).
+exact(YguQ s z bs pl rows n bo arr tx log builder msg fence first hp stop log YJ Tables Ptr Stop(proj1 Span)Own After Domain Byte(fun a Low Outside=>Write a(or_introl Low)ltac:(lia))).
+refine(YguM z last bs tx msg fence first(YS bs pl rows n bo arr tx log builder fence first)account_row(Yx row)ca value rv(proj1 Layout)_(or_introl(conj Member Slot))MapZ Tab Key Value Eval).
right;auto.
Qed.
End QbkF.
Module QbkG.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qbe Q0x Qjp QbYg Qhe QJj Qbec Qee QDN QbNG QKp QY QT QFt QbLi QU Qr8 QaD QQ Qa6 Qab QHS QJ QeI Qac Qah Qew QbLo QbLn QaI QJ1 QN Qas QG Qaz Qbv QaQ Qae Qea QlH QaW QCI QD4 Qm5 QmR QbkF.
Open Scope N_scope.
Local Abbreviation commit:= (Yi guestFn_modify_state_commit).
Local Abbreviation clear_storage:= (Yi guestFn_destroy_storage).
Local Abbreviation jset:= (Yi guestFn_jset).
Local Definition commit_writer f:=bool_decide(f=strlit "jset")||bool_decide(f=strlit "destroy_storage").
Local Example commit_writer_decls:FLOOKUP Yh(strlit "jset")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(jset,One)) /\
FLOOKUP Yh(strlit "destroy_storage")=Some([(strlit "addr",One)],(clear_storage,One)).
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yh arithmetic_reader.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YguT(start en t:S)floor kbuf address lo L ws item kb
bs pl rows n bo arr tx log builder msg fence first ret ca:let R:=fun st=>Yao st bs pl rows n bo arr tx log builder msg fence first in
let Rows:=fun x:S=>Ybw x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
let Cache:=fun x:S=>YbG x ws item kb bs pl rows n bo arr tx log builder msg fence first in
mapped start ->reached QG.entry_call start commit en ->88<=w2n log ->88<=w2n ws ->w2n ws+40<=w2n bs ->YtZ log L item ->Rows en ->Cache en ->
(forall u v value,reached commit en clear_storage u ->R u ->YbZ u bs tx ->Yb1 u tx ->
(forall spec,List.In spec tx_rows ->Yf1 u tx spec) ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)) ->Rows u ->Cache u ->evaluate(clear_storage,u)=(Some(panSem.Return value),v) ->Rows v/\Cache v) ->mapped en ->R en ->YbZ en bs tx ->Yb1 en tx ->
(forall spec,List.In spec tx_rows ->Yf1 en tx spec) ->Yak bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->Ya en(strlit "addr")ca ->(YcL bs ca \/YiO en bs tx msg fence first ca) ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->Rows t/\Cache t.
Proof.
intros R Rows Cache M At Low Base Span Gap R0 C0 Clear Map Ready Reads Floor Links Order Key Before After Log Cap Addr CK Run.
pose proof(proj1 Map)as Code.
set(P:=fun st=>R st/\YbZ st bs tx/\Yb1 st tx/\
(forall spec,List.In spec tx_rows ->Yf1 st tx spec) /\
(YcL bs ca \/YiO st bs tx msg fence first ca) /\Rows st/\Cache st).
assert(Same:forall u v,Yy v=Yy u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte(Tables&Indexes&Ordered&Linked&Read&Ru&Cu);split.
- exact(YzR u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables).
- split.
+exact(YEz u v bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)).
+split.
*apply(YhK u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
*split.
{ intros spec Member;exact(YBi u v tx spec Data Dom Byte(Linked spec Member)). }
split.
{ destruct Read as[K|K];[now left|right].
refine(Yqv u v _ _ _ _ _ _ _ K).
intros X H;exact(proj1(proj2(YuW u v bs tx msg fence first Data Dom Byte)X H)). }
assert(G:globals v=globals u)by exact(f_equal snd Data).
assert(E:memory v=memory u)by exact(f_equal fst Data).
split.
{ pose proof Ru as(prior& (rn&_&_&_&_& (hp&old&fresh&warm&H&A&Max&_) &_) &_).
refine(YwG u v hp hp bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Ru _ _ Before After).
- constructor;[exact H|unfold Yo;rewrite G;exact H|exact A|exact(conj(N.le_refl _)Max)|now rewrite G|now rewrite G|exact Dom|exact Byte|].
intros;now rewrite E.
- intros;now rewrite G. }
refine(YxV ws item kb bs pl rows n bo arr tx log builder msg fence first u v _ _ Dom Byte _ Cu).
all:intros;first[now rewrite G|now rewrite E]. }
assert(Writers:Yxj commit en P commit_writer).
{ intros f vs body ls rt Check Lookup u v value Visit Eval Inv.
destruct(Same(Yl u)u eq_refl eq_refl eq_refl Inv)as(Tables&Indexes&Ordered&Linked&Read&Ru&Cu).
pose proof(Ym9 en u commit body(or_introl eq_refl)Code Visit)as Bind.
assert(J:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log))by(rewrite Bind;[exact Log|do 3 right;left;reflexivity]).
assert(C:FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w YbH)))by(rewrite Bind;[exact Cap|do 4 right;left;reflexivity]).
unfold commit_writer in Check;apply orb_true_iff in Check as[Write|Destroy].
- apply bool_decide_spec in Write;subst f;unfold lookup_code in Lookup;rewrite(proj1 commit_writer_decls)in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
destruct(YguG start en u v value bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ws item kb ca
M Before Low After At Addr Visit Eval Ordered Read Ru Base Span Cu Gap)as(Rv&Cv&_).
apply(Same v(Yl v)eq_refl eq_refl eq_refl).
destruct Read as[Sep|Created].
+assert(Supported:forall z hp row key,Ya u(strlit "key")key ->reached jset u(Yi guestFn_htab_set)z ->Yo z hp ->Yj z tx 16=Word(Yx row) ->Ybd z hp row ->Ya z(strlit "key")key ->Yau row=20 ->w2n tx+72<=w2n(Yx row) ->YM7 z hp row key).
{ intros z hp row key Arg _ _ _ _ _ Width Lower.
pose proof(Yx8 en u ca Code Addr Visit)as Exact.
change(FLOOKUP(locals u)(strlit "key")=Some(ValWord ca))in Exact.
assert(key=ca)by(unfold Ya in Arg;rewrite Exact in Arg;now injection Arg).
subst key;left;rewrite Width;destruct Sep as[Small|High];[left;left;lia|right;exact High]. }
destruct(Yfuj en u v bs pl rows n bo arr tx log builder msg fence first value
Map Tables Indexes Ordered Linked Before After J C Visit Supported Eval)as(New&NewIndexes&NewOrder&NewLinks&_).
exact(conj New(conj NewIndexes(conj NewOrder(conj NewLinks(conj(or_introl Sep)(conj Rv Cv)))))).
+destruct(YguS en u v bs pl rows n bo arr tx log builder msg fence first value ca
Map Tables Indexes Ordered Linked Before After J C Visit Addr Created Eval)as(New&NewIndexes&NewOrder&NewLinks&Own&_).
exact(conj New(conj NewIndexes(conj NewOrder(conj NewLinks(conj(or_intror(Yqv u v _ _ _ _ _ _ Own Created))(conj Rv Cv)))))).
- apply bool_decide_spec in Destroy;subst f;unfold lookup_code in Lookup;rewrite(proj2 commit_writer_decls)in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)))by(rewrite Bind;[exact Key|do 2 right;left;reflexivity]).
destruct(Y39 u v bs pl rows n bo arr tx log builder msg fence first value(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)as(New&NewIndexes&NewOrder&NewLinks&Keep&KeepMessage).
apply(Same v(Yl v)eq_refl eq_refl eq_refl).
split;[exact New|split;[exact NewIndexes|split;[exact NewOrder|split;[exact NewLinks|]]]].
split;[|exact(Clear u v value Visit Tables Indexes Ordered Linked K Ru Cu Eval)].
destruct Read as[Sep|Created];[now left|right].
refine(Yqv u v _ _ _ _ _ _ _ Created).
intros X H;exact(proj1(proj2(YgUZ u v bs pl rows n bo arr tx log builder msg fence first value(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)X H)). }
destruct(Y0o en t ret P Code Same Writers Run(conj Ready(conj Reads(conj Floor(conj Links(conj CK(conj R0 C0)))))))as(_&_&_&_&_&Result).
exact Result.
Qed.
Theorem YguU(start en t:S)floor kbuf address lo L ws item kb
bs pl rows n bo arr tx log builder msg fence first ret ca:let R:=fun st=>Yao st bs pl rows n bo arr tx log builder msg fence first in
let Rows:=fun x:S=>Ybw x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
let Cache:=fun x:S=>YbG x ws item kb bs pl rows n bo arr tx log builder msg fence first in
mapped start ->reached QG.entry_call start commit en ->88<=w2n log ->88<=w2n ws ->w2n ws+40<=w2n bs ->YgC bs pl bo tx log msg fence L item ->Rows en ->Cache en ->
(forall u v value,reached commit en clear_storage u ->R u ->YbZ u bs tx ->Yb1 u tx ->
(forall spec,List.In spec tx_rows ->Yf1 u tx spec) ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)) ->Rows u ->Cache u ->evaluate(clear_storage,u)=(Some(panSem.Return value),v) ->Rows v/\Cache v) ->mapped en ->R en ->YbZ en bs tx ->Yb1 en tx ->
(forall spec,List.In spec tx_rows ->Yf1 en tx spec) ->Yak bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->Ya en(strlit "addr")ca ->Ycv bs tx msg fence first en ca ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->Rows t/\Cache t.
Proof.
intros R Rows Cache M At Low Base Span Gap.
intros R0 C0 Clear Map Ready Reads Floor Links Order Key Before After Log Cap Addr CK Run.
exact(YguT start en t floor kbuf address lo L ws item kb bs pl rows n bo arr tx log builder msg fence first ret ca
M At Low Base Span(Ygu7 bs pl bo tx log msg fence L item Gap)R0 C0 Clear Map Ready Reads Floor Links Order Key Before After Log Cap Addr(YLg _ _ _ _ _ _ _ CK)Run).
Qed.
End QbkG.
Module QbkH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import alignment.
Import extra.
Import Qij QlS Qjp QD4 QbUp QbTf QbNG QT Qag QU Qb0L QLu Qsq Qr8 QaD QQ Qab QJ QaI QN Qaq Qas QG Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Theorem YguV {F}(start s t:state 64 F)key ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ws item kb:mapped start ->w2n bs+80<=w2n log ->88<=w2n log ->w2n log+YJ<=w2n tx ->Ya s(strlit "t")address ->Ya s(strlit "key")key ->Ybw s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->88<=w2n ws ->w2n ws+40<=w2n bs ->YbG s ws item kb bs pl rows n bo arr tx log builder msg fence first ->YtZ log L item ->Yao t bs pl rows n bo arr tx log builder msg fence first ->reached QG.entry_call start(Yi guestFn_jdel)s ->evaluate(Yi guestFn_jdel,s)=(Some(panSem.Return ret),t) ->YbG t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Before Low After T K(prior& (rn&N&_&D&_& (hp&old&fresh&warm&Lay) &O&Ext&_) &_)Base Span Cache Gap RM At Run.
pose proof Lay as(H&Al&Fit&_&_&_&_&_&_&_&_&Tx&_).
destruct D as(h0&r&rws&_&_&OuterId&Dir&_).
pose proof Dir as(_&Slot&_&_&H0&_&J&Cap& (Tr&_) &_).
pose proof(Yc3 s hp h0 H H0)as ->.
assert(Tout:Ya s(strlit "t")(Yx r))by(rewrite OuterId;exact T).
pose proof(Yedm s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm 32 r Lay
ltac:(cbn;tauto)(proj2 Slot)(proj1 Tr))as Ir.
destruct(Ygu9 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L ws item kb Cache Base Span Gap Ext Lay)as(Gr&Bounds).
pose proof(proj2(Ext hp old fresh warm Lay))as Ne.
set(active:=(old++fresh)++warm)in*.
set(rest:=YSM r active).
set(owns:=Ymu ws item bs pl rows n bo arr tx log builder fence first).
assert(Log:owns log YJ)by(left;left;left;right;right;right;left;right;split;reflexivity).
assert(Group:Yc1 s hp owns(r::(L++rest))).
{ apply(YwW s hp owns(L++active));[|exact Gr].
intros q[<-|I];apply List.in_or_app;[right;exact Ir|].
apply List.in_app_or in I as[I|I];[left;exact I|right;exact(proj1(proj1(YrU _ _ _)I))]. }
assert(Diff:forall q,List.In q(L++rest) ->Yx r<>Yx q).
{ intros q I;apply List.in_app_or in I as[I|I];[exact(not_eq_sym(Ne q r I Ir))|exact(not_eq_sym(proj2(proj1(YrU _ _ _)I)))]. }
assert(Post:forall top row,Yo t top ->w2n hp<=w2n top ->Yx row=Yx r ->Yc1 t top owns(row::(L++rest)) ->
(forall b len a,owns b len ->YV b len log YJ ->YB b len a ->memory t a=memory s a) ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->memaddrs t=memaddrs s ->be t=be s ->YbG t ws item kb bs pl rows n bo arr tx log builder msg fence first).
{ intros top row Pt Grow Id Gt Keep Ws Dom Byte.
assert(Cover:forall m,List.In m active ->exists q,List.In q(row::rest) /\Yx q=Yx m).
{ intros m I;destruct(classic(Yx m=Yx r))as[E|E].
- exists row;split;[left;reflexivity|congruence].
- exists m;split;[right;apply YrU;auto|reflexivity]. }
assert(G:Yc1 t top owns(L++row::rest)).
{ apply(YwW t top owns(row::(L++rest)));[|exact Gt].
intros q I;apply List.in_app_or in I as[I|[<-|I]];[right;apply List.in_or_app;left;exact I|left;reflexivity|right;apply List.in_or_app;right;exact I]. }
exact(YguA s t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm top L(row::rest)ws item kb L
Lay Cache Base Span Gap RM Ws Dom Byte Grow Before After Pt Keep G Cover Ne). }
destruct(YgLM QG.entry_call start s t hp log r key rn ret owns(L++rest)M At H Fit J Cap N Tr Tout K Group Diff Bounds Log Run)as(top&Pt&Grow&Gt&Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exact(Post top r Pt Grow eq_refl Gt Keep(Yar _ _(proj1 ws_pointer_after_init) (Yi guestFn_jdel,s)(proj1(path_mapped _ _ _ _ M At))eq_refl _ _ Run)Dom Byte).
Qed.
Theorem YguW {F}(start s t:state 64 F)key ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ws item kb:mapped start ->w2n bs+80<=w2n log ->88<=w2n log ->w2n log+YJ<=w2n tx ->Ya s(strlit "t")address ->Ya s(strlit "key")key ->Ybw s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->88<=w2n ws ->w2n ws+40<=w2n bs ->YbG s ws item kb bs pl rows n bo arr tx log builder msg fence first ->YgC bs pl bo tx log msg fence L item ->Yao t bs pl rows n bo arr tx log builder msg fence first ->reached QG.entry_call start(Yi guestFn_jdel)s ->evaluate(Yi guestFn_jdel,s)=(Some(panSem.Return ret),t) ->YbG t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Before Low After T K R Base Span C Gap.
exact(YguV start s t key ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ws item kb
M Before Low After T K R Base Span C(Ygu7 bs pl bo tx log msg fence L item Gap)).
Qed.
End QbkH.
Module QbkI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import extra.
Import panProps.
Import QaA QY QT Qag QU QbF Qcq QQf QOK Qb0K Qb0L Qb0G QLX Qsq QazR Qr8 Qcm QaD Qxm Qb06 QEX QDL Qo0 QQ Qab Qbs QJ Qb9 Qkt QaxL QiN QajH Ql5 Qbh QN Qaq Qas QzO Qae QeQ Qcp Qad.
Import lemmas.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Theorem YguX {F} root(start s t:state 64 F)addr ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L:let P:=fun x:state 64 F=>Ybw x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
mapped start ->88<=w2n tx ->88<=w2n log ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->reached root start(Yi guestFn_jdel)s ->evaluate(Yi guestFn_jdel,s)=(Some(panSem.Return ret),t) ->Ya s(strlit "t")address ->Ya s(strlit "key")addr ->P s ->
(forall hp outer rws,YmL s tx hp log kbuf outer rws ->w2n tx+72<=w2n(Yx outer) /\YAz(Yi guestFn_jdel)s log) ->P t.
Proof.
intros P Ms Tx Low Before After At Run T K Live Ext.
pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct Live as(prior& (rn&N&Cap&D&Tg&R&O&E&Cv) &FloorKeep).
pose proof R as(hp&old&fresh&warm&Lay).
pose proof Lay as(H&Al&Lim&BsTx&TxF&FM&MF&FH&_&_&_&_&_&_&_&Bnd).
destruct(E hp old fresh warm Lay)as(Gr&Ne).
destruct D as(h0&outer&rws&Reg&Grow&Id&Dir&Ptr&Keys&Inner).
pose proof Dir as(Ts&Slot&_&_&H0&_&Jl&Jc&Sd&_).
pose proof(Yc3 s hp h0 H H0)as ->.
destruct(Ext hp outer rws Dir)as(TxO&Ord).
pose proof Sd as(TrO&LogO&_).
set(owns:=YS bs pl rows n bo arr tx log builder fence first)in*.
set(items:=(old++fresh)++warm)in*.
set(G:=L++items)in*.
assert(Io:List.In outer items)by exact(Yedm s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm 32 outer Lay
ltac:(cbn;tauto)(proj2 Slot)(proj1 TrO)).
assert(IoG:List.In outer G)by(apply in_or_app;right;exact Io).
assert(Fit1:w2n rn+1<dimword 64)by(change YbH with 524288 in Cap;change(dimword 64)with 18446744073709551616;lia).
assert(Tout:Ya s(strlit "t")(Yx outer))by(rewrite Id;exact T).
assert(TgO:YsE s log(w2n rn)(Ywg s tx(Yx outer)rws)).
{ rewrite Id;apply(YedW s tx log address prior rws);[intros p0 Rp;apply Reg;exact Rp|exact Tg]. }
destruct(YedD s t bs pl rows n bo arr tx log builder msg fence first hp outer rws kbuf addr ret rn
R Before After TxO M Tout K Dir N Cap TgO Ptr Keys Inner Low Ord Run)as(top&c&Ht&Le&Nt&Capt&_&Dir' &Tgt&Ptrt&Keyst&Innert).
set(Region:=fun b len=>(b=bs/\len=80) \/(b=tx/\len=72) \/(b=fence/\len=w2n first-w2n fence) \/exists q,List.In q G/\Yx q<>Yx outer/\YZ q b len).
assert(Ol:owns log YJ)by(unfold owns,YS,Yah,Ydo,Ybq,journal_output_regions;left;left;right;right;right;left;right;split;reflexivity).
assert(Otx:owns tx 72)by(unfold owns,YS,Yah,Ydo,Ybq;left;right;split;reflexivity).
assert(Rq:forall q,List.In q G ->forall c0 k,YZ q c0 k ->88<=w2n c0/\24<=k/\w2n c0+k<=w2n hp).
{ intros q I c0 k Sg;destruct(proj1(proj1 Gr q I))as(Bq&Wq&Wide&Rep);exact(Ycw s hp _ _ _ _ Rep Bq Wide c0 k Sg). }
assert(Below:forall b len x,Region b len ->YB b len x ->w2n x+8<=w2n hp/\~(w2n log<=w2n x<w2n log+YJ)).
{ intros b len x Rg Cx;destruct Rg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(q&I&_&Sg)]]].
- destruct(Bnd bs 80 ltac:(unfold owns,YS,Yah,Ydo,Ybq;left;left;left;split;reflexivity))as(_&_&B3).
unfold YB in Cx;split;lia.
- destruct(Bnd tx 72 Otx)as(_&_&B3);unfold YB in Cx;split;lia.
- destruct(Bnd fence(w2n first-w2n fence)ltac:(unfold owns,YS,Yah,Ydo,Ybq;right;split;reflexivity))as(_&_&B3).
unfold YB in Cx;split;lia.
- destruct(Rq q I b len Sg)as(_&_&B3).
pose proof(proj2(proj1 Gr q I)log YJ b len Ol Sg)as Sp.
unfold YB,YV in*;split;lia. }
assert(OutO:forall b len x,Region b len ->YB b len x ->~YD2 outer x).
{ intros b len x Rg Cx(b' &n' &Sg&C').
destruct Rg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(q&I&Nq&Sq)]]].
- pose proof(proj2(proj1 Gr outer IoG)bs 80 b' n' ltac:(unfold owns,YS,Yah,Ydo,Ybq;left;left;left;split;reflexivity)Sg)as Sp.
unfold YB,YV in*;lia.
- pose proof(proj2(proj1 Gr outer IoG)tx 72 b' n' Otx Sg)as Sp;unfold YB,YV in*;lia.
- pose proof(proj2(proj1 Gr outer IoG)fence(w2n first-w2n fence)b' n' ltac:(unfold owns,YS,Yah,Ydo,Ybq;right;split;reflexivity)Sg)as Sp.
unfold YB,YV in*;lia.
- pose proof(proj2 Gr outer q IoG I(fun E0=>Nq(eq_sym E0))b len b' n' Sq Sg)as Sp;unfold YB,YV in*;lia. }
destruct(Yedl s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Lay)as(f16&f24&f32&f48&f64&I16&I24&I32&I48&I64&S16&S24&S32&S48&S64&NDa).
assert(Eo32:Yx outer=Yx f32)by(pose proof(proj2 Slot)as Sl;rewrite S32 in Sl;injection Sl as E0;exact(eq_sym E0)).
set(Q:=fun u:state 64 F=>Yt2 u tx log/\(forall b len x,Region b len ->YB b len x ->memory u x=memory s x) /\
exists stop,Yo u stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yz/\YaP u stop outer).
assert(QEq:forall x y:state 64 F,memory y=memory x ->globals y=globals x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y).
{ intros x y Mm Gg Dd Bb(Ox&Kx&stop&Px&Ax&Sx&Trx);split;[exact(YeZr x y tx log Mm Gg Dd Bb Ox)|split].
- intros b len a Rg Ca;rewrite Mm;exact(Kx b len a Rg Ca).
- exists stop;split;[unfold Yo;rewrite Gg;exact Px|split;[exact Ax|split;[exact Sx|exact(YhF x y stop outer Mm Dd Bb Trx)]]]. }
assert(Qs:Q s)by(split;[exact O|split;[intros b len x _ _;reflexivity|exists hp;exact(conj H(conj Al(conj(conj(N.le_refl _)Lim)TrO)))]]).
destruct(Yedo Q root start s t bs pl rows n bo arr tx log builder msg fence first hp rn address addr ret Ms R O H Al Jl Jc N Fit1 T K At Run Before After QEq Qs)as(Ot&Kt&stop&Pt&At' &Span&Trt).
{ intros en u v Ncap OldEn DEn BEn(top0&H0e&A0e&S0e)Ren OHen Cen Men Tn Kn Run2 Cu.
assert(Tre:YaP en top0 outer).
{ apply(YXg en hp top0 outer);[|exact(proj1 S0e)].
apply(Yeq s en hp outer TrO DEn BEn).
intros b len cell Sg C;pose proof(YiS s hp outer b len TrO Sg)as Bl.
apply OldEn;[unfold YB in C;lia|].
pose proof(YIQ s hp log outer TrO LogO log YJ b len(conj eq_refl eq_refl)Sg)as Sp;unfold YV,YB in*;lia. }
assert(Tn':Ya en(strlit "t")(Yx outer))by(rewrite Id;exact Tn).
assert(TxTop:w2n tx+72<=w2n top0)by lia.
assert(LogTop:w2n log+YJ<=w2n top0)by lia.
assert(Cc:w2n(rn+n2w 1)%w<=YbH).
{ rewrite<-(n2w_w2n rn)at 1;rewrite word_add_n2w,w2n_n2w,N.mod_small;[lia|change(dimword 64)with 18446744073709551616;change YbH with 524288 in Ncap;lia]. }
assert(TxCell:forall off,off+8<=72 ->Yj en tx off=Yj s tx off).
{ intros off Lo;unfold Yj.
assert(TxHp:w2n tx+72<=w2n hp)by lia.
assert(Wa:w2n(tx+n2w off)%w=w2n tx+off)by(apply w2n_add_small;pose proof(w2n_lt hp);lia).
apply OldEn;rewrite Wa;lia. }
assert(Own:forall off r0,List.In off[16;48;64] ->Yj en tx off=Word(Yx r0) ->YaP en top0 r0 ->Yaw(YZ r0)outer).
{ intros off r0 Iof Gc Tr0.
assert(Ex:exists f,List.In f fresh/\Yj s tx off=Word(Yx f) /\Yx f<>Yx outer).
{ rewrite Eo32;cbn[List.In]in Iof;destruct Iof as[<-|[<-|[<-|[]]]];[exists f16|exists f48|exists f64];
(split;[assumption|split;[assumption|]]);intro E0;rewrite E0 in NDa;inversion NDa as[|x1 l1 N1 NDb];subst;inversion NDb as[|x2 l2 N2 NDc];subst;inversion NDc as[|x3 l3 N3 NDd];subst;inversion NDd as[|x4 l4 N4 NDe];subst;cbn in*;tauto. }
destruct Ex as(f&If&Sf&Nf).
assert(IfG:List.In f G)by(apply in_or_app;right;apply in_or_app;left;apply in_or_app;right;exact If).
destruct(O hp rn H N off Iof)as(r&Sr&Trw&Apl&_).
assert(Erf:r=f).
{ rewrite Sf in Sr;injection Sr as E0;exact(Ya8 s hp hp r f(proj1 Trw)(proj1(proj1 Gr f IfG))(eq_sym E0)). }
subst r.
assert(Trf:YaP en top0 f).
{ apply(YXg en hp top0 f);[|exact(proj1 S0e)].
apply(Yeq s en hp f Trw DEn BEn).
intros b len cell Sg C;pose proof(YiS s hp f b len Trw Sg)as Bl.
apply OldEn;[unfold YB in C;lia|].
pose proof(Apl log YJ b len(conj eq_refl eq_refl)Sg)as Sp;unfold YV,YB in*;lia. }
rewrite TxCell in Gc by(cbn in Iof;destruct Iof as[<-|[<-|[<-|[]]]];lia).
rewrite Sf in Gc;injection Gc as Ea.
rewrite(Ya8 en top0 top0 r0 f(proj1 Tr0)(proj1 Trf)(eq_sym Ea)).
exact(proj2 Gr outer f IoG IfG(fun E0=>Nf(eq_sym E0))). }
assert(ApTx:Yaw(fun b n0=>b=tx/\n0=72)outer)by(intros b n0 c0 k[-> ->]Sg;exact(proj2(proj1 Gr outer IoG)tx 72 c0 k Otx Sg)).
split;[|split].
- exact(Yea3 en u tx log(rn+n2w 1)%w top0 outer addr v true OHen H0e A0e(proj2 S0e)Cen Men(proj1 Tre)Tn' Kn(fun Hf=>ltac:(discriminate Hf))Tx TxTop Low LogTop Cc
ApTx(YIQ s hp log outer TrO LogO)Own Run2 Cu).
- pose proof(YvN en u outer top0 v(proj1 Tre)(proj1 Men)Tn' Run2)as Wd.
intros b len x Rg Cx;rewrite(Wd x(OutO b len x Rg Cx)).
destruct(Below b len x Rg Cx)as(B1&B2);exact(OldEn x B1 B2).
- destruct(Yd60 en u top0 outer v(proj1 Tre)(proj2 Tre)(proj1 Men)Tn' Run2)as(Ct&Lt).
exists top0;split;[unfold Yo in*;rewrite(delete_global_read en u(strlit "heap_ptr")v ltac:(cbn;tauto)(proj1 Men)Run2);exact H0e|].
split;[exact A0e|split;[exact S0e|]].
destruct(proj1 Tre)as(Bq&Wq&Wide&_);split;[exact(conj Bq(conj Wq(conj Wide Ct)))|exact Lt]. }
pose proof Dir' as(Ts' &_&_&Atp&Htp&Ltp&_).
pose proof(Yc3 t stop top Pt Htp)as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byt&_).
assert(Gbs:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs")).
{ pose proof jdel_bs_keeps as Ck;apply andb_true_iff in Ck as[Closed Checked].
exact(Qag.Yar _ _ Closed(_,s)(proj1 M)Checked _ _ Run). }
assert(Gts:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))by(rewrite Ts,Ts';reflexivity).
destruct(YecE s t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L outer outer top Lay Gr Ne Io Pt At' Span Gbs Gts Dom Byt Kt
eq_refl eq_refl eq_refl(proj1 Trt)(fun X A _=>A))as(Rt&Et).
exists prior;split;[exists c|exact FloorKeep];refine(conj Nt(conj Capt(conj _(conj _(conj Rt(conj Ot(conj Et Cv))))))).
- exists top,outer,rws;split;[exact Reg|split;[lia|split;[exact Id|split;[exact Dir'|split;[exact Ptrt|split;[exact Keyst|exact Innert]]]]]].
- rewrite<-Id;apply(YedW t tx log(Yx outer)rws prior);[intros p0 Rp;apply Reg;exact Rp|exact Tgt].
Qed.
End QbkI.
Module QbkJ.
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
Import QaA QlS Qjp Qb8m Qb8q Qb8H QY QT Qa2 QU QsD QGl Qsq Qr8 QaD QkZ QQ Qa6 QgH QSw Qg2 Qb9 Qoy Qb8E Qbh QaR QTW QN Qaq QdC Qas Qaz Qb90 QaQ QuY Qae Qa3 Qea Qbq QaW.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Lemma YguY {F}(s t:state 64 F)r:panSem.code s=Yh ->evaluate(Yi guestFn_htab_set,s)=(r,t) ->forall key,List.In key[journal_key;strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros C Run key K.
exact(YbI _ _(@YmU F key) (Yi guestFn_htab_set)ltac:(destruct K as[<-|[<-|[<-|[]]]];vm_compute;reflexivity)s t r C Run).
Qed.
Lemma YguZ {F}(s t:state 64 F)bs tx msg fence first(owns:word 64->N->Prop)hp0 row key tab ret:Y7 s bs tx msg fence first owns ->List.In row tx_rows ->mapped s ->Ya s(strlit "t")tab ->Yj s tx(record_offset row)=Word tab ->Ya s(strlit "key")key ->Ya s(strlit "value")(n2w 1) ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->List.In(record_offset row) [8;24;40;56] ->Yo s hp0 ->Yf4O s t tx hp0.
Proof.
intros Tables Member M T Field Key V Body.
pose proof Tables as(hp&old&fresh&warm&H&Al&Limit&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bound).
destruct(Ybn s tx tx_rows fresh row Tx Member)as(pre&item&post&ListEq& (Slot&_)).
assert(In:List.In item((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite ListEq;apply in_elt).
pose proof(proj2 Slot)as WordAt;rewrite Field in WordAt;injection WordAt as ->.
pose proof(proj1(proj1 Group item In))as Re.
intros Read Ptr0 off r I SlotR Tr b len a Seg Cell.
pose proof(Yc3 s hp hp0 H Ptr0)as Eq;subst hp0.
destruct(YWG off I)as(spec&InSpec&Mut&Eq);subst off.
destruct(Ybn s tx tx_rows fresh spec Tx InSpec)as(preR&q&postR&PartsR& (Sq&_)).
assert(Iq:List.In q fresh)by(rewrite PartsR;apply in_elt).
assert(Im:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;exact Iq).
pose proof(proj1(proj1 Group q Im))as Rq.
assert(q=r)by(apply(Ya8 s hp hp q r Rq(proj1 Tr));pose proof(proj2 Sq);congruence).
subst r.
rewrite map_app in ND.
pose proof(proj1(YMR _ _ ND))as Dist.
assert(Ne:Yx item<>Yx q).
{ rewrite map_app in Dist.
refine(Yf59 s tx _ _ Tx(proj2(YMR _ _ Dist))row spec _ _ Member InSpec _ Slot Sq).
intro E;apply Mut;now rewrite<-E. }
pose proof(proj2 Group item q In Im Ne)as Peer.
destruct Rq as(Base&_&Str&Rep).
destruct(Ycw s hp _ _ _ _ Rep Base Str b len Seg)as(Low&Size&End).
exact(Ykr s t hp item key(n2w 1)ret Re H Limit M T Key V Body b len a Low Size End(proj1(Yfk _ _)Peer b len Seg)Cell).
Qed.
Theorem Ygua {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ws row kb tab ret:let buf:=YE bs in
let Rows:=fun st=>Ybw st bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
let Cache:=fun st=>YbG st ws row kb bs pl rows n bo arr tx log builder msg fence first in
mapped s ->Yak bs tx ->w2n log+YJ<=w2n tx ->Ybv s bs pl rows n bo arr tx log builder msg fence first ->Yj s tx 24=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")buf ->Ya s(strlit "value")(n2w 1) ->Rows s ->Cache s ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Rows t/\Cache t.
Proof.
intros buf RowsP Cache M Order After(Ready&Index&Floor&Links)Field T K V Rows Prefix Run.
set(spec:=Build_record_table 24 52 56 32).
assert(Member:List.In spec tx_rows)by(right;right;now left).
destruct(Links spec Member)as(hp&item&H&Slot&Row).
change(Yj s tx 24=Word(Yx item))in Slot.
rewrite Slot in Field;injection Field as<-.
pose proof Ready as(h&_&_&_&Ptr&Al&Limit&_).
pose proof(Yc3 s hp h H Ptr)as E;subst h.
assert(Size:Yau item=52).
{ destruct(YyY s bs pl rows n bo arr tx log builder msg fence first spec(Yx item)Ready Member Slot)as(h&actual&Hp&_&Addr&Binding&Actual&_).
pose proof(Yc3 s hp h H Hp)as E;subst h.
rewrite<-(Ya8 s hp hp actual item Actual(proj1 Row)Addr).
exact(proj1(proj2 Binding)). }
assert(Query:YJX(Yx item)(array_order(table_arrays_at item))
(YcX(table_arrays_at item))buf hp(Yau item)).
{ left;left;apply(YdcW s bs tx spec item Floor Member(proj2 Order)Slot);lia. }
split.
2:{ exact(Yfx4 s t ws row kb bs pl rows n bo arr tx log builder msg fence first transaction_fields spec item hp buf(n2w 1)ret
Prefix Member Slot Row H Al Limit Query M T K V Run). }
pose proof Rows as(_& (_&_&_&_&_&RM&_&Ext&_) &_).
pose proof(Yf46 s bs pl rows n bo arr tx log builder msg fence first L RM Ext)as Tables.
set(O:=YGq(YS bs pl rows n bo arr tx log builder fence first)L).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
destruct(Yf5f s t bs pl rows n bo arr tx log builder msg fence first O transaction_fields spec item hp buf(n2w 1)ret
Tables BsR TxR MsgR Member Slot Row H Al Limit Query M T K V Run)as(stop&target&Stop& (Grow&_) &_&_&_&Own&Keep).
pose proof(YguZ s t bs tx msg fence first O hp spec buf _ ret Tables Member M T Slot K V Run(or_intror(or_introl eq_refl))H)as Mutable.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&B&_).
assert(Inner:forall q b len a,List.In q L ->YZ q b len ->YB b len a ->memory t a=memory s a).
{ intros q b len a I Seg Cell;apply(Keep b len a);[right;exists q;auto|exact Cell]. }
pose proof(Yf47 s t bs pl rows n bo arr tx log builder msg fence first L hp stop RM Ext H Stop Grow Dom B Inner Own)as Et.
destruct RM as(h&old&fresh&warm&Lay).
pose proof(Yc3 s hp h H(proj1 Lay))as E;subst h.
clear Al.
destruct Own as(top&old' &fresh' &warm' &Pt&Al&Hi&BT&TF&FM&MF&Fh&Bs&Ts&Bl&Tl&Wl&Gr&ND&Bounds).
pose proof(Yc3 t stop top Stop Pt)as E;subst top.
pose proof Lay as(_&_&_&_&_&_&_&_&Bs0&Ts0&_).
refine(Yf4P s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp stop old fresh warm old' fresh' warm' L
Rows Lay _ Grow After Dom B _ _ _ Et Mutable _).
- refine(conj Pt(conj Al(conj Hi(conj BT(conj TF(conj FM(conj MF(conj Fh(conj Bs(conj Ts(conj Bl(conj Tl(conj Wl(conj _(conj ND _))))))))))))))).
+exact(Yf2S t stop _ O _(fun b len Own=>or_introl Own)Gr).
+intros b len Own;exact(Bounds b len(or_introl Own)).
- intros name I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];try congruence;apply(YguY s t _(proj1 M)Run);cbn;auto.
- intros a Cell;exact(Keep tx 72 a TxR Cell).
- intros a Cell;apply(Keep log YJ a);[left;left;left;right;right;right;left;right;split;reflexivity|exact Cell].
- intros q I b len a;exact(Inner q b len a I).
Qed.
End QbkJ.
Module QbkK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qbe QbNC Qjp QOZ QbN0 QY QT QbLh Qb09 QU Qax QdI Qr8 Qair QaD QQ Qa6 Qdu Qfb QdT Qaf Qao QacO QJ QbLf Qah QN QdC Qaz QbLm Qbv Qam QCI.
Open Scope N_scope.
Local Abbreviation clear_storage:= (Yi guestFn_destroy_storage).
Local Abbreviation table_set:= (Yi guestFn_htab_set).
Local Abbreviation Yus:= (Yi guestFn_sk_make).
Local Definition mark_call f:=bool_decide(f=strlit "htab_set").
Local Definition key_call f:=bool_decide(f=strlit "sk_make").
Local Definition storage_clear_summarized_call f:=mark_call f||key_call f||bool_decide(f=strlit "jdel").
Local Definition clear_site(p:prog 64):bool:=match p with Call _ f _|DecCall _ _ f _ _=>storage_clear_summarized_call f|_=>false end.
Local Definition clear_names:=Eval vm_compute in call_closure 5000[](Qdu.callees clear_storage).
Local Definition in_clear f:=existsb(fun k=>bool_decide(k=f))clear_names.
Local Definition prefix_callee f:=arithmetic_reader 10 f||mark_call f||key_call f.
Local Definition prefix_leaf p:=arithmetic_read_only(arithmetic_reader 10)p.
Local Example storage_clear_prefix_checked:forallb(YaG clear_site in_clear)(functions guestAst)=true/\
reached_prefix_check clear_site in_clear prefix_leaf prefix_callee clear_storage=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Example clear_prefix_decls:FLOOKUP Yh(strlit "htab_set")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(table_set,One)) /\
FLOOKUP Yh(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yus,One)) /\
YeH(strlit "htab_set")=true/\YeH(strlit "sk_make")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate Yh arithmetic_reader arithmetic_read_only.
Theorem Ygub {F}(en caller:state 64 F)bs pl rows n bo arr tx log builder msg fence first floor kbuf address lo L ws item kb:let Rows:=fun st=>Ybw st bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
let Cache:=fun st=>YbG st ws item kb bs pl rows n bo arr tx log builder msg fence first in
mapped en ->Ybv en bs pl rows n bo arr tx log builder msg fence first ->Yak bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->Rows en ->Cache en ->reached clear_storage en YIr caller ->
(forall z t ret tab,reached clear_storage en table_set z ->Ybv z bs pl rows n bo arr tx log builder msg fence first ->Yj z tx 24=Word tab ->Ya z(strlit "t")tab ->Ya z(strlit "key")(YE bs) ->Ya z(strlit "value")(n2w 1) ->Rows z ->Cache z ->evaluate(table_set,z)=(Some(panSem.Return ret),t) ->Rows t/\Cache t) ->Rows caller/\Cache caller.
Proof.
intros Rows Cache Map(Ready&Reads&Floor&Linked)Order Key High After R0 C0 At Setter.
set(P:=fun s=>Rows s/\Cache s).
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
assert(Same:forall s t,Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Data Dom Byte(Rs&Cs);split.
- refine(Yyr s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After _ Rs).
exact(conj(f_equal snd Data)(conj Dom(conj Byte(fun c _=>f_equal(fun m=>m c)(f_equal fst Data))))).
- exact(YfyZ s t ws item kb bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Cs). }
assert(Seed:P en)by exact(conj R0 C0).
assert(Fit:w2n(YE bs)+52<=dimword 64).
{ pose proof(proj2 Order);pose proof(w2n_lt tx);lia. }
assert(Mark:clear_site YIr=true)by(vm_compute;reflexivity).
destruct storage_clear_prefix_checked as(Closed&Prefix).
refine(Ydci clear_storage en P Same Map clear_site in_clear prefix_leaf prefix_callee
clear_storage en YIr caller _ _ Closed Prefix(reached_root _ _)Seed At Mark).
- intros p Good s r t Visit Live Run Flow.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exact(Same s t(Ydq _(@YbV F 10)p Good s t r(YP _ _(proj1 Map)_ _ Visit)Run)Dom Byte Live).
- intros p name xs Good Here s body ls rt r t Visit Live Enter Run Flow.
unfold prefix_callee in Good;repeat rewrite orb_true_iff in Good;destruct Good as[[Read|Write]|Make].
all:pose proof(YP _ _(proj1 Map)_ _ Visit)as Code.
all:pose proof Enter as(vs&Operands&Lookup&Tick).
+rewrite Code in Lookup.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exact(Same s t(@YbV F 10 name Read vs body ls rt Lookup(set_locals ls(dec_clock s))t r Code Run)Dom Byte Live).
+unfold mark_call in Write;apply bool_decide_spec in Write;subst name.
destruct(YcD s t(strlit "htab_set")xs body ls rt r Code(proj1(proj2(proj2 clear_prefix_decls)))Enter Run Flow)as(ret& ->).
pose proof(Yaj s _ _ _ _ _ _ _ _ Code(proj1 clear_prefix_decls)Lookup)as ->.
set(z:=set_locals ls(dec_clock s))in*.
assert(Entered:reached clear_storage en table_set z).
{ refine(reached_child _ _ _ _ _ _ Visit _).
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Enter).
- exact(bound_run _ _ _ _ _ _ _ _ _ Enter). }
pose proof(YTK en s p(strlit "htab_set")xs
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Linked Visit Here
ltac:(vm_compute;reflexivity))as Init.
destruct Init as(Tables&Indexes&Ordered&Links&_).
pose proof(Yel s z bs pl rows n bo arr tx log builder msg fence first
eq_refl eq_refl eq_refl(conj Tables(conj Indexes(conj Ordered Links))))as Tz.
pose proof Tables as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
destruct(Y07 en z tx(proj1 Map)Entered Ts)as(tab&key&_&Field&T&K&V).
destruct(Same s z eq_refl eq_refl eq_refl Live)as(Rz&Cz).
exact(Setter z t ret tab Entered Tz Field T(Yfud en s p xs(YE bs)ls rt(proj1 Map)Key Fit Visit Here Enter)V Rz Cz Run).
+unfold key_call in Make;apply bool_decide_spec in Make;subst name.
destruct(YcD s t(strlit "sk_make")xs body ls rt r Code(proj2(proj2(proj2 clear_prefix_decls)))Enter Run Flow)as(ret& ->).
pose proof(Yaj s _ _ _ _ _ _ _ _ Code(proj1(proj2 clear_prefix_decls))Lookup)as ->.
set(z:=set_locals ls(dec_clock s))in*.
assert(Entered:reached clear_storage en Yus z).
{ refine(reached_child _ _ _ _ _ _ Visit _).
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Enter).
- exact(bound_run _ _ _ _ _ _ _ _ _ Enter). }
assert(Installed:FLOOKUP(globals z)sk_key=Some(ValWord(YE bs))).
{ rewrite(Ym9 en z clear_storage Yus(or_intror(or_introl eq_refl))(proj1 Map)Entered).
- exact Key.
- do 2 right;left;reflexivity. }
destruct(Yjw z t(YE bs)ret Code Installed Fit Run)as(Names&Words).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
destruct(Same s z eq_refl eq_refl eq_refl Live)as(Rz&Cz).
split.
*exact(YDw z t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L(proj1 Order)High After Names Domain Byte Words Rz).
*exact(Y2T z t ws item kb bs pl rows n bo arr tx log builder msg fence first Cz Order Names Domain Byte Words).
Qed.
End QbkK.
Module QbkL.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbNC Qjp QbkG QbkH QbkI QbkJ QbkK QOZ Qee QbNG Qar QY QT QSL QbLh QU Qbj5 Qr8 QaD QQ Qa6 Qab QJ Qac Qah Qaa QN QdC QG Qaz QbLm Qbv QaQ QD4 Qm5 QmR.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation commit:= (Yi guestFn_modify_state_commit).
Local Abbreviation clear_storage:= (Yi guestFn_destroy_storage).
Local Abbreviation Rows:=(fun L(x:S)=>Ybw x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L).
Local Abbreviation Cache:=(fun ws item kb(x:S)=>YbG x ws item kb bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation jdel:=(Yi guestFn_jdel).
Local Abbreviation Tables:=(fun x:S=>Ybv x bs pl rows n bo arr tx log builder msg fence first).
 
Theorem Yguc start u t ret L ws item kb:mapped start ->reached QG.entry_call start clear_storage u ->88<=w2n ws ->w2n ws+40<=w2n bs ->YtZ log L item ->Yak bs tx ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->Tables u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)) ->Rows L u ->Cache ws item kb u ->evaluate(clear_storage,u)=(Some(panSem.Return ret),t) ->Rows L t/\Cache ws item kb t.
Proof.
intros M Visit Base Span Gap Order KeyGap After Init Key Ru Cu Run.
pose proof(path_mapped _ _ _ _ M Visit)as Map.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
set(P:=fun x:S=>Rows L x/\Cache ws item kb x).
assert(Same:forall a b:S,Yy b=Yy a ->memaddrs b=memaddrs a ->be b=be a ->P a ->P b).
{ intros a b Data Dom Byte(Ra&Ca);split.
- refine(Yyr a b bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L Before After _ Ra).
exact(conj(f_equal snd Data)(conj Dom(conj Byte(fun c _=>f_equal(fun m=>m c)(f_equal fst Data))))).
- exact(YfyZ a b ws item kb bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Ca). }
destruct(Yfur u t ret(proj1 Map)Run)as[Early|(caller&z&last&value&At&Seen&Entry&Eval&Exit)].
- destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
exact(Same u t Early Domain Byte(conj Ru Cu)).
- assert(Pre:P caller).
{ refine(Ygub u caller bs pl rows n bo arr tx log builder msg fence first first(n2w 0)address lo L ws item kb
Map Init Order Key KeyGap After Ru Cu At _).
intros x y rv tab Entered Tx Field T K V Rx Cx Step.
exact(Ygua x y bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L ws item kb tab rv(path_mapped _ _ _ _ Map Entered)Order After Tx Field T K V Rx Cx Step). }
destruct(Same caller z(f_equal(@Yy _)Entry)(f_equal memaddrs Entry)(f_equal be Entry)Pre)as(Rz&Cz).
refine(Same last t(f_equal(@Yy _)Exit)(f_equal memaddrs Exit)(f_equal be Exit)_).
pose proof Init as(Ready&Reads&Floor&Links).
destruct(YTK u caller YIr(strlit "jdel")Y6z
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Links At
ltac:(split;reflexivity)ltac:(vm_compute;reflexivity))as(R&Indexes&Ordered&Linked&Whole&Scratch&Message).
pose proof(Yel caller z _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yy _)Entry)(f_equal memaddrs Entry)(f_equal be Entry)
(conj R(conj Indexes(conj Ordered Linked))))as Tz.
assert(Eq:Yj z tx 32=Yj u tx 32).
{ change(Yj(Yl z)tx 32=Yj u tx 32);rewrite Entry;exact(Whole 32 ltac:(lia)). }
pose proof(Yn _ _ _ _ _ _ Visit Seen)as Path.
pose proof(proj1 Init)as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
destruct(YXD u z tx(proj1(path_mapped _ _ _ _ M Visit))Seen Ts)as(tab&addr&_&Slot&T&K).
rewrite<-Eq in Slot.
pose proof Rz as(prior& (rn&State) &_).
pose proof State as(_&_& (_&outer&_&_&_&Id& (_& (_&Field) &_) &_) &_).
rewrite Slot in Field;injection Field as A.
assert(tab=address)by congruence;rewrite H in T,Slot.
assert(High:w2n tx+72<=w2n address).
{ exact(proj1(proj2(proj2 Tz))(Build_record_table 32 20 24 8)address ltac:(do 3 right;now left)Slot). }
destruct(YgsO z addr bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(path_mapped _ _ _ _ M Path)Before After High T K(ex_intro _ rn(ex_intro _ prior(ex_intro _ L State))))as(_&_&_&Updates).
pose proof(YguX QG.entry_call start z last addr value bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L
M ltac:(lia)ltac:(lia)Before After Path Eval T K Rz Updates)as Last.
split;[exact Last|].
pose proof Last as(_& (_&_&_&_&_&RM&_) &_).
exact(YguV start z last addr value bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L ws item kb
M Before ltac:(lia)After T K Rz Base Span Cz Gap RM Path Eval).
Qed.
Theorem Ygud start u t ret L ws item kb:mapped start ->reached QG.entry_call start clear_storage u ->88<=w2n ws ->w2n ws+40<=w2n bs ->YgC bs pl bo tx log msg fence L item ->Yak bs tx ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->Tables u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)) ->Rows L u ->Cache ws item kb u ->evaluate(clear_storage,u)=(Some(panSem.Return ret),t) ->Rows L t/\Cache ws item kb t.
Proof.
intros M Visit Base Span Gap.
exact(Yguc start u t ret L ws item kb
M Visit Base Span(Ygu7 bs pl bo tx log msg fence L item Gap)).
Qed.
Theorem Ygue start u t ret ca L ws item kb:mapped start ->reached QG.entry_call start commit u ->88<=w2n ws ->w2n ws+40<=w2n bs ->YtZ log L item ->Yak bs tx ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->Tables u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)) ->Rows L u ->Cache ws item kb u ->Ya u(strlit "addr")ca ->(YcL bs ca \/YiO u bs tx msg fence first ca) ->evaluate(commit,u)=(Some(panSem.Return ret),t) ->Rows L t/\Cache ws item kb t.
Proof.
intros M Visit Base Span Gap Order High After(RM&Index&Floor&All)Key Ru Cu Arg Read Run.
pose proof Ru as(_& (_&_&_& (hp&outer&registry&_&_&_&Dir&_) &_) &_).
pose proof Dir as(_&_&_&_&_&_&J&Cap&_).
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
refine(YguT start u t first(n2w 0)address lo L ws item kb bs pl rows n bo arr tx log builder msg fence first ret ca
M Visit ltac:(lia)Base Span Gap Ru Cu _(path_mapped _ _ _ _ M Visit)RM Index Floor All Order Key Before After J Cap Arg Read Run).
intros x y v Site R I F Links Installed Rx Cx Eval.
exact(Yguc start x y v L ws item kb M(Yn _ _ _ _ _ _ Visit Site)Base Span Gap Order High After(conj R(conj I(conj F Links)))Installed Rx Cx Eval).
Qed.
Theorem Yguf start u t ret ca L ws item kb:mapped start ->reached QG.entry_call start commit u ->88<=w2n ws ->w2n ws+40<=w2n bs ->YtZ log L item ->Yak bs tx ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->Tables u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)) ->Rows L u ->Cache ws item kb u ->Ya u(strlit "addr")ca ->Ycv bs tx msg fence first u ca ->evaluate(commit,u)=(Some(panSem.Return ret),t) ->Rows L t/\Cache ws item kb t.
Proof.
intros M Visit Base Span Gap Order High After Live Key Ru Cu Arg Read Run.
exact(Ygue start u t ret ca L ws item kb M Visit Base Span Gap Order High After Live Key Ru Cu Arg(QJj.YLg _ _ _ _ _ _ _ Read)Run).
Qed.
Theorem commit_layout start u t ret ca L ws item kb:mapped start ->reached QG.entry_call start commit u ->88<=w2n ws ->w2n ws+40<=w2n bs ->YgC bs pl bo tx log msg fence L item ->Yak bs tx ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->Tables u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)) ->Rows L u ->Cache ws item kb u ->Ya u(strlit "addr")ca ->Ycv bs tx msg fence first u ca ->evaluate(commit,u)=(Some(panSem.Return ret),t) ->Rows L t/\Cache ws item kb t.
Proof.
intros M Visit Base Span Gap.
exact(Yguf start u t ret ca L ws item kb
M Visit Base Span(Ygu7 bs pl bo tx log msg fence L item Gap)).
Qed.
End Loss.
End QbkL.
Module QbkM.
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
Import QaA Qjp Qbbr QSa QbSD Qar QMj Qsq Qan Qr8 QaD QkZ Qd6 Qbh QaI QN Qaq Qas Qae Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Lemma Ygug {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp old fresh warm L:Ybw s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->Ygq s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->w2n log+YJ<=w2n tx ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
(forall a,Y7V bs tx msg log(L++(old++fresh)++warm)a ->memory t a=memory s a) ->
(exists stop,Yo t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yz) ->Ybw t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros Rows Lay After Dom Byt Counters Bs Ts Keep(stop&Pt&At&Span).
pose proof Rows as(prior& (rn&_&_&_&_&_&_&Ext&_) &_).
destruct(Ext hp old fresh warm Lay)as(Gr&Ne).
assert(Row:forall r,List.In r(L++(old++fresh)++warm) ->forall b len a,YZ r b len ->YB b len a ->memory t a=memory s a).
{ intros r I b len a Seg Cell;apply Keep;left;right;right;right;exists r,b,len;auto. }
assert(Layt:Ygq t bs pl rows n bo arr tx log builder msg fence first stop old fresh warm).
{ apply(YqZ s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm Lay Pt At Span Bs Ts Dom Byt).
intros a[B|[T|[M|(r&b&len&I&Seg&Cell)]]].
- apply Keep;left;now left.
- apply Keep;left;right;now left.
- apply Keep;left;right;right;now left.
- exact(Row r(in_or_app _ _ _(or_intror I))b len a Seg Cell). }
assert(Keys:forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap";strlit "ts";strlit "bs"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];first[exact Bs|exact Ts|apply Counters;cbn;tauto]. }
apply(Yf4I s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp stop old fresh warm L
Rows Lay Layt(proj1 Span)After Dom Byt Keys).
- intros a Cell;apply Keep;left;right;now left.
- intros a Cell;apply Keep;now right.
- intros _;split.
2:{ intros r I;apply(Row r);apply in_app_or in I;apply in_or_app;destruct I as[I|I];[now left|right;apply in_or_app;left;apply in_or_app;now right]. }
assert(Gt:Yc1 t stop(YS bs pl rows n bo arr tx log builder fence first)(L++(old++fresh)++warm)).
{ apply(YkI s t hp stop _ _ Gr(proj1 Span)Dom Byt).
intros r b len x I Seg Cell;exact(Row r I b len x Seg Cell). }
intros hq o2 f2 w2 Lay2.
pose proof Layt as(_&_&_&_&_&_&_&_&_&_&Bl&Tl&Wl&_).
pose proof Lay2 as(Hq2&_&_&_&_&_&_&_&_&_&Bo&To&Wo&Gr2&_).
pose proof(Yc3 t stop hq Pt Hq2)as Eq;subst hq.
assert(RdA:forall x,List.In x((old++fresh)++warm) ->Ybd t stop x)by(intros x I;exact(proj1(proj1 Gt x(in_or_app _ _ _(or_intror I))))).
assert(RdB:forall x,List.In x((o2++f2)++w2) ->Ybd t stop x)by(intros x I;exact(proj1(proj1 Gr2 x I))).
assert(Eo:o2=old)by(apply(Yye t bs _ stop stop o2 old Bo Bl);intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;left;exact I).
assert(Ef:f2=fresh)by(apply(Yye t tx _ stop stop f2 fresh To Tl);intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;right;exact I).
assert(Ew:w2=warm)by(apply(Yye t msg _ stop stop w2 warm Wo Wl);intros x I;[apply RdB|apply RdA];apply in_or_app;right;exact I).
subst o2 f2 w2;exact(conj Gt Ne).
Qed.
 
Theorem fresh_layout {F}(x z:state 64 F)hp stop bs pl rows n bo arr tx log buf msg fence first address lo L ws item kb:let builder:=BuilderKeyBuffer buf in
fresh_output x z hp stop ->w2n YG<=w2n bs ->w2n YG<=w2n ws ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Ybw x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L ->YbG x ws item kb bs pl rows n bo arr tx log builder msg fence first ->Ybw z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L/\
YbG z ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros builder Out Floor WsLow Before After Rows Cache.
split.
2:{ exact(Ygaz x z hp stop bs pl rows n bo arr tx log buf msg fence first Out Floor ws item kb WsLow Cache). }
pose proof Rows as(prior& (rn&_&_&_&_& (h&old&fresh&warm&Lay) &_&Ext&_) &_).
pose proof(Yc3 x hp h(fresh_old _ _ _ _ Out)(proj1 Lay))as E;subst h.
refine(Ygug x z bs pl rows n bo arr tx first log _ address builder msg fence first lo hp old fresh warm L
Rows Lay After(fresh_domain _ _ _ _ Out)(fresh_byte _ _ _ _ Out)_(fresh_globals _ _ _ _ Out(strlit "bs")ltac:(discriminate)) (fresh_globals _ _ _ _ Out(strlit "ts")ltac:(discriminate))_(ex_intro _ stop(conj(fresh_new _ _ _ _ Out)(conj(fresh_aligned _ _ _ _ Out)(fresh_span _ _ _ _ Out))))).
- intros k I;apply(fresh_globals _ _ _ _ Out);destruct I as[<-|[<-|[<-|[]]]];discriminate.
- pose proof Lay as(_&_&_&BT&TF&FM&Top&FH&_).
pose proof(proj1(Ext hp old fresh warm Lay))as Gr.
intros a[[B|[T|[M|(r&b&len&I&Seg&Cell)]]]|J];apply(fresh_low _ _ _ _ Out);try solve[unfold YB in*;lia].
all:destruct(proj1(proj1 Gr r I))as(Base&Width&Wide&Rep);destruct(Ycw x hp _ _ _ _ Rep Base Wide b len Seg)as(Lb&_&End);assert(Early:YS bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))by(left;left;right;right;right;right;right;split;reflexivity);pose proof(proj2(proj1 Gr r I)_ _ _ _ Early Seg)as Away;unfold YB in Cell;unfold YV in Away;change(w2n(n2w 88:word 64))with 88 in Away;lia.
Qed.
End QbkM.
Module Q7J.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjh QaA QbMX Qjp Qhe QbVB Qee QbjO QbjP Qbd Qar QT QU Qan Qr8 Qaj QaD QgB QaH QQ Qa9 Qai Qbs QJ Qb8 QeI Qb9 Qaa Qain QaI QN QdC Qas QG QaQ Qae Qbq QaW Qcp.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Import ListNotations.
Local Opaque evaluate guestAst Yh.
Lemma transfer_low_key {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first key:Yao s bs pl rows n bo arr tx log builder msg fence first/\ YbZ s bs tx ->w2n key+27<=w2n bs+80 ->Yd6 s bs tx key.
Proof.
intros((hp&old&fresh&warm&H&Al&Lim&BT&Th&Fm&Msg&Top&BG&TG&Block&Tx&Warm&Group&ND&Bounds) & (ha&a&Ha&Sa&Ra&Wa) &hb&b&Hb&Sb&Rb&Wb)Low.
unfold Yo in Ha,Hb;rewrite H in Ha,Hb;injection Ha as<-;injection Hb as<-.
assert(O:YS bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))by(left;left;unfold Ybq;right;right;right;right;right;auto).
destruct(Bounds _ _ O)as(_&Len&_).
assert(Carry:forall base specs items spec q,(forall r,List.In r items ->List.In r((old++fresh)++warm)) ->List.Forall2(YaR s base)specs items ->List.In spec specs ->Yan s base(record_offset spec)(Yx q) ->YaP s hp q ->Yau q=20 ->Y7t hp q key).
{ intros base specs items spec q Side Re In Slot R Width;destruct(Ybn s base specs items spec Re In)as(pr&actual&po&Eq&Sa0&_).
assert(I:List.In actual((old++fresh)++warm))by(apply Side;rewrite Eq;apply in_elt).
destruct(proj1 Group actual I)as(Ready&Away).
assert(Same:q=actual)by(apply(Ya8 s hp hp q actual(proj1 R)Ready);pose proof(proj2 Slot);pose proof(proj2 Sa0);congruence).
subst actual;left;rewrite Width;destruct(Away _ _ _ _ O(or_introl(conj eq_refl eq_refl)))as[Sep|Sep];change(w2n(n2w 88:word 64))with 88 in Sep;pose proof(proj1 Ready)as Base;unfold sourceBase in Base;lia. }
right;split.
- exists hp,a;split;[exact H|split;[exact Sa|split;[exact Ra|split;[exact Wa|]]]].
apply(Carry tx tx_rows fresh(Build_record_table 8 20 24 32)a);[intros;apply in_or_app;left;apply in_or_app;auto|exact Tx|left;reflexivity|exact Sa|exact Ra|exact Wa].
- exists hp,b;split;[exact H|split;[exact Sb|split;[exact Rb|split;[exact Wb|]]]].
apply(Carry bs(block_rows++[YaF])old YaF b);[intros;apply in_or_app;left;apply in_or_app;auto|exact Block|apply in_or_app;right;left;reflexivity|exact Sb|exact Rb|exact Wb].
Qed.
Theorem Yguh input ctxt s0 k sys y z v lower ws item kb bs pl rows n bo arr tx log buf address msg fence first lo items key:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let R:=fun x=>Ybw x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items in
let C:=fun x=>YbG x ws item kb bs pl rows n bo arr tx log builder msg fence first in
reached QG.entry_call start main sys ->reached main sys(Yi guestFn_get_account)y ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Yi guestFn_get_account,y)=(Some(panSem.Return v),z) ->lower<=clock z ->Yba start ws ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Ybv y bs pl rows n bo arr tx log builder msg fence first ->Ya y(strlit "addr")key ->Ycv bs tx msg fence first y key ->R y ->C y ->R z/\C z.
Proof.
intros D start main builder R C Sys Path U P Run Bound Work Sponge Before After(Tables&Ix&_)A Key Rows Cache.
destruct Key as[Sep|New].
- assert(Mode:Yd6 y bs tx key).
{ destruct Sep as[Low|Hi];[exact(transfer_low_key y bs pl rows n bo arr tx log builder msg fence first key(conj Tables Ix)Low)|now left]. }
destruct(Yf5 y bs tx key Ix Mode)as(Kp&Kb).
split.
+exact(YgLt input ctxt s0 k y z v lower bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items
D(Yn _ _ _ _ _ _ Sys Path)U P Run Bound Sponge Before After key Kp Kb A Rows).
+exact(Yfx5 input ctxt s0 k sys y z v lower ws item kb bs pl rows n bo arr tx log builder msg fence first
D Sys Path U P Run Bound Work Sponge key Kp Kb A Cache).
- assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(Ylf y bs tx msg fence first key
New Ix)as(Tx&Bl).
split.
+exact(Ygsn input ctxt s0 k lower sys y z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items key v
D M0 Sys Path U P Rows Before After Sponge Tx Bl A Run Bound).
+exact(Ygsm input ctxt s0 k lower sys y z ws item kb bs pl rows n bo arr tx log builder msg fence first key v
D M0 Sys Path U P Cache Work Sponge Tx Bl A Run Bound).
Qed.
End Q7J.
Module QbkN.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qais QfI Qbe QaB QY QT QU Qvc QQ QaWS Qab Qac Qah Qaf QJ Qbm QN QdC Qa2b Qae Qbo Qam Qait Qay Qad.
Open Scope N_scope.
Local Abbreviation getter:=(Yi guestFn_get_account).
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Local Abbreviation fields:=(Comb[One;One;One;One]).
Local Abbreviation end_return:=(panLang.Return(Const(n2w 0))).
Local Definition add_amount:prog 64:=panLang.Call(Some(Some(Local,strlit "nb"),None))(strlit "u256_add")
[panLang.Load fields(Op asm.Add[Var Local(strlit "r");Const(n2w 8)]);Var Local(strlit "amount")].
Local Definition commit_receiver:prog 64:=panLang.Call(Some(None,None))(strlit "modify_state_commit")
[Var Local(strlit "recipient");Var Local(strlit "r")].
Local Definition receiver_balance_suffix:prog 64:=DecCall(strlit "r")One(strlit "get_account")[Var Local(strlit "recipient")]
(Seq(Y9B(strlit "r"))
(Seq add_amount(Seq(Ydcz(strlit "r"))(Seq commit_receiver end_return)))).
Local Example receiver_callees:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(getter,One)) /\
FLOOKUP Yh(strlit "u256_add")=Some([(strlit "a",fields);(strlit "b",fields)],
(Yi guestFn_u256_add,fields)) /\
FLOOKUP Yh(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate Yh.
Theorem Ygui {F}(s t:state 64 F)(R:state 64 F->Prop)ret:
(forall u v,Yl v=Yl u ->R u ->R v) ->
(forall u,R u ->exists hp,Yo u hp/\alignment.aligned 3 hp/\w2n hp<=w2n Yz) ->
(forall u v hp top,mapped u ->mapped v ->R u ->table_heap_frame u v hp top ->(forall a,scratchStart<=w2n a ->memory v a=memory u a) ->
(forall key,key<>strlit "heap_ptr" ->FLOOKUP(globals v)key=FLOOKUP(globals u)key) ->R v) ->mapped s ->R s ->
(forall ls rt last v,entry_call s(strlit "get_account")[Var Local(strlit "recipient")]getter ls rt ->evaluate(getter,set_locals ls(dec_clock s))=(Some(panSem.Return v),last) ->R last) ->
(forall en last v,reached receiver_balance_suffix s commit en ->R en ->evaluate(commit,en)=(Some(panSem.Return v),last) ->R last) ->evaluate(receiver_balance_suffix,s)=(Some(panSem.Return ret),t) ->R t.
Proof.
intros Same GetHeap Carry Map Ready Read Commit Run.
unfold receiver_balance_suffix at 1 in Run.
destruct(YRv _ _ _ _ _ receiver_balance_suffix s s t ret(reached_root _ _)Run)as(vs&body&ls&shape&value&loaded&finish&Args&Lookup&_&ReadRun&AtCopy&Tail& ->).
pose proof(Yaj s _ _ _ _ _ _ _ _(proj1 Map)(proj1 receiver_callees)Lookup)as ->.
assert(EnterRead:entry_call s(strlit "get_account")[Var Local(strlit "recipient")]getter ls shape).
{ exists vs;refine(conj Args(conj Lookup _));intro Zero.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Args,Lookup,Zero in Run;discriminate. }
lazymatch type of Tail with evaluate(_,?pre)=_=>set(before:=pre)in*end.
assert(Live:R before)by exact(Same loaded before eq_refl(Read _ _ _ _ EnterRead ReadRun)).
destruct(GetHeap _ Live)as(hp&Ptr&Align&Hi).
destruct(YaD(Y9B(strlit "r"))_ before finish ret eq_refl Tail)as(copied&Copy&Suffix).
destruct(Ydd2 before copied(strlit "r")hp(path_mapped _ _ _ _ Map AtCopy)Ptr Align Hi Copy)as(Address&Fit&GlCopy&Heap&CopyHigh).
pose proof(reached_child _ _ _ _ _ _ AtCopy(seq_right_run _ _ _ _ Copy))as AtAdd.
destruct(YaD add_amount _ copied finish ret eq_refl Suffix)as(sum&Add&Rest).
destruct(Yc5 copied sum(Some(strlit "nb"))(strlit "u256_add")_ Add)as(fn&ls' &sh&v&out& (vals&Operands&L&Tick) &Calc&Data&Bind).
pose proof(YP _ _(proj1 Map)_ _ AtAdd)as C.
rewrite C in L.
pose proof(@Ytn F 8(strlit "u256_add")eq_refl vals fn ls' sh
L(set_locals ls'(dec_clock copied))out _ C Calc)as Pure.
assert(Arithmetic:Yy sum=Yy copied).
{ change(Yy(Yl sum)=Yy copied);rewrite Data;exact Pure. }
assert(SumPtr:Ya sum(strlit "r")hp).
{ unfold Ya in*;rewrite Bind;cbn[YD7];rewrite FLOOKUP_UPDATE;exact Address. }
destruct(YaUL copied sum(strlit "nb")(strlit "u256_add")_ _ _ _
ltac:(rewrite C;exact(proj1(proj2 receiver_callees)))Add)as(word&Bound&Width).
destruct(YaD(Ydcz(strlit "r"))_ sum finish ret eq_refl Rest)as(updated&Write&CommitTail).
assert(Room:w2n hp+56<dimword 64).
{ pose proof(proj2(table_heap_span _ _ _ _ Heap))as Limit.
change(w2n Yz)with 2952790016 in Limit.
change(dimword 64)with 18446744073709551616;lia. }
destruct(Ydd4 sum updated(strlit "r")hp word SumPtr Bound Width Room Write)as(Globals&Older).
destruct(evaluate_invariants _ _ _ _ Add)as(D1&_&E1&_).
destruct(evaluate_invariants _ _ _ _ Write)as(D2&_&E2&_).
destruct Heap as[Old Next Al Span Block Tx Dom Byte CopyKeep].
assert(Frame:table_heap_frame before updated hp(Yab hp(n2w 56))).
{ constructor.
- exact Old.
- unfold Yo;rewrite Globals,(f_equal snd Arithmetic:globals sum=globals copied);exact Next.
- exact Al.
- exact Span.
- rewrite Globals,(f_equal snd Arithmetic:globals sum=globals copied);exact Block.
- rewrite Globals,(f_equal snd Arithmetic:globals sum=globals copied);exact Tx.
- rewrite D2,D1;exact Dom.
- rewrite E2,E1;exact Byte.
- intros a Low;rewrite(Older a Low),(f_equal fst Arithmetic:memory sum=memory copied);exact(CopyKeep a Low). }
assert(Names:globals updated=globals before|+(strlit "heap_ptr",ValWord(Yab hp(n2w 56)))).
{ rewrite Globals,(f_equal snd Arithmetic:globals sum=globals copied);exact GlCopy. }
assert(HighFrame:forall a,scratchStart<=w2n a ->memory updated a=memory before a).
{ intros a High;rewrite(Ydd0 sum updated(strlit "r")hp word a SumPtr Bound Width ltac:(change(w2n hp+56<=w2n Yz);lia)High Write).
rewrite(f_equal fst Arithmetic:memory sum=memory copied);exact(CopyHigh a High). }
assert(Updated:R updated).
{ apply(Carry before updated hp _(path_mapped _ _ _ _ Map AtCopy) (YQ _ _ _ _ Write(YQ _ _ _ _ Add(YQ _ _ _ _ Copy(path_mapped _ _ _ _ Map AtCopy))))Live Frame HighFrame);intros name Diff;rewrite Names,FLOOKUP_UPDATE;destruct(decide _);congruence. }
pose proof(reached_child _ _ _ _ _ _ AtAdd(seq_right_run _ _ _ _ Add))as AtStore.
pose proof(reached_child _ _ _ _ _ _ AtStore(seq_right_run _ _ _ _ Write))as AtCommit.
destruct(YaD commit_receiver end_return updated finish ret eq_refl CommitTail)as(saved&Committed&Return).
apply Ypj in Return;subst finish.
destruct(Yc5 updated saved None(strlit "modify_state_commit")_ Committed)as(proc&locals' &result_shape&res&final&Entry&Call&Exit&_).
pose proof Entry as(argv&_&Look&_).
pose proof(Yaj updated _ _ _ _ _ _ _ _(YP _ _(proj1 Map)_ _ AtCommit)
(proj2(proj2 receiver_callees))Look)as ->.
assert(Entered:reached receiver_balance_suffix s commit(set_locals locals'(dec_clock updated))).
{ eapply reached_child;[eapply reached_child;[exact AtCommit|apply seq_left_run]|eapply called_run;exact Entry]. }
refine(Same final _ _(Commit _ _ _ Entered(Same updated(set_locals locals'(dec_clock updated))eq_refl Updated)Call)).
exact Exit.
Qed.
End QbkN.
Module QbkO.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QagO QT QCZ QU QbLr Q7r QaD QQw QaN QQ Qa6 Qab Qe8 QdT Qah Q43 Qaf Qao QJ Qbu Qaa QN QdC Qaz Qbv Qam.
Import QbkN.
Open Scope N_scope.
Local Abbreviation move:= (Yi guestFn_move_ether).
Local Abbreviation commit:= (Yi guestFn_modify_state_commit).
Local Abbreviation getter:= (strlit "get_account").
Local Abbreviation recipient_args:= ([Var Local(strlit "recipient")]).
Local Example recipient_suffix_checked:prefix_target Ydcj[]move=Some receiver_balance_suffix/\
Ydcj receiver_balance_suffix=true/\YN receiver_balance_suffix getter recipient_args.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate.
Import QagP QbLp Qaiv Qaiu Qbo Qae Qad QcR Qfb QaU.
Import alignment.
Local Example move_writer_decls:FLOOKUP Yh(strlit "acct_copy")=Some([(strlit "a",One)],(Yi guestFn_acct_copy,One)) /\
FLOOKUP Yh(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)) /\
YeH(strlit "acct_copy")=true/\YeH(strlit "modify_state_commit")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import QjF Qac.
Local Opaque Yh.
Theorem Yguj {F}(en t:state 64 F)(R:state 64 F->Prop)ret:mapped en ->R en ->
(forall u v,Yy v=Yy u ->memaddrs v=memaddrs u ->be v=be u ->R u ->R v) ->
(forall u,R u ->exists hp,Yo u hp/\aligned 3 hp/\w2n hp<=w2n Yz) ->
(forall u v hp top,mapped u ->mapped v ->R u ->table_heap_frame u v hp top ->(forall a,scratchStart<=w2n a ->memory v a=memory u a) ->
(forall key,key<>strlit "heap_ptr" ->FLOOKUP(globals v)key=FLOOKUP(globals u)key) ->R v) ->
(forall p args,YN p getter args ->YcF move en R p getter args) ->
(forall u v value,reached move en commit u ->R u ->evaluate(commit,u)=(Some(panSem.Return value),v) ->R v) ->evaluate(move,en)=(Some(panSem.Return ret),t) ->R t.
Proof.
intros M Init Same Heap Carry Read Commit Run.
destruct recipient_suffix_checked as(Check&Mark&Call).
destruct(YgK _ _ _ _ Check move en en t ret(reached_root _ _)Run)as(s&last&Path&Found&_&Suffix).
assert(Live:R s).
{ refine(Ydcs en s receiver_balance_suffix R M Init Same _ _ Found(orb_true_intro _ _(or_intror Mark))).
- intros p Store x outcome y Site _ StoreRun Flow.
pose proof(fun pre At=>YddM en pre R M Init Same Read At)as Before.
destruct(YddN en x y p outcome M(fun pre At=>Heap _(Before pre At))Store Site StoreRun Flow)as(pre&hp&Entry&Gl&High&Frame).
apply(Carry pre y hp _(path_mapped _ _ _ _ M Entry) (YQ _ _ _ _ StoreRun(path_mapped _ _ _ _ M Site)) (Before _ Entry)Frame High);intros name Diff;rewrite Gl,FLOOKUP_UPDATE;destruct(decide _);congruence.
- intros p f args Kind Here;unfold transfer_writer in Kind;repeat rewrite orb_true_iff in Kind.
destruct Kind as[[A|A]|A];apply bool_decide_spec in A;subst f;[exact(Read p args Here)| |].
all:intros x b ls rt r y Site Rx Enter Body Flow;pose proof(path_mapped _ _ _ _ M Site)as Mx.
+destruct(YcD x y _ args b ls rt r(proj1 Mx)(proj1(proj2(proj2 move_writer_decls)))Enter Body Flow)as(v& ->).
pose proof Enter as(vs&_&L&_);pose proof(Yaj x _ _ _ _ _ _ _ _(proj1 Mx)(proj1 move_writer_decls)L)as ->.
set(u:=set_locals ls(dec_clock x))in*;assert(Ru:R u)by(exact(Same x u eq_refl eq_refl eq_refl Rx)).
destruct(Heap _ Ru)as(h&Ptr&Al&Max).
pose proof(Yfuw u y h v Mx Ptr Al Max Body)as Frame.
destruct(YdVq u y h v Mx Ptr Max Body)as(_&Span&Gl&Range).
assert(High:forall a,scratchStart<=w2n a ->memory y a=memory u a).
{ intros a A;apply Range;right;change(w2n Yz<=w2n a)in A;lia. }
apply(Carry u y h _ Mx(YQ _ _ _ _ Body Mx)Ru Frame High);intros name Diff;rewrite Gl,FLOOKUP_UPDATE;destruct(decide _);congruence.
+destruct(YcD x y _ args b ls rt r(proj1 Mx)(proj2(proj2(proj2 move_writer_decls)))Enter Body Flow)as(v& ->).
pose proof Enter as(vs&_&L&_);pose proof(Yaj x _ _ _ _ _ _ _ _(proj1 Mx)(proj1(proj2 move_writer_decls))L)as ->.
exact(Commit _ y v(YbN _ _ _ _ _ _ _ _ _ Site Here Enter)(Same x(set_locals ls(dec_clock x))eq_refl eq_refl eq_refl Rx)Body). }
assert(End:R last).
{ refine(Ygui s last R ret _ Heap Carry(path_mapped _ _ _ _ M Found)Live _ _ Suffix).
- intros u v E;exact(Same u v(f_equal(@Yy F)E)(f_equal(@memaddrs 64 F)E)(f_equal(@be 64 F)E)).
- intros ls rt out v Enter Body;exact(Read _ _ Call s _ ls rt _ out Found Live Enter Body Logic.I).
- intros u out v At;exact(Commit u out v(Yn _ _ _ _ _ _ Found At)). }
destruct(YjU _ _ _ _ _ Path _ _ Suffix)as(done&Back&Frame);rewrite Run in Back;injection Back as<-.
exact(Same last t(f_equal(@Yy F)Frame)(f_equal(@memaddrs 64 F)Frame)(f_equal(@be 64 F)Frame)End).
Qed.
End QbkO.
Module QbkP.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics.
Import Qjp QbXY QbYb QbXV QbhP Qhe QbhR QbkL QbkM Qbk4 Qbf3 Qbk6 QSa QfM Qee QbXU QbYf QCu Qb6 Qyq Q7J QbkO QKp QEP Qar QT QCZ QU QcR Qan Qaj Qvc Qm5 QaD QQ QbS Qa6 Qfb Qab Qai QdT Qaf QJ Qb8 Qaa QN QdC QG Qaz Qbv Qam QCI QbLq Q1Y Qbk5.
Open Scope N_scope.
Local Abbreviation move:= (Yi guestFn_move_ether).
Local Abbreviation get:= (strlit "get_account").
Local Abbreviation account:= (Yi guestFn_get_account).
Local Example get_declaration:FLOOKUP Yh get=Some([(strlit "addr",One)],(account,One)) /\YeH get=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yh guestAst.
Import Parameters.
Theorem Yguk input ctxt initial k sys origin en fin value lower buf address lo kb
bs pl rows n bo arr tx log msg fence first sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>Ynj origin y bs pl rows n bo arr tx log buf address msg fence first lo kb in
let R:=fun s=>Ybv s bs pl rows n bo arr tx log builder msg fence first in
reached QG.entry_call start main sys ->reached main sys move en ->storage_layout start origin bs pl rows n bo arr tx log buf address msg fence first lo kb ->w2n(YE bs)+64<=w2n log ->Step en ->R en ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(move,en)=(Some(panSem.Return value),fin) ->lower<=clock fin ->w2n YG<=w2n bs ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->
(YcL bs sender \/Ycb en bs tx msg fence first sender) ->
(YcL bs recipient \/Ycb en bs tx msg fence first recipient) ->Yak bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->Step fin.
Proof.
intros D start main builder Step R Sys FromSys Layout High Initial Live Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange
Order Buffer Before After Log Cap.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qaj.YR guestAst(set_structs ctxt(sourceInitialState input))initial D)]).
pose proof(Yn _ _ _ _ _ _ Sys FromSys)as Root.
pose proof(path_mapped _ _ _ _ Map Root)as M.
set(P:=fun x=>Step x/\ R x/\ YLu en x bs tx msg fence first).
assert(Range:forall addr,YcL bs addr ->YoB tx addr).
{ pose proof(proj1 Live)as(h&old&fresh&warm&Ptr&Al&Max&BsTx&_).
intros addr[Older|Upper];[left;lia|right;exact Upper]. }
assert(Work:forall ws item,Qjp.YbG origin ws item kb bs pl rows n bo arr tx log builder msg fence first ->Qb8.Yba start ws).
{ intros ws item Prefix;destruct Layout as(w&row&_&W&_&_&_&C&_).
destruct(live_cache_unique origin ws item w row(proj1 Prefix)(proj1 C))as(-> & ->);exact W. }
refine(proj1(_:P fin)).
apply(Yguj en fin P value M(conj Initial(conj Live(YuW en en bs tx msg fence first eq_refl eq_refl eq_refl))));[| | | | |exact Whole].
- intros x y Same Domain Byte(Old&Tables&Word);split.
{ apply(Y7P origin bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x y);[|exact Old].
exact(conj(f_equal snd Same)(conj Domain(conj Byte(fun a _=>f_equal(fun p=>fst p a)Same)))). }
split.
+exact(Yel x y bs pl rows n bo arr tx log builder msg fence first Same Domain Byte Tables).
+exact(YDK en x y bs tx msg fence first Word(YuW x y bs tx msg fence first Same Domain Byte)).
- intros x(_& (Tables&_) &_);destruct Tables as(hp&old&fresh&warm&Ptr&Al&Max&_);exists hp;auto.
- intros x y hp top Mx My(Old& (Tables&Idx&Floor&Links) &Word)Frame Upper Keys;split.
{ intros ws item L Placed Gap Seed Prefix.
destruct(Old ws item L Placed Gap Seed Prefix)as(Rows&Cache).
destruct Frame as[Ptr Pt Al Span Bg Tg Dom Byte Below].
exact(fresh_layout x y hp top bs pl rows n bo arr tx log buf msg fence first address lo L ws item kb(@Build_fresh_output _ _ _ _ _ Ptr Pt Al Span Keys Dom Byte(fun a _=>Below a)Upper)Sponge(proj1(Work ws item Prefix))Before After Rows Cache). }
split.
+exact(Yse x y bs pl rows n bo arr tx log builder msg fence first hp top Tables Idx Floor Links Frame).
+pose proof(Yse x y bs pl rows n bo arr tx log builder msg fence first hp top Tables Idx Floor Links Frame)as Post.
refine(YDK en x y bs tx msg fence first Word(conj _(Yxy x y bs tx msg fence first hp top Frame))).
destruct Frame as[Ptr Pt Al Span _ _ Dom Byte Early].
refine(Y5e x y tx msg hp top Ptr Pt(proj1 Span)Dom Byte(marked_links x tx Links)_).
exact(YgRK x y bs pl rows n bo arr tx log builder msg fence first hp Tables(proj1 Post)Ptr Dom Byte(fun a _=>Early a)).
- intros site args Here x body ls rt r y At(Old&Tables&Word)Enter Run Flow.
pose proof(YP _ _(proj1 M)_ _ At)as C.
destruct(YcD x y get args body ls rt r C(proj2 get_declaration)Enter Run Flow)as[v ->].
pose proof Enter as(vs&_&Lookup&_);pose proof(Yaj x _ _ _ _ _ _ _ _ C(proj1 get_declaration)Lookup)as ->.
set(z:=set_locals ls(dec_clock x))in*.
pose proof(YbN _ _ _ _ _ _ _ _ _ At Here Enter)as Seen.
pose proof(Yn _ _ _ _ _ _ Root Seen)as Visit.
pose proof(N.le_trans _ _ _ Low(Ya6 _ _ _ _ _ _ _ _ Seen Whole Run))as Time.
pose proof(Yel x z bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Tz.
assert(Oz:Yb8 en z bs tx msg fence first).
{ intros X V;exact(Ya4 x z _ _ _ _ _ eq_refl X(proj1(proj2 Word X V))). }
assert(Case:exists key,Ya z(strlit "addr")key/\
(YcL bs key \/Ycb z bs tx msg fence first key)).
{ destruct(YRG en z sender recipient(proj1 M)Seen Sender Recipient)as[From|To].
- exists sender;split;[exact From|].
destruct SenderRange as[K|K];[now left|right;exact(Yca en z _ _ _ _ _ _ Oz K)].
- exists recipient;split;[exact To|].
destruct RecipientRange as[K|K];[now left|right;exact(Yca en z _ _ _ _ _ _ Oz K)]. }
destruct Case as(key&Addr&Safe).
assert(Out:R y/\YLu z y bs tx msg fence first).
{ destruct Safe as[K|K].
- split.
+exact(proj1(Y0x input ctxt initial k z y key lower bs pl rows n bo arr tx log builder msg fence first v
D Visit Releases Saved Tz Addr K Sponge Run Time)).
+exact(conj(YgUQ input ctxt initial k z y v lower bs pl rows n bo arr tx log builder msg fence first key
D Visit Releases Saved Run Time Sponge Addr K Tz)
(YgUY input ctxt initial k z y v lower bs pl rows n bo arr tx log builder msg fence first key
D Visit Releases Saved Run Time Sponge Addr K Tz)).
- exact(YgpT input ctxt initial k z y v lower bs pl rows n bo arr tx log builder msg fence first key
D Visit Releases Saved Run Time Sponge Addr K Tz). }
split.
{ intros ws item L Placed Gap Seed Prefix.
destruct(layout_same origin bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x z eq_refl Old ws item L Placed Gap Seed Prefix)as(Rows&Cache).
exact(Yguh input ctxt initial k sys z y v lower ws item kb bs pl rows n bo arr tx log buf address msg fence first lo L key
D Sys(Yn _ _ _ _ _ _ FromSys Seen)Releases Saved Run Time(Work ws item Prefix)Sponge Before After Tz Addr Safe Rows Cache). }
exact(conj(proj1 Out)(YDK en x y bs tx msg fence first Word(YDK x z y bs tx msg fence first(YuW x z bs tx msg fence first eq_refl eq_refl eq_refl)(proj2 Out)))).
- intros u last rv Seen(Old&Ready&Word)Run.
assert(Lift:forall key,YcL bs key \/Ycb en bs tx msg fence first key ->YoB tx key \/Ycb u bs tx msg fence first key).
{ intros key[K|K];[left;exact(Range key K)|right;exact(Yca en u _ _ _ _ _ _(fun X V=>proj1(proj2 Word X V))K)]. }
destruct(YgpW en u last bs pl rows n bo arr tx log builder msg fence first sender recipient rv M Ready
Sender Recipient(Lift _ SenderRange) (Lift _ RecipientRange)Order Buffer Before After Log Cap Seen Run)as(New&Upper).
split.
{ pose proof(Ym9 en u move(Yi guestFn_modify_state_commit)
(or_intror(or_intror eq_refl))(proj1 M)Seen)as Bind.
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)))by(rewrite Bind;[exact Buffer|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
assert(Addr:exists key,Ya u(strlit "addr")key/\Ycv bs tx msg fence first u key).
{ destruct(YNd en u sender recipient(proj1 M)Sender Recipient Seen)as[From|To].
- exists sender;split;[exact From|];destruct SenderRange as[K0|K0];[now left|right;exact(Yca en u _ _ _ _ _ _(fun X V=>proj1(proj2 Word X V))K0)].
- exists recipient;split;[exact To|];destruct RecipientRange as[K0|K0];[now left|right;exact(Yca en u _ _ _ _ _ _(fun X V=>proj1(proj2 Word X V))K0)]. }
destruct Addr as(key&A&Read).
intros ws item L Placed Gap Seed Prefix.
destruct(Old ws item L Placed Gap Seed Prefix)as(Rows&Cache).
destruct(Yla origin ws bs item(proj1 Prefix)Placed)as(Base&Span).
exact(commit_layout bs pl rows n bo arr tx log buf address msg fence first lo start u last rv key L ws item kb
Map(Yn _ _ _ _ _ _ Root Seen)Base Span(proj1 Gap)Order High After Ready K Rows Cache A Read Run). }
exact(conj New(YDK en u last bs tx msg fence first Word Upper)).
Qed.
End QbkP.
Module QbkQ.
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
Import QEy Qjt Qbk4 Qbk6 QCd QOM QOi Qee Qb6 Qyq QbkP QiA QgK QeH Qar QT Qag QU Qav Qan QaJ QaT Qaj Qa7 Qm5 QaD QxR Qb7 Qbi QQ Qa6 Qab Qai Qc9 Qaf Qao Qts QJ Qac Qah Qaa QN QdC SiteTracker QG Qaz Qbv.
Import Qbk5.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Parameters.
Import SourceSemantics.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yi guestFn_op_selfdestruct).
Local Abbreviation move:= (Yi guestFn_move_ether).
Theorem Ygul input ctxt s0 k sys origin address lo kb lower en v t bs pl rows n bo arr tx log buf msg fence first sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>Ynj origin y bs pl rows n bo arr tx log buf address msg fence first lo kb in
reached QG.entry_call start main sys ->reached main sys move en ->storage_layout start origin bs pl rows n bo arr tx log buf address msg fence first lo kb ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(move,en)=(Some(panSem.Return v),t) ->lower<=clock t ->Ybv en bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->Ycv bs tx msg fence first en sender ->YcL bs recipient ->Step en ->Step t.
Proof.
intros D start main builder Step Sys Site Layout U P Whole Cut Live Journal Sender Recipient SR RR Old.
pose proof(Yn _ _ _ _ _ _ Sys Site)as Pro.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
destruct ProofBatch0087.Qts.journal_entry_checks as(_&_&_&Closed&Good).
destruct(Yfo _ _ _ Closed _ _ _ _(proj1 M)Good move_initialized Pro)as(q&st&Q&Init&Path).
pose proof(Yc4 Yd4 _ _ _ _(proj1 M)Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(YP _ _(proj1 M)_ _ Init)as C.
pose proof(proj1 Live)as(h&old&fresh&warm&Ptr&_&Limit&Positive&Tx&Fence&Fits&Bound&B&T&_).
destruct(YCy input ctxt s0 k st move en bs tx D Init Path B T Positive)as(j&AfterKey&BeforeTx&J).
destruct journal_globals_fixed as((JStable&JK) & (CapStable&CK)).
rewrite(proj2(Yal _ _ JK _ _ _ _ C JStable Path)),J in Journal;injection Journal as<-.
destruct(initialized_block_key_address input ctxt s0 k st D Init)as(block&BG&Key).
rewrite(proj2(Yal _ _(proj1 block_pointer_after_init)_ _ _ _ C(proj2 block_pointer_after_init)Path)),BG in B;injection B as<-.
destruct initialized_tail_checked as(_&_&_&_&Stable&Keeps&_).
destruct(YIc input ctxt s0 k st D Init)as(sk&_&block' &table&B' &_&Sponge&_).
rewrite BG in B';injection B' as<-.
destruct(YAU start st M(Yae _ _ _ D)Init)as(buf' &log' &stop& (_&JJ&Cap&_) &_).
assert(Above:w2n block+80<=w2n(YE block))by(apply YlR;lia).
assert(Order:Yak block tx)by(split;lia).
assert(Buf:FLOOKUP(globals en)sk_key=Some(ValWord(YE block)))by(rewrite(proj2(Yal _ _ Keeps _ _ _ _ C Stable Path));exact Key).
assert(Before:w2n block+80<=w2n j)by lia.
assert(Log:FLOOKUP(globals en)(strlit "journal")=Some(ValWord j))by(rewrite(proj2(Yal _ _ JK _ _ _ _ C JStable Path));exact J).
assert(Cap0:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbH)))by(rewrite(proj2(Yal _ _ CK _ _ _ _ C CapStable Path));exact Cap).
exact(Yguk input ctxt s0 k sys origin en t v lower buf address lo kb block pl rows n bo arr tx j msg fence first sender recipient
D Sys Site Layout AfterKey Old Live U P Whole Cut Sponge Sender Recipient SR(or_introl RR)Order Buf Before BeforeTx Log Cap0).
Qed.
Theorem Ygum input ctxt initial k address lo kb start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>Ynj s y bs pl rows n bo arr tx log buf address msg fence first lo kb in
storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->reached QG.entry_call boot main start ->YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->mapped start ->reached main start YA s ->eval s Yaq=Some(ValWord(n2w 255)) ->Ycd s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcB bs tx msg fence first s ev ->Yak bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->Ybv s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->reached main start opcode h ->Yl h=Yl s ->lreach opcode h site x ->YN site(strlit "move_ether")args ->QJ.entry_call x(strlit "move_ether")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Step x ->Step z.
Proof.
intros D boot main builder Step Layout Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Old.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(Yel s h bs pl rows n bo arr tx log builder msg fence first(f_equal(@Yy _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)Init)as Ih.
destruct(YgpP input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower
D Sys Hit U P Mh Eq(Ygc s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)Loc Floor Order Time Ih At Here)as(Ix&key&Sender&SR&Recipient&RR& ->).
pose proof(Yac _ _ _ _ At)as Path.
pose proof(path_mapped _ _ _ _ Mh Path)as Mx.
pose proof(YeU _ _ _ _ _ _ _ _ _ Path Here En)as Into.
assert(Jx:FLOOKUP(globals x)(strlit "journal")=Some(ValWord log)).
{ assert(Keep:keeps_key(strlit "journal")Ydm opcode=true)by(vm_compute;reflexivity).
rewrite(proj2(Yal _ _(proj2(proj1 journal_globals_fixed))_ _ _ _(proj1 Mh)Keep Path)).
exact(eq_trans(f_equal(fun st=>FLOOKUP(globals st)(strlit "journal"))Eq)Journal). }
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Sender,Recipient;rewrite Sender,Recipient in Read.
destruct(FLOOKUP(locals x)(strlit "bal"))as[amount|]eqn:A in Read;[injection Read as<-|discriminate].
assert(Fn:FLOOKUP Yh(strlit "move_ether")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yi guestFn_move_ether,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
exact(Ygul input ctxt initial k start s address lo kb lower y v z bs pl rows n bo arr tx log buf msg fence first key(ev+n2w 240)%w
D Sys(Yn _ _ _ _ _ _ Hit Into)Layout U P Call Bound(Yel x y bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Ix)Jx eq_refl eq_refl(YgW x y bs tx msg fence first key(Ya4 x y bs tx msg fence first eq_refl)SR)RR(layout_same s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x y eq_refl Old)).
Qed.
End QbkQ.
Module QbkR.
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
Import Qjh Qjt Q9o QbYb QbhP Qhe QbXn QbhT QbhM QbYU QbYO QbYM QOi Qee QbYf QbYw QCu QbYx Qb6 QKp QiA QT QU Qan QaJ QZ Qm5 QgB QaN QQ QbS Qa6 QbO Qab Qai QJ Qac Qah Qkk Qaa QN Qaq QdC SiteTracker QG Qae Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yi guestFn_op_selfdestruct).
Theorem Ygun input ctxt initial k main start(h x o:S)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in
reached QG.entry_call boot main start ->reached main start opcode h ->YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->mapped start ->reached main start YA o ->eval o Yaq=Some(ValWord(n2w 255)) ->Yl h=Yl o ->Ycd o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b o ->YcB bs tx msg fence first o ev ->w2n YG<=w2n bs ->Yak bs tx ->lower<=clock(snd(evaluate(main,start))) ->Ybv o bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals o)(strlit "journal")=Some(ValWord log) ->caller_path emit_mark YgTz x opcode h ->YrT o x bs tx msg fence first.
Proof.
intros D boot Sys Hit U P Map Site Fetch Eq Bo Loc Floor Order Time Io Journal At.
pose proof(path_mapped _ _ _ _ Map Hit)as M.
pose proof(Ygc o o h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq Bo)as B.
pose proof(Yel o h bs pl rows n bo arr tx log builder msg fence first(f_equal(@Yy _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)Io)as Init.
pose proof(Yn _ _ _ _ _ _ Sys Hit)as Visit.
destruct(YaN _ _ _(proj1 B))as((Fr&_) &_).
assert(Sep:YcL bs(ev+n2w 240)%w).
{ destruct Fr as(Pf&Rf&_).
change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yz<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yz)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
exact(or_intror(conj Hi Fit)). }
assert(Early:forall q u,lreach opcode h q u ->lower<=clock u).
{ intros q u Trail.
pose proof(Yn _ _ _ _ _ _ Hit(Yac _ _ _ _ Trail))as T.
destruct(evaluate(main,start))as[r last]eqn:R;cbn in Time.
destruct(evaluate(q,u))as[v z]eqn:E.
exact(N.le_trans _ _ _ Time(N.le_trans _ _ _(Ya6 _ _ _ _ _ _ _ _ T R E)(evaluate_clock _ _ _ _ E))). }
set(Pred:=fun u:S=>Ybv u bs pl rows n bo arr tx log builder msg fence first).
set(J:=fun u:S=>Pred u/\YrT o u bs tx msg fence first).
refine(proj2(YgU0 h x ev J M(proj1(proj1(proj1(proj2(proj2 B)))))Fr(conj Init(YvM o h _ _ _ _ _ Eq))_ _ _ At)).
- intros u z E(T&A);split.
*exact(Yel u z _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yy _)E)
(f_equal(@memaddrs 64 _)E)(f_equal(@be 64 _)E)T).
*exact(Yqg o u z _ _ _ _ _ A(YvM u z _ _ _ _ _ E)).
- intros u z Op _(T&A);split;[exact(YgTv u z _ _ _ _ _ _ _ _ _ _ _ _ Op T)|].
destruct Op as(G&Dm&Byte&W).
pose proof(proj1 T)as(hp&_&_&_&H&Al&Cap&_).
refine(Yqg o u z _ _ _ _ _ A(Yxy u z _ _ _ _ _ hp hp _)).
constructor;try assumption;try now rewrite G.
*unfold Yo;now rewrite G.
*split;[apply N.le_refl|exact Cap].
*intros p E;apply W;exact(N.le_trans _ _ _ E Cap).
- clear At x.
intros site x f args body ls rt z v At Here Name En Call(Tables&Prev).
enough(Both:Pred z/\YrT x z bs tx msg fence first)by exact(conj(proj1 Both)(Yqg o x z _ _ _ _ _ Prev(proj2 Both))).
pose proof(Yac _ _ _ _ At)as Atx.
pose proof(path_mapped _ _ _ _ M Atx)as Mx.
pose proof(YeU _ _ _ _ _ _ _ _ _ Atx Here En)as Into.
assert(Bound:lower<=clock z).
{ destruct(evaluate(main,start))as[r last]eqn:R.
exact(N.le_trans _ _ _ Time(Ya6 _ _ _ _ _ _ _ _(Yn _ _ _ _ _ _ Hit Into)R Call)). }
destruct Name as[<-|Name].
{ destruct(YgpZ input ctxt initial k main start o h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P Map Site Fetch Bo Loc Order Floor Time Io Journal Hit Eq At Here En Call Bound)as(_&T&Cov&_&Keep).
exact(conj T(proj2 Cov)). }
destruct Name as[<-|[<-|[<-|[]]]].
+destruct(destruct_warm_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B At Here)as(Bx&Addr& ->).
split;[exact(YgUB x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b body ls rt v z Mx Bx Floor Addr En Call Tables)|].
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yh(strlit "warm_address")=Some([(strlit "addr",One)],(Yi guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
refine(Yqg x y z _ _ _ _ _(YvM x y _ _ _ _ _ eq_refl)_).
exact(YgUv y z o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b v
Mx(Ygc o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Bx)eq_refl Call).
+destruct(YTw h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B Floor At Here)as(_&Addr& ->).
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yh(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yi guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
split.
*exact(YgU8 input ctxt initial k y z v lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Visit Into)U P Call Bound Floor _ Sep eq_refl(Yel x y bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)).
*pose proof(Yel x y bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Ty.
assert(Mode:Yd6 y bs tx(ev+n2w 240)%w).
{ destruct Sep as[Low|Hi];[exact(transfer_low_key y bs pl rows n bo arr tx log builder msg fence first _(proj1 Ty) (proj1(proj2 Ty))Low)|now left]. }
destruct(Yf5 y bs tx _(proj1(proj2 Ty))Mode)as(Tx&Bl).
refine(Yqg x y z _ _ _ _ _(YvM x y _ _ _ _ _ eq_refl)_).
exact(YgUu input ctxt initial k y z v lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Visit Into)U P Call Bound Floor _ Tx Bl eq_refl(proj1 Ty)).
+destruct(YgpK input ctxt initial k h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower body ls rt v z
D Visit U P M Eq B Loc Floor Order At Here En Call Bound)as(key&Key&Ix&Ax& ->).
split.
*exact(YgpO input ctxt initial k x z key lower bs pl rows n bo arr tx log builder msg fence first site body ls rt v
D(Yn _ _ _ _ _ _ Visit Atx)Here U P Mx Tables Ax Key Floor En Call Bound).
*destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Ax;rewrite Ax in Read;injection Read as<-.
assert(Fn:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(c:=st)in*end.
pose proof(Yel x c bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Tc.
assert(Cov:YLu c z bs tx msg fence first).
{ destruct Key as[K|K].
- exact(conj(YgUQ input ctxt initial k c z v lower bs pl rows n bo arr tx log builder msg fence first key
D(Yn _ _ _ _ _ _ Visit Into)U P Call Bound Floor eq_refl K Tc)
(YgUY input ctxt initial k c z v lower bs pl rows n bo arr tx log builder msg fence first key
D(Yn _ _ _ _ _ _ Visit Into)U P Call Bound Floor eq_refl K Tc)).
- exact(proj2(YgpT input ctxt initial k c z v lower bs pl rows n bo arr tx log builder msg fence first key
D(Yn _ _ _ _ _ _ Visit Into)U P Call Bound Floor eq_refl(Yca x c bs tx msg fence first key(Ya4 x c bs tx msg fence first eq_refl)K)Tc)). }
exact(Yqg x c z _ _ _ _ _(YvM x c _ _ _ _ _ eq_refl) (proj2 Cov)).
Qed.
End QbkR.
Module QbkS.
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
Import Qbk5 QbXS QbWZ QY QT Qn9 QZ Qap QfQ QaF QQ Qzg Qf7 QJ QN Qaq Qas QG Qae Qad.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
 
Lemma Yguo {F}(s x:state 64 F)ev rec l a:Ycu s ev rec ->YH ev ->Yj s ev 88=panSem.Word l ->YgRB s x ev ->w2n a+8<=scratchStart ->
(forall data cap,Yj s l 0=panSem.Word data ->Yj s l 16=panSem.Word(n2w cap) ->cap<dimword 64 ->w2n data<scratchStart ->w2n a+8<=w2n data \/w2n data+8*cap<=w2n a) ->YiY x ev(fun p=>p=a \/p=(ev+n2w 88)%w).
Proof.
intros(tab&keys&nodes&ord&max&size&stride&_&_&_&
(q&data&n&cap&Slot& (Ptr&Len&Cap) &Floor&Gap&Pos&Fit&Top&_) &_)
(_&Roof&_)Name(Pub&Head)Low Away.
rewrite Name in Slot;injection Slot as<-.
change scratchEnd with 2965299200 in Roof.
specialize(Head l Name).
exists l,data,n,cap;split;[exact(eq_trans Pub Name)|].
split;[unfold Yfg;repeat split;rewrite Head by(cbn;auto);assumption|].
refine(conj Floor(conj Gap(conj Pos(conj Fit(conj Top _))))).
intros p Choice Cell.
destruct Cell as[(i&I& ->)|Range].
- assert(Bd:i<=16)by(cbn in I;lia).
destruct Choice as[E|E];apply(f_equal w2n)in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
- destruct Choice as[->| ->].
+destruct(N.lt_ge_cases(w2n data)scratchStart)as[D|D];[|lia].
specialize(Away data cap Ptr Cap ltac:(pose proof(w2n_lt l);lia)D);lia.
+rewrite Yq in Range by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Theorem Ygup input ctxt s0 k s x t ev rec l hp ret a bs pl bo tx log msg fence L item r b len:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start(Yi guestFn_emit_transfer_log)x ->YH ev ->YF s ev ->YF x ev ->Ycu s ev rec ->Yj s ev 88=panSem.Word l ->YgRB s x ev ->Yo x hp ->w2n hp<=w2n Yz ->w2n a+8<=w2n hp ->Ygu0 s bs pl bo tx log msg fence L item ->List.In r L ->YZ r b len ->YB b len a ->evaluate(Yi guestFn_emit_transfer_log,x)=(Some(panSem.Return ret),t) ->memory t a=memory x a.
Proof.
intros D start M Visit Fr E Ex Live Slot Head H Limit Low(_&Apart)I Seg Cell Run.
refine(YZl input ctxt s0 k x t ev hp ret a D M Visit Fr Ex H Limit Low _ Run).
refine(Yguo s x ev rec l a Live Fr Slot Head _ _).
- change(w2n hp<=scratchStart)in Limit;lia.
- intros data cap Data Size Small Heap.
assert(Alloc:YcJ s ev data(8*cap)).
{ right;exists l,cap;auto 8. }
specialize(Apart ev E r I data _ b len Alloc Seg).
unfold YV in Apart;unfold YB in Cell;lia.
Qed.
End QbkS.
Module QbkT.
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
Import QcI QbXS QbkS QbWZ QfM Q6P Qyq QEP QY QT Qap QfQ QaF QQ QJ QN Qaq QG Qae Qad.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Theorem Yguq input ctxt s0 k s x t ev rec l hp ret a bs pl rows n bo arr tx log buf address msg fence first lo kb ws item b len:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start(Yi guestFn_emit_transfer_log)x ->YH ev ->YF s ev ->YF x ev ->Ycu s ev rec ->Yj s ev 88=panSem.Word l ->YgRB s x ev ->Yo x hp ->w2n hp<=w2n Yz ->w2n bs<=w2n msg ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfB s bs pl rows n bo arr tx log buf address msg fence first lo ->YaC s ws item ->YaC x ws item ->YnZ ws item b len ->YB b len a ->evaluate(Yi guestFn_emit_transfer_log,x)=(Some(panSem.Return ret),t) ->memory t a=memory x a.
Proof.
intros D start M Visit Fr E Ex Live Slot Head H Limit BM(w&row&L&_&_&Placed&Loc&Prefix&_) ((Res&_) &Clear&_)Seed(h&Ptr&_&_&Ws&Cache)Seg Cell Run.
destruct(live_cache_unique s ws item w row Seed(proj1 Prefix))as(-> & ->).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
destruct(Yk3 x hp ws item Ws Cache b len Seg)as(_&_&End).
unfold YB in Cell.
refine(YZl input ctxt s0 k x t ev hp ret a D M Visit Fr Ex H Limit ltac:(lia)_ Run).
refine(Yguo s x ev rec l a Live Fr Slot Head _ _).
- change(w2n hp<=scratchStart)in Limit;lia.
- intros data cap Data Size Small Heap.
destruct(Res ev E l data cap Slot Data Size Small Heap)as(Above&_).
destruct Seg as[(-> & ->)|Seg].
+destruct(Yla s ws bs item Seed Placed);lia.
+destruct(Loc b len Seg)as[Before|After];[lia|].
assert(Apart:YV data(8*cap)b len).
{ apply NNPP;intro Bad;apply(Clear ev E).
exists ws,item,data,(8*cap),b,len;split;[exact Seed|split;[right;exists l,cap;auto 8|auto 8]]. }
unfold YV in Apart;lia.
Qed.
End QbkT.
Module QbkU.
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
Import QbXS QbkS QbWZ QbSD Qb6 QHf QY QT Qap QfQ QaF QaD Qd6 QQ QJ QeN QaI QN Qaq QG.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yh evaluate.
Lemma Ygur input ctxt s0 k s x t ev rec l hp ret a bs pl rows n bo arr tx log builder msg fence first old fresh warm:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start(Yi guestFn_emit_transfer_log)x ->YH ev ->YF s ev ->YF x ev ->Ycu s ev rec ->Yj s ev 88=panSem.Word l ->YgRB s x ev ->w2n log+YJ<=w2n tx ->YjO s bs tx msg fence first ev ->Yb8 s x bs tx msg fence first ->Ygq x bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->Y7V bs tx msg log((old++fresh)++warm)a ->evaluate(Yi guestFn_emit_transfer_log,x)=(Some(panSem.Return ret),t) ->memory t a=memory x a.
Proof.
intros D start M Visit Fr E Ex Live L Head After Res Pres Lay A Run.
pose proof(Ytc x bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Lay)as Below.
pose proof Lay as(Hp&Al&Hi&F1&F2&F3&F4&F5&Bs&Ts&L1&L2&L3&Gr&Nd&Bd).
assert(Low:w2n a+8<=w2n hp)by(destruct A as[Cell|J];[now apply Below|unfold YB in J;lia]).
refine(YZl input ctxt s0 k x t ev hp ret a D M Visit Fr Ex Hp Hi Low _ Run).
refine(Yguo s x ev rec l a Live Fr L Head _ _).
- change(w2n hp<=scratchStart)in Hi;lia.
- intros data cap Data Size Small Heap.
destruct(Res l data cap L Data Size Small Heap)as(Above&owns&Rt&O).
destruct A as[A|J];[|unfold YB in J;lia].
destruct(YfIc x bs tx msg fence first owns data _(Pres owns Rt)O Above)as(h&old' &fresh' &warm' &H&B1&B2&B3&Ready&Apart).
assert(Rl:forall r,List.In r((old++fresh)++warm) ->Ybd x hp r)by(intros r I;exact(proj1(proj1 Gr r I))).
assert(E1:old=old').
{ apply(Y1l x x hp h bs _ _ _ eq_refl L1 B1);intros r I;[apply Rl|apply Ready];apply in_or_app;left;apply in_or_app;left;exact I. }
assert(E2:fresh=fresh').
{ apply(Y1l x x hp h tx _ _ _ eq_refl L2 B2);intros r I;[apply Rl|apply Ready];apply in_or_app;left;apply in_or_app;right;exact I. }
assert(E3:warm=warm').
{ apply(Y1l x x hp h msg _ _ _ eq_refl L3 B3);intros r I;[apply Rl|apply Ready];apply in_or_app;right;exact I. }
subst old' fresh' warm'.
exact(Apart a A).
Qed.
End QbkU.
Module QbkV.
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
Import QaA QbSD QMj Qsq Qr8 QaD QkZ Qd6 Qbh QaI QN Qaq Qas Qae.
Open Scope N_scope.
Local Opaque Yh evaluate.
Lemma Ygus {F}(s t:state 64 F)stop bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp old fresh warm L:Ybw s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->Ygq s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->w2n log+YJ<=w2n tx ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
(forall a,Y7V bs tx msg log(L++(old++fresh)++warm)a ->memory t a=memory s a) ->Yo t stop ->aligned 3 stop ->w2n hp<=w2n stop<=scratchStart ->Ybw t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros Rows Lay After Dom Byt Counters Bs Ts Keep Pt At Span.
pose proof Rows as(prior& (rn&_&_&_&_&_&_&Ext&_) &_).
destruct(Ext hp old fresh warm Lay)as(Gr&Ne).
assert(Row:forall r,List.In r(L++(old++fresh)++warm) ->forall b len a,YZ r b len ->YB b len a ->memory t a=memory s a).
{ intros r I b len a Seg Cell;apply Keep;left;right;right;right;exists r,b,len;auto. }
assert(Layt:Ygq t bs pl rows n bo arr tx log builder msg fence first stop old fresh warm).
{ apply(YqZ s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm Lay Pt At Span Bs Ts Dom Byt).
intros a[B|[T|[M|(r&b&len&I&Seg&Cell)]]].
- apply Keep;left;now left.
- apply Keep;left;right;now left.
- apply Keep;left;right;right;now left.
- exact(Row r(in_or_app _ _ _(or_intror I))b len a Seg Cell). }
assert(Keys:forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap";strlit "ts";strlit "bs"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];first[exact Bs|exact Ts|apply Counters;cbn;tauto]. }
apply(Yf4I s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp stop old fresh warm L
Rows Lay Layt(proj1 Span)After Dom Byt Keys).
- intros a Cell;apply Keep;left;right;now left.
- intros a Cell;apply Keep;now right.
- intros _;split.
2:{ intros r I;apply(Row r);apply in_app_or in I;apply in_or_app;destruct I as[I|I];[now left|right;apply in_or_app;left;apply in_or_app;now right]. }
assert(Gt:Yc1 t stop(YS bs pl rows n bo arr tx log builder fence first)(L++(old++fresh)++warm)).
{ apply(YkI s t hp stop _ _ Gr(proj1 Span)Dom Byt).
intros r b len x I Seg Cell;exact(Row r I b len x Seg Cell). }
intros hq o2 f2 w2 Lay2.
pose proof Layt as(_&_&_&_&_&_&_&_&_&_&Bl&Tl&Wl&_).
pose proof Lay2 as(Hq2&_&_&_&_&_&_&_&_&_&Bo&To&Wo&Gr2&_).
pose proof(Yc3 t stop hq Pt Hq2)as Eq;subst hq.
assert(RdA:forall x,List.In x((old++fresh)++warm) ->Ybd t stop x)by(intros x I;exact(proj1(proj1 Gt x(in_or_app _ _ _(or_intror I))))).
assert(RdB:forall x,List.In x((o2++f2)++w2) ->Ybd t stop x)by(intros x I;exact(proj1(proj1 Gr2 x I))).
assert(Eo:o2=old)by(apply(Yye t bs _ stop stop o2 old Bo Bl);intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;left;exact I).
assert(Ef:f2=fresh)by(apply(Yye t tx _ stop stop f2 fresh To Tl);intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;right;exact I).
assert(Ew:w2=warm)by(apply(Yye t msg _ stop stop w2 warm Wo Wl);intros x I;[apply RdB|apply RdA];apply in_or_app;right;exact I).
subst o2 f2 w2;exact(conj Gt Ne).
Qed.
End QbkV.
Module QbkW.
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
Import Qij QcI Qbk5 QbkT QbXS QbWX QbkU QbkV QbkS QbSD Q6P Qbgy Qyq Qar QY QT Qag Qa2 Qap QfQ QaF QaD Qd6 QQ Qab QJ Qm3 QN Qaq QG Qae.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import ListNotations.
Theorem Ygut input ctxt s0 k s x t ev rec l ret bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>Ynj s y bs pl rows n bo arr tx log buf address msg fence first lo kb in
mapped start ->reached QG.entry_call start(Yi guestFn_emit_transfer_log)x ->YH ev ->YF s ev ->YF x ev ->Ycu s ev rec ->Yj s ev 88=panSem.Word l ->YgRB s x ev ->w2n log+YJ<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfB s bs pl rows n bo arr tx log buf address msg fence first lo ->YZ7 s x bs pl rows n bo arr tx log builder msg fence first ->Step x ->evaluate(Yi guestFn_emit_transfer_log,x)=(Some(panSem.Return ret),t) ->Step t.
Proof.
intros D start builder Step M Visit Fr E Ex Live Slot Head After Layout Packet Pres Old Run ws item L Placed Gap Seed Prefix.
destruct(Old ws item L Placed Gap Seed Prefix)as(Rows&Cache).
pose proof Cache as(Cx&Apart&KeyBuf&hp&old&fresh&warm&Lay&Sep).
pose proof Lay as(H&Align&Lim&BT&TF&FM&_).
pose proof(path_mapped _ _ _ _ M Visit)as Mx.
destruct(YgOd x t _ hp ret(or_introl eq_refl)Mx H Align Lim Run)as(top&Pt&Al&Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Bs:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals x)(strlit "bs"))by exact(YbI _ _(Ybx(strlit "bs")10) (Yi guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x t _(proj1 Mx)Run).
assert(Ts:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals x)(strlit "ts"))by exact(YbI _ _(Ybx(strlit "ts")10) (Yi guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x t _(proj1 Mx)Run).
assert(Keep:forall a,Y7V bs tx msg log((old++fresh)++warm)a ->memory t a=memory x a).
{ intros a Cell;exact(Ygur input ctxt s0 k s x t ev rec l hp ret a bs pl rows n bo arr tx log builder msg fence first old fresh warm
D M Visit Fr E Ex Live Slot Head After(proj1(proj1 Packet)ev E) (Pres(ex_intro _ hp(ex_intro _ old(ex_intro _ fresh(ex_intro _ warm Lay)))))Lay Cell Run). }
split.
- refine(Ygus x t top bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo hp old fresh warm L
Rows Lay After Dom Byte _ Bs Ts _ Pt Al Span).
+intros key I;destruct I as[<-|[<-|[<-|[]]]].
*exact(YbI _ _(Ybx(strlit "journal_n")10) (Yi guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x t _(proj1 Mx)Run).
*exact(YbI _ _(Ybx(strlit "journal")10) (Yi guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x t _(proj1 Mx)Run).
*exact(YbI _ _(Ybx(strlit "journal_cap")10) (Yi guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x t _(proj1 Mx)Run).
+intros a[[B|[T|[Msg|(r&b&len&I&Seg&Cell)]]]|J];try solve[apply Keep;unfold Y7V,Yh8;tauto].
apply in_app_or in I as[I|I].
2:{ apply Keep;left;right;right;right;exists r,b,len;auto. }
pose proof Rows as(_& (_&_&_&_&_&_&_&Ext&_) &_).
pose proof(YP4 x hp r b len(proj1(proj1(proj1(Ext hp old fresh warm Lay))r(in_or_app _ _ _(or_introl I))))Seg)as End.
exact(Ygup input ctxt s0 k s x t ev rec l hp ret a bs pl bo tx log msg fence L item r b len
D M Visit Fr E Ex Live Slot Head H Lim ltac:(unfold YB in Cell;lia)Gap I Seg Cell Run).
- split.
+pose proof Cx as(h&H0&_&_&Low&C0).
unfold Yo in H,H0;rewrite H in H0;injection H0 as<-.
exists top;refine(conj Pt(conj Al(conj(proj2 Span)(conj Low _)))).
refine(Yiz x t hp top ws item C0(proj1 Span)_ Dom Byte _).
*exact(Yar _ _(proj1 ws_pointer_after_init) (Yi guestFn_emit_transfer_log,x)(proj1 Mx)eq_refl _ _ Run).
*intros base len a R W.
exact(Yguq input ctxt s0 k s x t ev rec l hp ret a bs pl rows n bo arr tx log buf address msg fence first lo kb ws item base len
D M Visit Fr E Ex Live Slot Head H Lim ltac:(lia)Layout Packet(proj1 Prefix)Cx R W Run).
+split;[exact Apart|split;[exact KeyBuf|exists top,old,fresh,warm;split;[|exact Sep]]].
exact(YqZ x t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm
Lay Pt Al Span Bs Ts Dom Byte(fun a K=>Keep a(or_introl K))).
Qed.
End QbkW.
Module QbkX.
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
Import Qjt Qbk5 QDc Qbk6 QbYO QbkR QbkW QbXf Q6P QbhV Qee Qb6 Qyq QiA Qar QY QT Qag Qcc Qan QaJ QfQ QaF Qaj QaD QQ Qa6 QbO Qab Qai Qao QJ Qac Qaa QN QdC SiteTracker QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Parameters.
Import SourceSemantics.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yi guestFn_op_selfdestruct).
Local Abbreviation move:= (Yi guestFn_move_ether).
Theorem Yguu input ctxt initial k address lo kb start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>Ynj s y bs pl rows n bo arr tx log buf address msg fence first lo kb in
storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfB s bs pl rows n bo arr tx log buf address msg fence first lo ->reached QG.entry_call boot main start ->YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->mapped start ->reached main start YA s ->eval s Yaq=Some(ValWord(n2w 255)) ->Ycd s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcB bs tx msg fence first s ev ->Yak bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->Ybv s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->reached main start opcode h ->Yl h=Yl s ->lreach opcode h site x ->YN site(strlit "emit_transfer_log")args ->QJ.entry_call x(strlit "emit_transfer_log")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Step x ->Step z.
Proof.
intros D boot main builder Step Layout Good Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Old.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:Ycu s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(YaN _ _ _(proj1 B))as((Fr&Gap&_) &_).
assert(Eh:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).
pose proof(YJN input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal(YCO h x site args At Here))as Prefix.
assert(Slot:Yj s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YFZ s x ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as Header.
assert(M0:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)(YR guestAst _ initial D)).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(Yac _ _ _ _ At)as Trail.
pose proof(path_mapped _ _ _ _ Mh Trail)as Mx.
pose proof(YeU _ _ _ _ _ _ _ _ _ Trail Here En)as Into.
pose proof(eq_trans(proj2(Yal _ _(proj1 active_writer_table)_ _ _ _(proj1 Mh)YvW Trail))Eh)as Ex.
destruct En as(vs&_&L&_).
assert(Fn:FLOOKUP Yh(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yi guestFn_emit_transfer_log,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
pose proof(Ygun input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal(YCO h x site args At Here))as Rel.
refine(Ygut input ctxt initial k s y z ev rec l v bs pl rows n bo arr tx log buf address msg fence first lo kb
D M0(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Hit Into))Fr Ev Ex Packet Slot Header After Layout Good _(layout_same s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x y eq_refl Old)Call).
intros _ owns Rt;exact(Ya4 x y _ _ _ _ _ eq_refl owns(proj1(Rel owns Rt))).
Qed.
End QbkX.
Module QbkY.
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
Import QcI Qbk5 QbkV QfM QbSD Q6P QHf Qyq QEP Qar Qn9 QaF QaD QkZ Qd6 QeN QaI Qm3 QaR QN Qaq Qae.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import ListNotations.
 
Theorem Yguv {F}(start s x t:state 64 F)ev bs pl rows n bo arr tx log buf address msg fence first lo kb(X:word 64->N->Prop)cursor top:let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>Ynj s y bs pl rows n bo arr tx log buf address msg fence first lo kb in
YF s ev ->w2n log+YJ<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfB s bs pl rows n bo arr tx log buf address msg fence first lo ->Step x ->Yo x cursor ->Yo t top ->aligned 3 top ->w2n cursor<=w2n top<=scratchStart ->memaddrs t=memaddrs x ->be t=be x ->
(forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap";strlit "bs";strlit "ts";strlit "ws"] ->FLOOKUP(globals t)k=FLOOKUP(globals x)k) ->
(forall base len,X base len ->YcJ s ev base len/\w2n msg+176<=w2n base/\
exists owns,Y7 x bs tx msg fence first owns/\owns base len) ->
(forall a,w2n a+8<=w2n cursor ->(forall base len,X base len ->w2n a+8<=w2n base \/w2n base+len<=w2n a) ->memory t a=memory x a) ->Step t.
Proof.
intros builder Step E After Layout Packet Old Ptr Pt Al Span Dom Byte Keys Owned Frame ws item L Placed Gap Seed Prefix.
destruct(Old ws item L Placed Gap Seed Prefix)as(Rows&Cache).
pose proof Cache as(Cx&Apart&KeyBuf&hp&old&fresh&warm&Lay&Sep).
pose proof Lay as(Hp&Align&Lim&BT&TF&FM&F4&F5&BG&TG&L1&L2&L3&Gr&_).
assert(cursor=hp)by(unfold Yo in Ptr,Hp;rewrite Ptr in Hp;now injection Hp);subst cursor.
pose proof(Keys(strlit "bs")ltac:(cbn;tauto))as Bs.
pose proof(Keys(strlit "ts")ltac:(cbn;tauto))as Ts.
assert(Keep:forall a,Y7V bs tx msg log((old++fresh)++warm)a ->memory t a=memory x a).
{ intros a A.
pose proof(Ytc x bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Lay)as Below.
apply Frame;[destruct A as[Cell|J];[now apply Below|unfold YB in J;lia]|].
intros data len Hit.
destruct(Owned _ _ Hit)as(_&Above&owns&Rt&O).
destruct A as[A|J];[|unfold YB in J;lia].
destruct(YfIc x bs tx msg fence first owns data _ Rt O Above)as(h&old' &fresh' &warm' &H&B1&B2&B3&Ready&Off).
assert(Rl:forall r,List.In r((old++fresh)++warm) ->Ybd x hp r)by(intros r I;exact(proj1(proj1 Gr r I))).
assert(E1:old=old').
{ apply(Y1l x x hp h bs _ _ _ eq_refl L1 B1);intros r I;[apply Rl|apply Ready];apply in_or_app;left;apply in_or_app;left;exact I. }
assert(E2:fresh=fresh').
{ apply(Y1l x x hp h tx _ _ _ eq_refl L2 B2);intros r I;[apply Rl|apply Ready];apply in_or_app;left;apply in_or_app;right;exact I. }
assert(E3:warm=warm').
{ apply(Y1l x x hp h msg _ _ _ eq_refl L3 B3);intros r I;[apply Rl|apply Ready];apply in_or_app;right;exact I. }
subst old' fresh' warm'.
exact(Off a A). }
split.
- refine(Ygus x t top bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo hp old fresh warm L
Rows Lay After Dom Byte _ Bs Ts _ Pt Al Span).
+intros key I;apply Keys;cbn in I|-*;tauto.
+intros a[[B|[T|[Msg|(r&b&len&I&Seg&Cell)]]]|J];try solve[apply Keep;unfold Y7V,Yh8;tauto].
apply in_app_or in I as[I|I].
2:{ apply Keep;left;right;right;right;exists r,b,len;auto. }
pose proof Rows as(_& (_&_&_&_&_&_&_&Ext&_) &_).
pose proof(YP4 x hp r b len(proj1(proj1(proj1(Ext hp old fresh warm Lay))r(in_or_app _ _ _(or_introl I))))Seg)as End.
apply Frame;[unfold YB in Cell;lia|].
intros d size Hit.
pose proof(proj2 Gap ev E r I d size b len(proj1(Owned d size Hit))Seg)as Clear.
unfold YV in Clear;unfold YB in Cell;lia.
- split.
+destruct Layout as(w&row&L0&_&_&_&Loc&C&_).
destruct(live_cache_unique s ws item w row(proj1 Prefix)(proj1 C))as(-> & ->).
pose proof Cx as(h&H0&_&_&Low&C0).
unfold Yo in Hp,H0;rewrite Hp in H0;injection H0 as<-.
exists top;refine(conj Pt(conj Al(conj(proj2 Span)(conj Low _)))).
refine(Yiz x t hp top ws item C0(proj1 Span)_ Dom Byte _).
*apply Keys;cbn;tauto.
*intros base len a R W.
destruct(Yk3 x hp ws item Low C0 base len R)as(_&_&End).
unfold YB in W;apply Frame;[lia|].
intros d size Hit;destruct(Owned d size Hit)as(Alloc&Above&_).
destruct R as[(-> & ->)|Seg].
-- destruct(Yla s ws bs item(proj1 Prefix)Placed);lia.
-- destruct(Loc base len Seg)as[Before|High];[lia|].
assert(Off:YV d size base len).
{ apply NNPP;intro Bad;apply(proj1(proj2 Packet)ev E).
exists ws,item,d,size,base,len;exact(conj(proj1 Prefix)(conj Alloc(conj Seg(conj Above(conj High Bad))))). }
unfold YV in Off;lia.
+split;[exact Apart|split;[exact KeyBuf|exists top,old,fresh,warm;split;[|exact Sep]]].
exact(YqZ x t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm
Lay Pt Al Span Bs Ts Dom Byte(fun a K=>Keep a(or_introl K))).
Qed.
End QbkY.
Module QbkZ.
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
Import QbXV QbYS Qbk3 Qbk5 QDc Qbk6 Q6P QbkY Qb6 Qyq Qd0 Qcs QY QT Qa2 QDA Qcc Qap QfQ QaF QaD QAK QQ Qiw Qab Qbl Qao QJ QeN Qkk QN Qip SiteTracker QcY QhO Qae Qam.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation opcode:=(Yi guestFn_op_selfdestruct).
Theorem Yguw {F}(start s h x t:state 64 F)pl rows n bo arr log buf address lo kb ev rec tail bs tx msg fence first hp site args body ls rt ret:let Q:=fun u=>Ynj s u bs pl rows n bo arr tx log buf address msg fence first lo kb in
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfB s bs pl rows n bo arr tx log buf address msg fence first lo ->YF s ev ->Yb8 s x bs tx msg fence first ->Q x ->mapped h ->YF h ev ->YH ev ->Ycr s bs tx msg fence first((ev,rec)::tail) ->Yo s hp ->w2n msg+176<=w2n hp ->w2n tx+72<=w2n hp ->Ycu s ev rec ->covered_step s x tx msg ->memaddrs x=memaddrs s ->
(forall tab,Yj s ev 136=Word tab ->forall a,YxY s tab ev a ->memory x a=memory s a) ->Ygg x ->lreach opcode h site x ->YN site(strlit "htab_set")args ->QJ.entry_call x(strlit "htab_set")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return ret),t) ->Q t.
Proof.
intros Q Before After Layout Packet Es Pres Old M Ev Fr Res H Msg Tx(tab&ok&on&oo&oc&size&stride&Pub&R&Order&_&BoundRec&_)Step Dom Keep Heap At Here(vs&Args&Look&Tick)Run.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mu.
pose proof(eq_trans(proj2(YpI _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YvW At))Ev)as Eu.
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mu)setter_decl Look)as Eq;subst body.
rewrite(proj1 Mu)in Look;destruct(Y0y _ _ _ Look)as(d&key&val& -> &T&K&V).
pose proof(YfF _ _ _ _ _ _ At Here)as In;rewrite deletion_arguments in In.
destruct In as[<-|[]].
destruct(Qd0.mmap_nth _ _ _ 0%nat _ Args eq_refl)as(w& [= <-] &Arg).
assert(Slot:Yj x ev 136=Word tab).
{ unfold Yj;rewrite(Keep tab Pub _(or_intror(or_introl eq_refl)));exact Pub. }
change(eval x(Ygp 136)=Some(ValWord d))in Arg.
rewrite(YeI x ev 136 tab Eu(Ycg x ev 136 Mu Fr ltac:(lia)eq_refl)Slot)in Arg.
injection Arg as<-.
set(y:=set_locals ls(dec_clock x)).
pose proof(YGa s x y tx msg Step(YMv x y tx msg eq_refl eq_refl eq_refl))as Sy.
assert(My:mapped y)by exact Mu.
pose proof Heap as(cursor&P&Lo&Max&A).
assert(Py:Yo y cursor)by exact P.
destruct(YGG(w2n cursor)y t _ My(ex_intro _ cursor(conj Py(conj(N.le_refl _)Max)))Run Logic.I)as(top&Pt&More&Cap).
destruct(YYQ y t _ My(ex_intro _ cursor(conj Py A))Run Logic.I)as(q&Qp&Al);rewrite Pt in Qp;injection Qp as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
refine(Yguv start s y t ev bs pl rows n bo arr tx log buf address msg fence first lo kb(Yev s ev)cursor top
Es After Layout Packet(layout_same s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x y eq_refl Old)Py Pt Al(conj More Cap)D Byte _ _ _).
- intros name I;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
+exact(YbI _ _(Ybx(strlit "journal_n")10) (Yi guestFn_htab_set)ltac:(vm_compute;reflexivity)y t _(proj1 My)Run).
+exact(YbI _ _(Ybx(strlit "journal")10) (Yi guestFn_htab_set)ltac:(vm_compute;reflexivity)y t _(proj1 My)Run).
+exact(YbI _ _(Ybx(strlit "journal_cap")10) (Yi guestFn_htab_set)ltac:(vm_compute;reflexivity)y t _(proj1 My)Run).
+exact(YbI _ _(Ybx(strlit "bs")10) (Yi guestFn_htab_set)ltac:(vm_compute;reflexivity)y t _(proj1 My)Run).
+exact(YbI _ _(Ybx(strlit "ts")10) (Yi guestFn_htab_set)ltac:(vm_compute;reflexivity)y t _(proj1 My)Run).
+exact(YbI _ _(Ybx(strlit "ws")10) (Yi guestFn_htab_set)ltac:(vm_compute;reflexivity)y t _(proj1 My)Run).
- intros base len Seg;destruct Res as(owns&Rt&Tickets).
destruct(Tickets ev rec(or_introl eq_refl)base len Seg)as(Own&Above).
split;[now left|split;[exact Above|exists owns]].
exact(conj(Ya4 x y _ _ _ _ _ eq_refl owns(Pres owns Rt))Own).
- intros a Low Clear.
exact(Ygtx s y t ev tx msg hp a tab ok on oo oc size stride key(Word val)ret
H Pub Order R Sy Dom(fun p B=>Keep tab Pub p(or_intror(or_intror B)))My Heap T K V Run(ex_intro _ cursor(conj Py Low))Clear).
Qed.
End QbkZ.
Module Qbka.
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
Import Qjt QbkZ QbYP Qbk5 QDc QbYO QbkR QbXf Qb83 Q6P QbhZ QbhV QbhX Qee Qb6 Qbhd Qyq Qty QiA Qar QY QT Qag Qcc Qan QaJ QfQ QaF Qaj QaD QQ Qa6 QbO Qab Qai Qao QJ Qac Qaa Qm3 QN QdC SiteTracker QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Parameters.
Import SourceSemantics.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yi guestFn_op_selfdestruct).
Local Abbreviation move:= (Yi guestFn_move_ether).
Theorem Ygux input ctxt initial k address lo kb start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>Ynj s y bs pl rows n bo arr tx log buf address msg fence first lo kb in
YrE msg tx s ->Yf9 s tx ->storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfB s bs pl rows n bo arr tx log buf address msg fence first lo ->reached QG.entry_call boot main start ->YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->mapped start ->reached main start YA s ->eval s Yaq=Some(ValWord(n2w 255)) ->Ycd s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcB bs tx msg fence first s ev ->Yak bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->Ybv s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->reached main start opcode h ->Yl h=Yl s ->lreach opcode h site x ->YN site(strlit "htab_set")args ->QJ.entry_call x(strlit "htab_set")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Step x ->Step z.
Proof.
intros D boot main builder Step Orders Links Layout Good Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Old.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:Ycu s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(YaN _ _ _(proj1 B))as((Fr&Gap&_) &_).
assert(Eh:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).
pose proof(proj1(proj1 Good)ev Ev)as Log.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
assert(Prev:Yb8 s x bs tx msg fence first).
{ refine(YgU4 h x site args(fun u=>Yb8 s u bs tx msg fence first)Mh _ _ _ At Here).
- intros u w Data Dm By Pre owns Rt.
refine(Yi0 u w bs tx msg fence first owns(Pre owns Rt)Dm By _ _).
+intros name _;now rewrite(f_equal snd Data:globals w=globals u).
+intros p _;now rewrite(f_equal fst Data:memory w=memory u).
- intros mid Path owns Rt.
exact(proj1(Ygun input ctxt initial k main start h mid s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal Path owns Rt)).
- intros q u argv p ls0 rt0 w val A C Ent R Pre.
pose proof(YJN input ctxt initial k main start h u s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal(YCO h u q argv A C))as Prefix.
assert(Slot:Yj s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YFZ s u ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as Header.
assert(M0:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)(YR guestAst _ initial D)).
pose proof(Yac _ _ _ _ A)as Trail.
pose proof(path_mapped _ _ _ _ Mh Trail)as Mx.
pose proof(YeU _ _ _ _ _ _ _ _ _ Trail C Ent)as Into.
pose proof(eq_trans(proj2(Yal _ _(proj1 active_writer_table)_ _ _ _(proj1 Mh)YvW Trail))Eh)as Ex.
destruct Ent as(vs&_&L&_).
assert(Fn:FLOOKUP Yh(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yi guestFn_emit_transfer_log,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of R with evaluate(_,?st)=_=>set(y:=st)in*end.
exact(Ygpu input ctxt initial k s y w ev rec bs tx msg fence first val D M0(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Hit Into))Fr Ex Packet Log Header(YeO s u y _ _ _ _ _ Pre(Ya4 u y _ _ _ _ _ eq_refl))R). }
destruct(Ygpi input ctxt initial k main start s boot address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log(fun h' mid H E Path=>Y0g input ctxt initial k main start h' mid s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower D Sys H U P M Site Fetch E B Loc Floor Order Time Init Journal Path)h site args x Hit Eq At Here)as(Hx&Cov&Cells).
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp&old&fresh&warm&Ptr&_&Hi&BT&TF&FM&MF&FH&_).
pose proof(path_mapped _ _ _ _ Mh(Yac _ _ _ _ At))as Mx.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
exact(Yguw boot s h x z pl rows n bo arr log buf address lo kb ev rec tail bs tx msg fence first hp site args body ls rt v
Before After Layout Good Ev Prev Old Mh Eh Fr(proj1(proj2(proj1(proj2 B))))Ptr ltac:(lia)ltac:(lia)Packet Cov(eq_trans(proj2 Mx)(eq_sym(proj2 Ms)))Cells Hx At Here En Call).
Qed.
End Qbka.
Module Qbkb.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjt Qbk4 Qbk7 Qbk8 Qbk6 Qbk9 Qee Qyq Qar QT Qfa Qan QaJ Qaj QaD QQ Qa6 QbO Qab Qai Qao QJ Qac QN SiteTracker QG.
Import QbkQ Qty Qb83 Qbk5 QbkX Q6P Qbka.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yi guestFn_op_selfdestruct).
Section Sites.
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Step:=(fun x:S=>Ynj s x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Theorem Yguy input ctxt s0 k sys t lower root stack ev rec tail l a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys YA s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YrE msg tx s ->Yf9 s tx ->YfB s bs pl rows n bo arr tx log buf address msg fence first lo ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ycd s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcB bs tx msg fence first s ev ->Yak bs tx ->eval s Yaq=Some(ValWord(n2w 255)) ->evaluate(YA,s)=(None,t) ->Step t.
Proof.
intros D start main Sys Site U P Time Floor Before After Orders Marks Packet Layout B Loc Order Fetch Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Sys)as M.
destruct(YaN _ _ _(proj1 B))as((Fr&Gap&_) &_).
pose proof(proj1(proj1(proj1(proj2 B))))as St.
refine(Ygu2 s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After main sys t lower ev rec
M(proj1 St)Site Fetch Fr Gap(YcE s ev rec St)Time _ Run).
intros h site f args x body ls rt v z Hit Eq Name At Here Old En Call Bound.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(Ygc s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)as Bh.
destruct(Y7y start s bs pl rows n bo arr tx log buf address msg fence first lo kb
Layout(proj1(proj2(proj2(proj2 B))))Orders Marks)as(Init&Journal).
destruct Name as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
- exact(Ygu6 s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After
h x z root stack ev rec tail l a b site args body ls rt v Mh Bh At Here En Call Old).
- exact(Ygu4 input ctxt s0 k sys h x z s root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Hit U P Time Floor Before After Layout Mh Bh At Here En Call Old).
- exact(Ygu5 input ctxt s0 k sys h x z s root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Hit U P Time Floor Before After Layout Mh Bh Eq Loc Order At Here En Call Bound Old).
- exact(Ygum input ctxt s0 k address lo kb sys s h site args x body ls rt v z root stack ev rec tail l
bs pl rows n bo arr tx log buf msg fence first a b lower D Layout Sys U P Before After M Site Fetch B Loc Order Floor Time
Init Journal Hit Eq At Here En Call Bound Old).
- exact(Yguu input ctxt s0 k address lo kb sys s h site args x body ls rt v z root stack ev rec tail l
bs pl rows n bo arr tx log buf msg fence first a b lower D Layout Packet Sys U P Before After M Site Fetch B Loc Order Floor Time
Init Journal Hit Eq At Here En Call Bound Old).
- exact(Ygux input ctxt s0 k address lo kb sys s h site args x body ls rt v z root stack ev rec tail l
bs pl rows n bo arr tx log buf msg fence first a b lower D Orders Marks Layout Packet Sys U P Before After M Site Fetch B Loc Order Floor Time
Init Journal Hit Eq At Here En Call Bound Old).
Qed.
End Sites.
End Qbkb.
Module Qbkc.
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
Import QcI Qbk4 QbNr QfM Q6P QbRc QHf QbNs QbNG Qyq Qar QbQG Qn9 QaF Qbk Qm3 QN Qae Qbk5.
Open Scope N_scope.
Local Opaque evaluate Yh dispatcher guestAst.
Import ListNotations.
 
Lemma Yguz {F}(start s t:state 64 F)ev hp bs pl rows n bo arr tx log buf address msg fence first lo kb:storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfB s bs pl rows n bo arr tx log buf address msg fence first lo ->YF s ev ->YF t ev ->Yo s hp ->
(forall b len,YcJ t ev b len ->YcJ s ev b len \/w2n hp<=w2n b) ->YjO t bs tx msg fence first ev ->Yg0w t ->Ynj s t bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfB t bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros Layout Old E Et Hp Origin Log Capacity Step.
set(builder:=BuilderKeyBuffer buf)in*.
assert(Id:forall e,YF t e ->e=ev).
{ intros e Ae;unfold YF in Ae,Et;rewrite Et in Ae;now injection Ae. }
destruct(Y7i s bs pl rows n bo arr tx log buf address msg fence first lo start ev kb Layout Old E)as(ws&item&L&Placed&Gap&Common&Prefix).
destruct(Step ws item L Placed Gap Common Prefix)as(Preserved&Cached).
pose proof(proj2 Gap ev E)as Apart.
pose proof(proj1(proj2 Old))as Clear.
split;[split|split;[|exact Capacity]].
- intros e Ae;rewrite(Id e Ae);exact Log.
- intros e Ae;rewrite(Id e Ae).
refine(Y3O t ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L Preserved _).
intros r I b len c k Alloc Seg.
destruct(Origin b len Alloc)as[Prev|Fresh];[exact(Apart r I b len c k Prev Seg)|].
destruct Common as(prior& (rn&_&_&_&_&_&_&Ext&_) &_).
destruct Prefix as(_&_&_&h&old&fresh&warm&Lay&_).
pose proof(proj1 Lay)as H;unfold Yo in H,Hp;rewrite Hp in H;injection H as<-.
right;refine(N.le_trans _ _ _ _ Fresh).
exact(YP4 s hp r c k(proj1(proj1(proj1(Ext hp old fresh warm Lay))r(in_or_app _ _ _(or_introl I))))Seg).
- intros e Ae(w&q&b&len&c&k&Cache&Alloc&Seg&Low&Above&Bad);rewrite(Id e Ae)in Alloc.
destruct(live_cache_unique t ws item w q(proj1 Cached)Cache)as(-> & ->).
destruct(Origin b len Alloc)as[Prev|Fresh].
+apply(Clear ev E);exists ws,item,b,len,c,k;exact(conj(proj1 Prefix)(conj Prev(conj Seg(conj Low(conj Above Bad))))).
+destruct(proj1 Prefix)as(h&H&_&_&Ws&C0).
unfold Yo in H,Hp;rewrite Hp in H;injection H as<-.
destruct(Yk3 s hp ws item Ws C0 c k(or_intror Seg))as(_&_&End).
apply Bad;right;lia.
Qed.
End Qbkc.
Module Qbkd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qjt Qbk4 Qbkb Qbkc Qb83 Q6P Qbhf Q8Y Qbgy Qyq Qar QY QT Qan QaJ QaF Qaj Qwo QaD QQ Qbk Qab Qai QJ Qkk Qaa QaI QaR QN QG Qae Qbk5.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Section Loss.
Context(s t:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Step:=(Ynj s t bs pl rows n bo arr tx log buf address msg fence first lo kb).
Definition Ygv0 ev(hp:word 64):Prop:=
(forall b len,Yev t ev b len ->Yev s ev b len \/w2n hp<=w2n b) /\
forall l data cap,Yj t ev 88=panSem.Word l ->Yj t l 0=panSem.Word data ->Yj t l 16=panSem.Word(n2w cap) ->cap<dimword 64 ->
(Yj s ev 88=panSem.Word l/\Yj s l 0=panSem.Word data/\Yj s l 16=panSem.Word(n2w cap)) \/
(w2n hp<=w2n data/\2<=cap/\
exists owns,Y7 t bs tx msg fence first owns/\owns data(8*cap)).
Lemma Ygv1 start ev hp:storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfB s bs pl rows n bo arr tx log buf address msg fence first lo ->YF s ev ->YF t ev ->Yo s hp ->w2n msg+176<=w2n hp ->YZ7 s t bs pl rows n bo arr tx log builder msg fence first ->Ygv0 ev hp ->Step ->YfB t bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros Layout Old Act Et Hp Low Pres(Del&Vector)Keep.
destruct(Y7i s bs pl rows n bo arr tx log buf address msg fence first lo start ev kb Layout Old Act)as(ws&item&L&Placed&Gap&Rows&Prefix).
destruct(Keep ws item L Placed Gap Rows Prefix)as(_&_&_&_&top&prev&fresh&warm&Lay&_).
assert(Tables:Yao t bs pl rows n bo arr tx log builder msg fence first)by(exists top,prev,fresh,warm;exact Lay).
specialize(Pres Tables).
refine(Yguz start s t ev hp bs pl rows n bo arr tx log buf address msg fence first lo kb
Layout Old Act Et Hp _ _ _ Keep).
- intros b len[D|(l&c&S0&Data&Size&Small&Heap&Len)].
+destruct(Del b len D);[left;now left|now right].
+destruct(Vector l b c S0 Data Size Small)as[(A&B&C)|(Above&_)];[left;right;exists l,c;auto 8|now right].
- intros l data cap Slot Data Size Small Heap.
destruct(Vector l data cap Slot Data Size Small)as[(A&B&C)|(Above&_&Own)].
+destruct(proj1(proj1 Old)ev Act l data cap A B C Small Heap)as(Floor&owns&T&O).
split;[exact Floor|exists owns;exact(conj(Pres owns T)O)].
+split;[lia|exact Own].
- intros e E l data Slot Data Tiny.
assert(e=ev)by(unfold YF in E,Et;rewrite Et in E;now injection E).
subst e;destruct(Vector l data 1 Slot Data Tiny ltac:(change(dimword 64)with 18446744073709551616;lia))as[(A&B&C)|(_&Impossible&_)];[exact(proj2(proj2 Old)ev Act l data A B C)|lia].
Qed.
End Loss.
End Qbkd.
Module Qbke.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbAu QbS5 Qmd Qnq QY QT Qag QbAw QbAv Qax Qcc QZ Qap QaF QQ Qzg Qab QfE Qf7 Qaf Qao QJ QN QG Qae Qad.
Open Scope N_scope.
Local Abbreviation emitter:=(Yi guestFn_emit_transfer_log).
Local Opaque evaluate Yh guestAst.
Lemma Ygv2 input ctxt s0 k en t ev l hp top rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start emitter en ->YH ev ->YF en ev ->Yo en hp ->w2n hp<=w2n Yz ->Yo t top ->Yj en ev 88=panSem.Word l ->YiY en ev(fun p=>p=(ev+n2w 88)%w) ->evaluate(emitter,en)=(Some(panSem.Return rv),t) ->Yj t ev 88=panSem.Word l/\YgEU en t l(w2n hp)top.
Proof.
intros D start M Enter Fr Ev H Hi Pt Slot Layout Run.
pose proof(path_mapped _ _ _ _ M Enter)as Me.
destruct(YfFn en t rv Me Run)as[Same|(x&b&ls&rt&v&z&At&E&Ex&Same)].
- unfold Yj,YgEU;unfold Yj;rewrite(f_equal fst Same:memory t=memory en).
split;[exact Slot|intros;now left].
- pose proof(YP _ _(proj1 Me)_ _ At)as Cx.
destruct(ProofBatch0082.QbAw.heap_checks)as(Table&Marks&Pure&NoInit).
assert(NoReset:forall q y args,reached emitter en q y ->YN q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;pose proof(YaU _ _(proj1 permanent_sponge_checks)_ _ _ _(proj1 Me)NoInit Visit)as Off.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Off. }
destruct(Ynf emitter en(w2n hp)(proj1 Me)NoReset YfFl Table Marks Pure(ex_intro _ hp(conj H(conj(N.le_refl _)Hi)))ProofBatch0082.QbAw.log_site x At eq_refl)as(h&Ptr&Bound).
pose proof(eq_trans(proj2(Yal _ _(proj1 active_writer_table)_ _ _ _(proj1 Me)ProofBatch0082.QbAw.ev_check At))Ev)as Owner.
pose proof(path_mapped _ _ _ _ Me At)as Mx.
assert(Keep:forall p,scratchStart<=w2n p ->memory x p=memory en p).
{ intros p High;exact(YfFm input ctxt s0 k en x ProofBatch0082.QbAw.log_site ProofBatch0082.QbAw.log_args p D(proj1 M)Enter High At(conj eq_refl eq_refl)). }
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Off:w2n(ev+n2w 88)%w=w2n ev+88)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
destruct Layout as(q&data&n&cap&Pub& (Data&Len&Size) &Above&Gap&Rest).
rewrite Slot in Pub;injection Pub as<-.
assert(Sx:Yj x ev 88=panSem.Word l).
{ unfold Yj;rewrite Keep by(rewrite Off;change(scratchStart<=w2n ev)in Pf;lia);exact Slot. }
assert(Vx:Yfg x l data n cap).
{ unfold Yfg,Yj;repeat split;rewrite Keep by(rewrite Yq by(pose proof(w2n_lt ev);lia);lia);assumption. }
destruct(Ydl x _ _ _ _ _ _ _ _ 0%nat _ _ Cx E ProofBatch0082.QbAw.append_decl eq_refl eq_refl)as(w& -> &Read&Name).
change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord w))in Read;rewrite Owner in Read;injection Read as<-.
destruct(Ydl x _ _ _ _ _ _ _ _ 1%nat _ _ Cx E ProofBatch0082.QbAw.append_decl eq_refl eq_refl)as(entry&_&_&Log).
set(y:=set_locals ls(dec_clock x)).
assert(Pz:Yo z top)by(unfold Yo in*;rewrite(f_equal snd Same:globals t=globals z)in Pt;exact Pt).
assert(Owned:YiY y ev(fun p=>p=(ev+n2w 88)%w)).
{ exists l,data,n,cap;exact(conj Sx(conj Vx(conj Above(conj Gap Rest)))). }
split.
+unfold Yj;rewrite(f_equal fst Same:memory t=memory z).
rewrite(proj2(Yf8U y z ev entry h v(fun p=>p=(ev+n2w 88)%w)Mx Fr Ptr(proj2 Bound)ltac:(intros p Eq;right;rewrite Eq,Off;lia)eq_refl Owned Name Log Ex)_ eq_refl);exact Sx.
+refine(YgEW en z t l(w2n hp)top top _(N.le_refl _)_).
2:{ intros;unfold Yj;now rewrite(f_equal fst Same:memory t=memory z). }
refine(YgEX en y z ev l(w2n hp)h top(fun _=>False)entry v
Mx Fr Name Log Sx(proj1 Bound)_ _ Pz Ex).
*exists data,n,cap;refine(conj Ptr(conj(proj2 Bound)(conj Vx _))).
destruct Rest as(Pos&Fit&End&_);repeat split;try assumption;contradiction.
*refine(YgEW en en y l(w2n hp)hp h(YgEV _ _ _ _) (proj1 Bound)_).
intros i I;change(Yj x l i=Yj en l i);unfold Yj.
rewrite Keep by(rewrite Yq by(pose proof(w2n_lt ev);lia);lia);reflexivity.
Qed.
End Qbke.
Module Qbkf.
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
Import QbXS QbWX QbkU Qbke Qbck QbSD Qb6 QHf QY QT Qa2 Qap QfQ QaF QaD Qd6 QQ Qzg Qab Qf7 QJ QaI QaR QN QG Qae.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import ListNotations.
Definition Ygv3 {F}(s t:state 64 F)ev l(hp:word 64)bs tx msg fence first:Prop:=Yj t ev 88=panSem.Word l/\
forall data cap,Yj t l 0=panSem.Word data ->Yj t l 16=panSem.Word(n2w cap) ->cap<dimword 64 ->
(Yj s l 0=panSem.Word data/\Yj s l 16=panSem.Word(n2w cap)) \/
(w2n hp<=w2n data/\2<=cap/\
exists owns,Y7 t bs tx msg fence first owns/\owns data(8*cap)).
Lemma Ygv4 {F}(s x t:state 64 F)ev l hp bs tx msg fence first:Ygv3 s x ev l hp bs tx msg fence first ->YgRB x t ev ->Yb8 x t bs tx msg fence first ->Ygv3 s t ev l hp bs tx msg fence first.
Proof.
intros(Slot&Post) (Pub&Head)Keep.
split;[exact(eq_trans Pub Slot)|].
intros data cap Data Size Small;rewrite(Head l Slot)in Data,Size by(cbn;auto).
destruct(Post data cap Data Size Small)as[Prev|(Above&Big&owns&Rt&O)];[now left|right].
exact(conj Above(conj Big(ex_intro _ owns(conj(Keep owns Rt)O)))).
Qed.
Theorem Ygv5 input ctxt s0 k s x t ev rec l ret bs pl rows n bo arr tx log builder msg fence first cursor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start(Yi guestFn_emit_transfer_log)x ->YH ev ->YF s ev ->YF x ev ->Ycu s ev rec ->Yj s ev 88=panSem.Word l ->YgRB s x ev ->w2n log+YJ<=w2n tx ->QHf.YjO s bs tx msg fence first ev ->Yj s l 16<>panSem.Word(n2w 1) ->Yb8 s x bs tx msg fence first ->Yao x bs pl rows n bo arr tx log builder msg fence first ->Yo x cursor ->evaluate(Yi guestFn_emit_transfer_log,x)=(Some(panSem.Return ret),t) ->Ygv3 s t ev l cursor bs tx msg fence first.
Proof.
intros D start M Visit Fr E Ex Live Slot Head After Res Big Pres(hp&old&fresh&warm&Lay)Ptr Run.
assert(cursor=hp)by(unfold Yo in Ptr;rewrite(proj1 Lay)in Ptr;now injection Ptr).
subst cursor.
pose proof Lay as(H&Align&Lim&BT&TF&FM&_).
pose proof(path_mapped _ _ _ _ M Visit)as Mx.
destruct(YgOd x t _ hp ret(or_introl eq_refl)Mx H Align Lim Run)as(top&Pt&Al&Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Bs:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals x)(strlit "bs"))by exact(YbI _ _(Ybx(strlit "bs")10) (Yi guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x t _(proj1 Mx)Run).
assert(Ts:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals x)(strlit "ts"))by exact(YbI _ _(Ybx(strlit "ts")10) (Yi guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x t _(proj1 Mx)Run).
assert(Keep:forall a,Y7V bs tx msg log((old++fresh)++warm)a ->memory t a=memory x a).
{ intros a Cell;exact(Ygur input ctxt s0 k s x t ev rec l hp ret a bs pl rows n bo arr tx log builder msg fence first old fresh warm
D M Visit Fr E Ex Live Slot Head After Res Pres Lay Cell Run). }
pose proof(YqZ x t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm
Lay Pt Al Span Bs Ts Dom Byte(fun a K=>Keep a(or_introl K)))as Post.
destruct Head as(Pub&Fields).
assert(Owned:YiY x ev(fun p=>p=(ev+n2w 88)%w)).
{ destruct Live as(tab&keys&nodes&ord&oc&size&stride&_&_&_&
(q&data&count&cap&S& (V0&V8&V16) &Low&Gap&Pos&Fit&End&Clear) &_).
rewrite Slot in S;injection S as<-.
exists l,data,count,cap;split;[exact(eq_trans Pub Slot)|].
split;[unfold Yfg;repeat split;rewrite(Fields l Slot)by(cbn;auto);assumption|].
refine(conj Low(conj Gap(conj Pos(conj Fit(conj End _))))).
intros p Eq;apply Clear;now left. }
destruct(Ygv2 input ctxt s0 k x t ev l hp top ret D M Visit Fr Ex H Lim Pt(eq_trans Pub Slot)Owned Run)as(SlotT&Origin).
split;[exact SlotT|].
intros data cap Data Size Small.
destruct(Origin data cap Data Size Small)as[(D0&C0)|(Floor&End&Wide&BigCap)].
- left;rewrite(Fields l Slot)in D0,C0 by(cbn;auto);auto.
- right;split;[exact Floor|split;[exact Wide|]].
destruct BigCap as[Large|Tiny];[|rewrite(Fields l Slot)in Tiny by(cbn;auto);contradiction].
exact(proj2(YgdN x t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm data(8*cap)Lay Post Floor ltac:(lia)End)).
Qed.
End Qbkf.
Module Qbkg.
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
Import Qjt QDc Qbkd QbYO QbkR Qbkf QbXf Q6P QbhV Qee Qb6 Qyq QiA Qar QY QT Qag Qcc Qan QaJ QfQ QaF Qaj QaD QQ Qa6 QbO Qab Qai Qao QJ Qac Qkk Qaa QN QdC SiteTracker QG Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Parameters.
Import SourceSemantics.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yi guestFn_op_selfdestruct).
Local Abbreviation move:= (Yi guestFn_move_ether).
Theorem Ygv6 input ctxt initial k address lo kb hp start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfB s bs pl rows n bo arr tx log buf address msg fence first lo ->reached QG.entry_call boot main start ->YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->mapped start ->reached main start YA s ->eval s Yaq=Some(ValWord(n2w 255)) ->Ycd s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcB bs tx msg fence first s ev ->Yak bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->Ybv s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->reached main start opcode h ->Yl h=Yl s ->lreach opcode h site x ->YN site(strlit "emit_transfer_log")args ->QJ.entry_call x(strlit "emit_transfer_log")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Yo s hp ->Ygv3 s z ev l hp bs tx msg fence first.
Proof.
intros D boot main builder Layout Good Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Hp.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:Ycu s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(YaN _ _ _(proj1 B))as((Fr&Gap&_) &_).
assert(Eh:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).
pose proof(YJN input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal(YCO h x site args At Here))as Prefix.
assert(Slot:Yj s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YFZ s x ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as Header.
assert(M0:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)(YR guestAst _ initial D)).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(Yac _ _ _ _ At)as Trail.
pose proof(path_mapped _ _ _ _ Mh Trail)as Mx.
pose proof(YeU _ _ _ _ _ _ _ _ _ Trail Here En)as Into.
pose proof(eq_trans(proj2(Yal _ _(proj1 active_writer_table)_ _ _ _(proj1 Mh)YvW Trail))Eh)as Ex.
destruct En as(vs&_&L&_).
assert(Fn:FLOOKUP Yh(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yi guestFn_emit_transfer_log,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
pose proof(Ygun input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal(YCO h x site args At Here))as Rel.
destruct(Prefix _(or_introl(or_introl eq_refl)))as(Tables&Cov&_).
destruct(Cov hp Hp)as(cursor&Ptr&Grow&_).
assert(Big:Yj s l 16<>panSem.Word(n2w 1)).
{ pose proof Packet as(tab&keys&nodes&ord&oc&size&stride&_&_&_&
(q&data&count&cap&S& (V0&V8&V16) &_) &_).
rewrite Slot in S;injection S as<-;exact(proj2(proj2 Good)ev Ev l data Slot V0). }
destruct(Ygv5 input ctxt initial k s y z ev rec l v bs pl rows n bo arr tx log builder msg fence first cursor
D M0(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Hit Into))Fr Ev Ex Packet Slot Header After(proj1(proj1 Good)ev Ev)Big(fun owns Rt=>Ya4 x y _ _ _ _ _ eq_refl owns(proj1(Rel owns Rt)))
(proj1(Yel x y bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables))Ptr Call)as(SlotT&Origin).
split;[exact SlotT|].
intros data cap Data Size Small.
destruct(Origin data cap Data Size Small)as[Prev|(Above&Rest)];[now left|right;split;[lia|exact Rest]].
Qed.
Lemma Ygv7 s t ev l hp bs tx msg fence first:Yj s ev 88=panSem.Word l ->
(forall b len,Yev t ev b len ->Yev s ev b len \/w2n hp<=w2n b) ->Ygv3 s t ev l hp bs tx msg fence first ->Ygv0 s t bs tx msg fence first ev hp.
Proof.
intros Slot Back(End&Post);split;[exact Back|].
intros q data cap Q Data Size Small;rewrite End in Q;injection Q as<-.
destruct(Post data cap Data Size Small)as[Old|New];[left;auto|now right].
Qed.
End Qbkg.
Module Qbkh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbkg Qbkd Qbkf QbXf Qb6 QY QZ QfQ Qbk Qkk QN.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Section Headers.
Context(s:S)(ev l hp bs tx msg fence first:word 64).
Definition Ygv8(x:S):Prop:=Yj x ev 136=Yj s ev 136/\
(forall b len,Yev x ev b len ->Yev s ev b len \/w2n hp<=w2n b) /\
Ygv3 s x ev l hp bs tx msg fence first.
Lemma Ygv9:Yj s ev 88=panSem.Word l ->Ygv8 s.
Proof.
intros Slot;split;[reflexivity|split;[auto|]].
split;[exact Slot|intros;now left].
Qed.
Lemma YgvA x:Yj s ev 88=panSem.Word l ->Ygv8 x ->Ygv0 s x bs tx msg fence first ev hp.
Proof. intros Slot(_&Back&Post);exact(Ygv7 s x ev l hp bs tx msg fence first Slot Back Post). Qed.
Lemma YgvB x y rec:Ycu s ev rec ->Ygv8 x ->
(forall p,YgRk ev rec l p ->memory y p=memory x p) ->Yb8 x y bs tx msg fence first ->Ygv8 y.
Proof.
intros(tab&keys&nodes&ord&cap&size&stride&Init&_&
(Lo&ON&NK&KT&TE) &_&Rec&_) (Slot&Back&Post)Keep Own.
assert(Pub:Yj y ev 136=Yj x ev 136)by(apply Keep;right;now left).
split;[exact(eq_trans Pub Slot)|split].
2:{ refine(Ygv4 s x y ev l hp bs tx msg fence first Post _ Own).
apply(YFZ x y ev l(proj1 Post));intros p I;apply Keep;now left. }
intros b len(d&k&n&o&c&S0&K&N&O&C&Rest).
rewrite Pub,Slot,Init in S0;injection S0 as<-.
assert(Copy:forall i,i<=80 ->Yj y tab i=Yj x tab i).
{ intros i Small;apply Keep;right;right;rewrite Yq by(pose proof(w2n_lt ev);lia);lia. }
rewrite Copy in K,N,O,C by lia.
apply Back;exists tab,k,n,o,c;rewrite Slot;auto 8.
Qed.
End Headers.
End Qbkh.
Module Qbki.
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
Import QbXV QbYS Qbk2 Qbk3 Qbkg QDc Qbkd Qbkf Qb6 Qbhd QSn Qd0 Qcs QY QT QDA Qcc Qap QfQ QaF QAK QbCv QQ Qiw Qab Qbl Qao QJ QeN QWw QN Qip SiteTracker QcY QhO Qae Qam.
Import Qbkh Qbhe QZ.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation opcode:=(Yi guestFn_op_selfdestruct).
Theorem YgvC(s h x t:state 64 HostMemory.HostMemory)l ev rec tail bs tx msg fence first hp site args body ls rt ret:mapped h ->YF h ev ->YH ev ->Ycr s bs tx msg fence first((ev,rec)::tail) ->Yo s hp ->w2n msg+176<=w2n hp ->w2n tx+72<=w2n hp ->Ycu s ev rec ->covered_step s x tx msg ->memaddrs x=memaddrs s ->
(forall tab,Yj s ev 136=Word tab ->forall a,YxY s tab ev a ->memory x a=memory s a) ->Ygg x ->lreach opcode h site x ->YN site(strlit "htab_set")args ->QJ.entry_call x(strlit "htab_set")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return ret),t) ->Yj s ev 88=Word l ->Yb8 s x bs tx msg fence first ->Ygv3 s x ev l hp bs tx msg fence first ->Ygv8 s ev l hp bs tx msg fence first t.
Proof.
intros M Ev Fr Res H Msg Tx Packet Step Dom Keep Heap At Here En Run SlotL Pres Old.
destruct(Ygtv s h x t ev rec tx msg hp site args body ls rt ret
M Ev Fr H Packet Step Dom Keep Heap At Here En Run)as(Header&Back).
split.
{ destruct(Ygpx s h x t ev rec tail bs tx msg fence first hp site args body ls rt ret
M Ev Fr Res H Msg Tx Packet Step Dom Keep Heap At Here En Run)as(_&Words).
destruct Packet as(tab&keys&nodes&ord&cap&size&stride&Pub&_).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Off:w2n(ev+n2w 136)%w=w2n ev+136)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
unfold Yj;rewrite Words by(rewrite Off;change(scratchStart<=w2n ev)in Pf;lia).
exact(Keep tab Pub _(or_intror(or_introl eq_refl))). }
split;[exact Back|refine(Ygv4 s x t ev l hp bs tx msg fence first Old Header _)].
destruct Packet as(tab&ok&on&oo&oc&size&stride&Pub&R&Order&_&BoundRec&_).
destruct En as(vs&Args&Look&Tick).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mu.
pose proof(eq_trans(proj2(YpI _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YvW At))Ev)as Eu.
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mu)setter_decl Look)as Eq;subst body.
rewrite(proj1 Mu)in Look;destruct(Y0y _ _ _ Look)as(d&key&val& -> &T&K&V).
pose proof(YfF _ _ _ _ _ _ At Here)as In;rewrite deletion_arguments in In.
destruct In as[<-|[]].
destruct(Qd0.mmap_nth _ _ _ 0%nat _ Args eq_refl)as(w& [= <-] &Arg).
assert(Slot:Yj x ev 136=Word tab).
{ unfold Yj;rewrite(Keep tab Pub _(or_intror(or_introl eq_refl)));exact Pub. }
change(eval x(Ygp 136)=Some(ValWord d))in Arg.
rewrite(YeI x ev 136 tab Eu(Ycg x ev 136 Mu Fr ltac:(lia)eq_refl)Slot)in Arg.
injection Arg as<-.
set(y:=set_locals ls(dec_clock x)).
pose proof(YGa s x y tx msg Step(YMv x y tx msg eq_refl eq_refl eq_refl))as Sy.
assert(My:mapped y)by exact Mu.
pose proof Heap as(cursor&P&Lo&Max&A).
assert(Py:Yo y cursor)by exact P.
destruct(YGG(w2n cursor)y t _ My(ex_intro _ cursor(conj Py(conj(N.le_refl _)Max)))Run Logic.I)as(top&Pt&More&Cap).
destruct(YYQ y t _ My(ex_intro _ cursor(conj Py A))Run Logic.I)as(q&Qp&Al);rewrite Pt in Qp;injection Qp as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
pose proof(YB9 y t ret My Run)as Keys.
intros owns Rt.
pose proof(Ya4 x y _ _ _ _ _ eq_refl owns Rt)as Tables.
refine(Yeyd y t bs tx msg fence first cursor top owns Tables Py Pt Al(conj More Cap)
(Keys _(or_introl eq_refl)) (Keys _(or_intror(or_introl eq_refl)))D Byte _).
intros old fresh warm Bl Tr W G a A0.
assert(Fz:YfQf y cursor bs tx msg owns a)by(exists old,fresh,warm;auto).
pose proof(YfQg y cursor bs tx msg fence first owns Tables Py a Fz)as Bound.
refine(Ygtx s y t ev tx msg hp a tab ok on oo oc size stride key(Word val)ret
H Pub Order R Sy Dom(fun p B=>Keep tab Pub p(or_intror(or_intror B)))My Heap T K V Run(ex_intro _ cursor(conj Py Bound))_).
intros base len Seg;destruct Res as(more&R0&Reg).
destruct(Reg ev rec(or_introl eq_refl)base len Seg)as(Own&Above).
exact(Ygpt s y bs tx msg fence first cursor owns more base len a(YeO s x y _ _ _ _ _ Pres(Ya4 x y _ _ _ _ _ eq_refl))R0 Own Above Fz).
Qed.
End Qbki.
Module Qbkj.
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
Import Qjt QbYP Qbki Qbkg QDc Qbkd QbXS QbYO QbkR Qbkf QbXf Qb83 Q6P QbhZ QbhV QbhX Qee Qb6 Qbhd Qyq Qty QiA Qar QY QT Qag Qcc Qan QaJ QfQ QaF Qaj QaD QQ Qa6 QbO Qab Qai Qao QJ QaV Qac Qaa Qm3 QN QdC SiteTracker QG Qae.
Import Qbkh.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Parameters.
Import SourceSemantics.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yi guestFn_op_selfdestruct).
Local Abbreviation move:= (Yi guestFn_move_ether).
Theorem YgvD input ctxt initial k address lo kb cursor start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
YrE msg tx s ->Yf9 s tx ->storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfB s bs pl rows n bo arr tx log buf address msg fence first lo ->reached QG.entry_call boot main start ->YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->mapped start ->reached main start YA s ->eval s Yaq=Some(ValWord(n2w 255)) ->Ycd s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcB bs tx msg fence first s ev ->Yak bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->Ybv s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->reached main start opcode h ->Yl h=Yl s ->lreach opcode h site x ->YN site(strlit "htab_set")args ->QJ.entry_call x(strlit "htab_set")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Yo s cursor ->Ygv8 s ev l cursor bs tx msg fence first z.
Proof.
intros D boot main builder Orders Links Layout Good Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Hp.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:Ycu s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(YaN _ _ _(proj1 B))as((Fr&Gap&_) &_).
assert(Eh:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).
pose proof(proj1(proj1 Good)ev Ev)as Log.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
assert(Prev:Yb8 s x bs tx msg fence first).
{ refine(YgU4 h x site args(fun u=>Yb8 s u bs tx msg fence first)Mh _ _ _ At Here).
- intros u w Data Dm By Pre owns Rt.
refine(Yi0 u w bs tx msg fence first owns(Pre owns Rt)Dm By _ _).
+intros name _;now rewrite(f_equal snd Data:globals w=globals u).
+intros p _;now rewrite(f_equal fst Data:memory w=memory u).
- intros mid Path owns Rt.
exact(proj1(Ygun input ctxt initial k main start h mid s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal Path owns Rt)).
- intros q u argv p ls0 rt0 w val A C Ent R Pre.
pose proof(YJN input ctxt initial k main start h u s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal(YCO h u q argv A C))as Prefix.
assert(Slot:Yj s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YFZ s u ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as Header.
assert(M0:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)(YR guestAst _ initial D)).
pose proof(Yac _ _ _ _ A)as Trail.
pose proof(path_mapped _ _ _ _ Mh Trail)as Mx.
pose proof(YeU _ _ _ _ _ _ _ _ _ Trail C Ent)as Into.
pose proof(eq_trans(proj2(Yal _ _(proj1 active_writer_table)_ _ _ _(proj1 Mh)YvW Trail))Eh)as Ex.
destruct Ent as(vs&_&L&_).
assert(Fn:FLOOKUP Yh(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yi guestFn_emit_transfer_log,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of R with evaluate(_,?st)=_=>set(y:=st)in*end.
exact(Ygpu input ctxt initial k s y w ev rec bs tx msg fence first val D M0(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Hit Into))Fr Ex Packet Log Header(YeO s u y _ _ _ _ _ Pre(Ya4 u y _ _ _ _ _ eq_refl))R). }
destruct(Ygpi input ctxt initial k main start s boot address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log(fun h' mid H E Path=>Y0g input ctxt initial k main start h' mid s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower D Sys H U P M Site Fetch E B Loc Floor Order Time Init Journal Path)h site args x Hit Eq At Here)as(Hx&Cov&Cells).
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp&old&fresh&warm&Ptr&_&Hi&BT&TF&FM&MF&FH&_).
pose proof(path_mapped _ _ _ _ Mh(Yac _ _ _ _ At))as Mx.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(cursor=hp)by(unfold Yo in Hp;rewrite Ptr in Hp;now injection Hp);subst cursor.
assert(Slot:Yj s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
refine(YgvC s h x z l ev rec tail bs tx msg fence first hp site args body ls rt v
Mh Eh Fr(proj1(proj2(proj1(proj2 B))))Ptr ltac:(lia)ltac:(lia)Packet Cov(eq_trans(proj2 Mx)(eq_sym(proj2 Ms)))Cells Hx At Here En Call Slot Prev _).
refine(YgU4 h x site args(fun u=>Ygv3 s u ev l hp bs tx msg fence first)Mh _ _ _ At Here).
- intros u w Data Dm By Pre.
refine(Ygv4 s u w ev l hp bs tx msg fence first Pre _ _).
+unfold YgRB,Yj;rewrite(f_equal fst Data:memory w=memory u);auto.
+intros owns Rt;refine(Yi0 u w bs tx msg fence first owns Rt Dm By _ _).
*intros name _;now rewrite(f_equal snd Data:globals w=globals u).
*intros p _;now rewrite(f_equal fst Data:memory w=memory u).
- intros mid Path.
pose proof(YJN input ctxt initial k main start h mid s root stack ev rec tail l bs pl rows n bo arr tx log
builder msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal Path)as Prefix.
destruct(YFZ s mid ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as(Pub&Fields).
split;[exact(eq_trans Pub Slot)|].
intros data cap Data Size Small;rewrite(Fields l Slot)in Data,Size by(cbn;auto);now left.
- intros q u argv p ls0 rt0 w val A C Ent R Pre.
refine(Ygv6 input ctxt initial k address lo kb hp start s h q argv u p ls0 rt0 val w root stack ev rec tail l
bs pl rows n bo arr tx log buf msg fence first a b lower D Layout Good Sys U P Before After M Site Fetch B Loc Order Floor Time
Init Journal Hit Eq A C Ent R _ Ptr).
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ A)C Ent)as Into.
pose proof(Yn _ _ _ _ _ _ Hit Into)as Path.
pose proof(N.le_trans _ _ _ Time(YaO _ _ _ _ Path))as Cut;rewrite R in Cut;exact Cut.
Qed.
End Qbkj.
Module Qbkk.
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
Import Qjt QbXd QbXg Qbkg QbXR QbYO Qbkh QbXf Q6P QbhV QbhX Qee Qyq Qar QY QT Qan QaJ QZ QfQ QaF QaD QQ Qa6 QbO Qai Qao QJ Qac Qaa QN QdC SiteTracker QG Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Parameters.
Import SourceSemantics.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yi guestFn_op_selfdestruct).
Local Abbreviation move:= (Yi guestFn_move_ether).
Theorem YgvE input ctxt initial k address lo kb hp start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfB s bs pl rows n bo arr tx log buf address msg fence first lo ->reached QG.entry_call boot main start ->YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->mapped start ->reached main start YA s ->eval s Yaq=Some(ValWord(n2w 255)) ->Ycd s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcB bs tx msg fence first s ev ->Yak bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->Ybv s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->reached main start opcode h ->Yl h=Yl s ->lreach opcode h site x ->YN site(strlit "emit_transfer_log")args ->QJ.entry_call x(strlit "emit_transfer_log")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Yo s hp ->Ygv8 s ev l hp bs tx msg fence first z.
Proof.
intros D boot main builder Layout Good Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Hp.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:Ycu s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(YaN _ _ _(proj1 B))as((Fr&Gap&_) &_).
assert(Eh:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).
pose proof(YCO h x site args At Here)as Path.
pose proof(YJN input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log
builder msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal Path)as Prefix.
assert(Slot:Yj s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YFZ s x ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as Header.
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(top&old&fresh&warm&Ptr&_&Hi&BT&TF&FM&MF&FH&_).
assert(hp=top)by(unfold Yo in Hp;rewrite Ptr in Hp;now injection Hp);subst top.
pose proof(YgR9 s ev rec bs tx msg fence first hp Fr Packet(proj1(proj1 Good)ev Ev)Hp Hi ltac:(lia)ltac:(lia))as Seed.
assert(Pre:YgRd s x ev tx msg).
{ split;[exact(proj1(proj2(Prefix _(or_introl(or_introl eq_refl)))))|].
intros tab Pub p Cell.
destruct(YgRm s ev rec l hp tab p Packet Fr Hp Slot Pub Cell)as[Watch|(base&len&Seg&Cell0)].
- exact(proj2(proj2(Prefix p Watch))).
- exact(Y0g input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log
builder msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal Path base len Seg p Cell0). }
destruct(YgRf input ctxt initial k s h x z hp ev rec bs pl rows n bo arr tx log builder msg fence first site args body ls rt v
D(Yn _ _ _ _ _ _ Sys Hit)Fr Eh Hp ltac:(lia)ltac:(lia)Packet Seed Header(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate)Floor)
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
- exact(Ygv6 input ctxt initial k address lo kb hp start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Layout Good Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Hp).
Qed.
End Qbkk.
Module Qbkl.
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
Import Qjh Qjt QbXn QbhT QCd QbhM QbYs QbXf QHV QbhU Qee QbYr Qb6 QiA QT QU Qan QaJ QZ Qm5 QgB QQ Qa6 QbO Qab Qai Qao QJ Qac Qaa QN QdC SiteTracker QG Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yi guestFn_op_selfdestruct).
Theorem YgvF input ctxt initial k main start(o:S)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in
reached QG.entry_call boot main start ->YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->mapped start ->reached main start YA o ->eval o Yaq=Some(ValWord(n2w 255)) ->Ycd o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b o ->YcB bs tx msg fence first o ev ->w2n YG<=w2n bs ->Yak bs tx ->lower<=clock(snd(evaluate(main,start))) ->Ybv o bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals o)(strlit "journal")=Some(ValWord log) ->forall h site f args x body ls rt v z,reached main start opcode h ->Yl h=Yl o ->List.In f(List.map strlit["warm_address";"is_account_alive";"get_account";"move_ether"]) ->lreach opcode h site x ->YN site f args ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->forall p,YgRk ev rec l p ->memory z p=memory x p.
Proof.
intros D boot Sys U P Map Site Fetch Bo Loc Floor Order Time Io Journal.
destruct(YaN _ _ _(proj1 Bo))as((Fr&Gap&_) &_).
intros h site f args x body ls rt v z Hit Eq Name At Here En Call Bound addr Watch.
destruct(YgRl input ctxt initial k main start h o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys Hit U P Site Eq Bo Time addr Watch)as(High&Place&Witness).
pose proof(path_mapped _ _ _ _ Map Hit)as M.
pose proof(Ygc o o h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq Bo)as B.
pose proof(Yn _ _ _ _ _ _ Sys Hit)as Visit.
pose proof(Yac _ _ _ _ At)as Atx.
pose proof(path_mapped _ _ _ _ M Atx)as Mx.
pose proof(YeU _ _ _ _ _ _ _ _ _ Atx Here En)as Into.
pose proof(Witness _ _ _ _ Into Call Bound)as Safe.
destruct Name as[<-|[<-|[<-|[<-|[]]]]].
- destruct(destruct_warm_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B At Here)as(Bx&Addr& ->).
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yh(strlit "warm_address")=Some([(strlit "addr",One)],(Yi guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
destruct(YgUn y z o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b v
Mx(Ygc o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Bx)eq_refl Call)as(_&Frame&Keep).
exact(Keep addr High).
- destruct(YTw h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B Floor At Here)as(Ix&Addr& ->).
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yh(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yi guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
pose proof(Yis x y bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as Ty.
assert(Sep:YcL bs(ev+n2w 240)%w).
{ destruct Fr as(Pf&Rf&_).
change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yz<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yz)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
exact(or_intror(conj Hi Fit)). }
assert(Mode:Yd6 y bs tx(ev+n2w 240)%w).
{ destruct Sep as[Low|Hi];[exact(YoS y bs pl rows n bo arr tx log builder msg fence first _ Ty Low)|now left]. }
destruct(Yf5 y bs tx _(proj2(proj2 Ty))Mode)as(Tx&Bl).
exact(YgUp y z v addr _ bs pl rows n bo arr tx log builder msg fence first
Mx(proj1 Ty)Tx eq_refl High Safe Call).
- destruct(YgpK input ctxt initial k h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower body ls rt v z
D Visit U P M Eq B Loc Floor Order At Here En Call Bound)as(key&Key&Ix&Ax& ->).
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Ax;rewrite Ax in Read;injection Read as<-.
assert(Fn:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(c:=st)in*end.
pose proof(Yis x c bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as Tc.
exact(Ygpa input ctxt initial k c z v addr bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Visit Into)Mx Tc key(YgW x c bs tx msg fence first key(Ya4 x c bs tx msg fence first eq_refl)Key)eq_refl High Safe Call).
- destruct(YgpZ input ctxt initial k main start o h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P Map Site Fetch Bo Loc Order Floor Time Io Journal Hit Eq At Here En Call Bound)as(_&T&Cov&_&Keep).
exact(Keep addr High Safe).
Qed.
End Qbkl.
Module Qbkm.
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
Import Qjh Qjt QbXn Qbkl QbhT QbhM Qbkh QHV Qee QbYw QCu QbYx QiA QT QU Qan QaJ QZ QfQ Qm5 QgB QQ Qa6 QbO Qab Qai Qao QJ Qac Qaa QN QdC SiteTracker QG Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yi guestFn_op_selfdestruct).
Theorem YgvG input ctxt initial k main start hp(o:S)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in
reached QG.entry_call boot main start ->YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->mapped start ->reached main start YA o ->eval o Yaq=Some(ValWord(n2w 255)) ->Ycd o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b o ->YcB bs tx msg fence first o ev ->w2n YG<=w2n bs ->Yak bs tx ->lower<=clock(snd(evaluate(main,start))) ->Ybv o bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals o)(strlit "journal")=Some(ValWord log) ->forall h site f args x body ls rt v z,reached main start opcode h ->Yl h=Yl o ->List.In f(List.map strlit["warm_address";"is_account_alive";"get_account";"move_ether"]) ->lreach opcode h site x ->YN site f args ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Ygv8 o ev l hp bs tx msg fence first x ->Ygv8 o ev l hp bs tx msg fence first z.
Proof.
intros D boot Sys U P Map Site Fetch Bo Loc Floor Order Time Io Journal h site f args x body ls rt v z Hit Eq Name At Here En Call Bound Old.
destruct(YaN _ _ _(proj1 Bo))as((Fr&Gap&_) &_).
assert(Packet:Ycu o ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 Bo)))))).
refine(YgvB o ev l hp bs tx msg fence first x z rec Packet Old _ _).
{ exact(YgvF input ctxt initial k main start o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P Map Site Fetch Bo Loc Floor Order Time Io Journal h site f args x body ls rt v z Hit Eq Name At Here En Call Bound). }
pose proof(path_mapped _ _ _ _ Map Hit)as M.
pose proof(Ygc o o h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq Bo)as B.
pose proof(Yn _ _ _ _ _ _ Sys Hit)as Visit.
pose proof(Yac _ _ _ _ At)as Atx.
pose proof(path_mapped _ _ _ _ M Atx)as Mx.
pose proof(YeU _ _ _ _ _ _ _ _ _ Atx Here En)as Into.
destruct Name as[<-|[<-|[<-|[<-|[]]]]].
3:{ destruct(YgpL input ctxt initial k h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower body ls rt v z
D Visit U P M Eq B Loc Floor Order At Here En Call Bound)as(Pass&_).
intros owns Rt;exact(Pass owns Rt). }
all:enough(Rel:YrT x z bs tx msg fence first)by(intros owns Rt;exact(proj1(Rel owns Rt))).
+destruct(destruct_warm_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B At Here)as(Bx&Addr& ->).
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yh(strlit "warm_address")=Some([(strlit "addr",One)],(Yi guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
refine(Yqg x y z _ _ _ _ _(YvM x y _ _ _ _ _ eq_refl)_).
exact(YgUv y z o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b v
Mx(Ygc o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Bx)eq_refl Call).
+destruct(YTw h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B Floor At Here)as(Ix&Addr& ->).
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yh(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yi guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
pose proof(Yis x y bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as Ty.
assert(Sep:YcL bs(ev+n2w 240)%w).
{ destruct Fr as(Pf&Rf&_).
change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yz<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yz)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
exact(or_intror(conj Hi Fit)). }
assert(Mode:Yd6 y bs tx(ev+n2w 240)%w).
{ destruct Sep as[Low|Hi];[exact(YoS y bs pl rows n bo arr tx log builder msg fence first _ Ty Low)|now left]. }
destruct(Yf5 y bs tx _(proj2(proj2 Ty))Mode)as(Tx&Bl).
refine(Yqg x y z _ _ _ _ _(YvM x y _ _ _ _ _ eq_refl)_).
exact(YgUu input ctxt initial k y z v lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Visit Into)U P Call Bound Floor _ Tx Bl eq_refl(proj1 Ty)).
+destruct(YgpZ input ctxt initial k main start o h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P Map Site Fetch Bo Loc Order Floor Time Io Journal Hit Eq At Here En Call Bound)as(_&T&Cov&_&Keep).
exact(proj2 Cov).
Qed.
End Qbkm.
Module Qbkn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qbe QhN QDc QOZ QbZ0 QbUD QiA QT Qcc Qap QaG QbU QaU QAK QpQ QQ QbS Qab QdT Qao QJ Qac Qah Qkx QhC QN SiteTracker Qam.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Local Abbreviation opcode:=(Yi guestFn_op_selfdestruct).
Theorem YgvH {F}(h t:state 64 F)ev(P:state 64 F->Prop)r lower:mapped h ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->
(forall x y,mapped x ->Yln x y ->
(forall a,YKB ev a ->w2n a+8<=w2n ev+240 ->memory y a=memory x a) ->P x ->P y) ->
(forall site f args x body ls rt v z,List.In f YMx ->lreach opcode h site x ->YN site f args ->P x ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->P z) ->P h ->evaluate(opcode,h)=(r,t) ->Yaf r ->lower<=clock t ->P t.
Proof.
intros M Ev Fr Move Write Init Run Good Time.
assert(Active:forall q x,lreach opcode h q x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev)).
{ intros q x L;exact(eq_trans(proj2(YpI _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YvW L))Ev). }
refine(YEt opcode h P YOC YCN M _ _ _ destruct_checked r t Init Run _).
- intros x y Mx Eq D B;apply(Move x y Mx);[|intros;now rewrite(f_equal fst Eq:memory y=memory x)].
refine(conj(f_equal snd Eq)(conj D(conj B _)));intros;now rewrite(f_equal fst Eq:memory y=memory x).
- intros q Check x o z L Px Body Flow.
refine(Move x z(path_mapped _ _ _ _ M(Yac _ _ _ _ L))
(YgRX h x z ev q o(proj1 M)(Active q x L)Fr Check L Body Flow)_ Px).
intros a Slots MaskRange.
pose proof(proj1 M)as C.
specialize(Active q x L).
apply orb_true_iff in Check as[Check|Sq].
+assert(Read:YlJ(fun _=>false)q=true).
{ destruct q;cbn[Yqe]in Check;try discriminate Check;cbn[Qah.YlJ Qac.YlJ];try reflexivity.
destruct v;[reflexivity|discriminate Check]. }
assert(NoCalls:@read_env F(fun _=>false))by(intros f Impossible;discriminate Impossible).
pose proof(Yf7 _ NoCalls q Read x z o(Yc2 _ _ _ _ C L)Body)as Eq.
rewrite(f_equal fst Eq:memory z=memory x);reflexivity.
+destruct q;try discriminate Sq.
lazymatch type of Sq with Yvv _ ?a ?e=true=>rename a into dstExp;rename e into valExp end.
pose proof Body as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x dstExp)as[[[dst]| |]|]eqn:A,(eval x valExp)as[v|]eqn:V;try(injection E as<- <-;cbn in Flow;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as<- <-;cbn in Flow;contradiction).
injection E as<- _.
destruct(YAq _ _ _ x ev dst v Sq Active A V)as(i&wv&In& -> & ->).
apply(proj2(proj2(YbK _ _ _ _ _ _ A V Body)));destruct In as[<-|[]];apply Slots;cbn;tauto.
- intros site f args Check Here x body ls rt o z L Px En Body Flow.
pose proof(Yac _ _ _ _ L)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
unfold YCN in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[[Read|Gas]|Mask]|W].
+destruct En as(vs&_&Lk&_);rewrite(proj1 Mx)in Lk.
pose proof(YbV 8 f Read vs body ls rt Lk(set_locals ls(dec_clock x))z o(proj1 Mx)Body)as Eq.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
refine(Move x z Mx(conj(f_equal snd Eq)(conj D(conj B _)))_ Px);intros;now rewrite(f_equal fst Eq:memory z=memory x).
+refine(Move x z Mx(Y4s x z ev f args body ls rt o Mx Fr(Active site x L)Gas En Body Flow)_ Px).
intros a Slots _;exact(YgV0 x z ev f args body ls rt o Mx Fr(Active site x L)Gas En Body Flow a Slots).
+apply bool_decide_spec in Mask;subst f.
refine(Move x z Mx(YWb x ev(strlit "to_address_masked")args 0 body ls rt o z eq_refl Mx Fr(Active site x L)En Body Flow)_ Px).
intros a Slots MaskRange.
destruct En as(vs&_&Look&_);set(en:=set_locals ls(dec_clock x))in*.
destruct o as[[| | | |v|tag ex|evt]|];try contradiction Flow.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;rewrite(proj1 Mx)in Look.
exact(Ynd 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs body ls rt Look en z ex(proj1 Mx)Body). }
assert(D:FLOOKUP Yh(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yi guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)D Look)as ->.
assert(Roof:w2n ev+280<=dimword 64)by(destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
apply(proj2(YwL en z ev v(proj1 Mx)(Active site x L)ltac:(lia)Body));lia.
+apply Ymj in W.
pose proof((proj1(List.forallb_forall _ _))YgRY f W)as Quiet.
destruct(YcD _ _ _ _ _ _ _ _(proj1 Mx)Quiet En Body Flow)as(v& ->).
pose proof(YeU _ _ _ _ _ _ _ _ _ At Here En)as Enter.
pose proof(Ya6 _ _ _ _ _ _ _ _ Enter Run Body)as Bound.
exact(Write site f args x body ls rt v z W L Here Px En Body ltac:(lia)).
- destruct r;exact Good||contradiction.
Qed.
End Qbkn.
Module Qbko.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbkf Qbkh QbXf Qb6 QbZ0 QY Qd2 QZ Qap QfQ Qbk QN.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Section Headers.
Context(s:S)(ev l hp bs tx msg fence first:word 64).
Lemma YgvI x y rec:YH ev ->Yj s ev 88=panSem.Word l ->Ycu s ev rec ->Ygv8 s ev l hp bs tx msg fence first x ->
(forall p,YKB ev p ->w2n p+8<=w2n ev+240 ->YeF ev rec p ->memory y p=memory x p) ->Yb8 x y bs tx msg fence first ->Ygv8 s ev l hp bs tx msg fence first y.
Proof.
intros(_&Roof&_)Read(tab&keys&nodes&ord&cap&size&stride&Init&_&
(Lo&ON&NK&KT&TE) & (l0&data&n0&count&Read0&_&High&Gap&_) &Rec&Head&_) (Slot&Back&Post)Keep Own.
rewrite Read in Read0;injection Read0 as<-;specialize(Head l Read).
change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Kp:forall p, (w2n rec+104<=w2n p/\ w2n p+8<=w2n ev \/w2n p=w2n ev+88 \/w2n p=w2n ev+136) ->memory y p=memory x p).
{ intros p H;apply Keep;[|lia|split;[|intro E;apply(f_equal w2n)in E;lia]];intros i I E;apply(f_equal w2n)in E;cbn in I;rewrite Off in E by lia;lia. }
assert(Pub:Yj y ev 136=Yj x ev 136)by(apply Kp;rewrite Off by lia;lia).
split;[exact(eq_trans Pub Slot)|split].
2:{ refine(Ygv4 s x y ev l hp bs tx msg fence first Post _ Own).
apply(YFZ x y ev l(proj1 Post));intros p[->|(i&I& ->)];apply Kp.
- rewrite Off by lia;lia.
- assert(Bd:i<=16)by(cbn in I;intuition lia).
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
intros b len(d&k&n&o&c&S0&K&N&O&C&Rest).
rewrite Pub,Slot,Init in S0;injection S0 as<-.
assert(Copy:forall i,i<=80 ->Yj y tab i=Yj x tab i).
{ intros i Small;apply Kp;rewrite Yq by(pose proof(w2n_lt ev);lia);lia. }
rewrite Copy in K,N,O,C by lia.
apply Back;exists tab,k,n,o,c;rewrite Slot;auto 8.
Qed.
End Headers.
End Qbko.
Module Qbkp.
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
Import QDc Qbkn Qbko Qbkh Qb6 QY QT Qag QU QRo Qe5 Qcc QaJ QbD Qap QfQ QaF QaU QQ Qbk Qab QaE Qce Qao QJ QaV Qac QoF Qil Qm3 QN QGf QbEw SiteTracker Qat Qgx.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh dispatcher guestAst.
Local Abbreviation opcode:=(Yi guestFn_op_selfdestruct).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Dispatch.
Context(s:S)(ev rec l hp bs tx msg fence first:word 64).
Local Abbreviation Step:=(Ygv8 s ev l hp bs tx msg fence first).
Theorem YgvJ main(start t:S)lower:mapped start ->Ya5 s ev rec ->reached main start YA s ->eval s Yaq=Some(ValWord(n2w 255)) ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->Yj s ev 88=panSem.Word l ->Ycu s ev rec ->lower<=clock(snd(evaluate(main,start))) ->
(forall h site f args x body ls rt v z,reached main start opcode h ->Yl h=Yl s ->List.In f YMx ->lreach opcode h site x ->YN site f args ->Step x ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Step z) ->evaluate(YA,s)=(None,t) ->Step t.
Proof.
intros Map Live Site Fetch Fe Gap Lo Slot Packet Time Writers Call.
assert(Same:forall x y,Yl y=Yl x ->Step x ->Step y).
{ intros x y Eq Pre;refine(YgvI s ev l hp bs tx msg fence first x y rec Fe Slot Packet Pre _(Ya4 x y _ _ _ _ _ Eq));intros;now rewrite(f_equal(@memory 64 _)Eq:memory y=memory x). }
pose proof(path_mapped _ _ _ _ Map Site)as M.
assert(Body:forall h y r,reached main start opcode h ->Yl h=Yl s ->evaluate(opcode,h)=(r,y) ->Yaf r ->Step y).
{ intros h y r Hit Eq Run Good.
pose proof(N.le_trans _ _ _ Time(YaO _ _ _ _ Hit))as End;rewrite Run in End.
assert(Ev:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact(proj1 Live)).
refine(YgvH h y ev Step r lower(path_mapped _ _ _ _ Map Hit)Ev Fe _ _ _ Run Good End).
- intros x z _(G&D&B&W)H Pre.
refine(YgvI s ev l hp bs tx msg fence first x z rec Fe Slot Packet Pre _ _).
+intros p I J _;exact(H p I J).
+intros owns Rt;exact(Yi0 x z bs tx msg fence first owns Rt D B(fun key _=>f_equal(fun gs=>FLOOKUP gs key)G)W).
- intros site f args x p ls rt v z Name At Here Px.
exact(Writers h site f args x p ls rt v z Hit Eq Name At Here Px).
- exact(Same s h Eq(Ygv9 s ev l hp bs tx msg fence first Slot)). }
set(op:=255)in Fetch.
assert(Kind:List.In op Yfb7)by(right;now left).
set(Q:=fun y:S=>Step y/\YF y ev/\
FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord rec) /\Ybh y).
set(en:=YaZ s(n2w op)).
pose proof(YiN main start s t _(proj1 M)Site Fetch Call)as Dispatch.
assert(Pcl:forall x y,Yl y=Yl x ->Q x ->Q y).
{ intros x y SF(W&St).
split;[exact(Same x y SF W)|].
unfold YF,Ybh in*;now rewrite(f_equal(@globals 64 _)SF:globals y=globals x). }
assert(Post:forall h y r,reached main start(Yi(YuI op))h ->Yl h=Yl s ->evaluate(Yi(YuI op),h)=(r,y) ->Yaf r ->Q y).
{ intros h y r Visit Eq Eval Good.
split;[exact(Body h y r Visit Eq Eval Good)|].
destruct Live as(Ev&Cur& (w&W) &_).
pose proof(f_equal(@globals 64 _)Eq:globals h=globals s)as G.
assert(Code:code h=Yh)by(rewrite(f_equal(@code 64 _)Eq:code h=code s);exact(proj1 M)).
unfold YF in*.
assert(Keep:forall(key:mlstring)allow,List.forallb(entry_ok key allow)(functions guestAst)=true ->keeps_key key allow(Yi(YuI op))=true ->FLOOKUP(globals y)key=FLOOKUP(globals h)key).
{ intros key allow Table Ok;exact(Yar _ _ Table(Yi(YuI op),h)Code Ok r y Eval). }
split;[rewrite(Keep _ _(proj1 active_writer_table)ltac:(reflexivity));cbn[snd];rewrite G;exact Ev|].
split;[rewrite(Keep _ _(proj2 active_writer_table)ltac:(reflexivity));cbn[snd];rewrite G;exact Cur|].
exists w;rewrite(Keep _ _ empty_key_call_graph ltac:(reflexivity));cbn[snd];rewrite G;exact W. }
assert(Act:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->Q z).
{ intros z r Run Good.
assert(Hop:Ya en(strlit "op")(n2w op)).
{ unfold Ya,en,YaZ;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(YzH main start en z op _ _ ret(YUp op Kind) (YUo op Kind)(proj1 M)Hop Dispatch Run)as(h&y&val&Visit&Eq&Eval&Fin).
exact(Pcl y z Fin(Post h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YzG main start en z op _ _ exn(YUp op Kind) (YUo op Kind)(proj1 M)Hop Dispatch Run)as(h&y&Visit&Eq&Eval&Fin).
exact(Pcl y z Fin(Post h y _ Visit Eq Eval eq_refl)).
}
destruct(YaL YI YA s)as(k&W).
destruct(Yha s t _ k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- destruct(Act z _ Run Logic.I)as(Wz&Ez&_);exact(Same z(set_locals(locals s)z)eq_refl Wz).
- destruct(Act z _ Run eq_refl)as(Qz&Ez&Cz&Bz).
pose proof(YQ _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhz caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&last&v&_&Arg&Exec&Fin).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(YtI entry last ev rec err v Mz Bz Ez Fe Cz Lo Gap Arg Exec)as(Keys&Words).
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom&_&Be&_).
apply(Same last t Fin).
refine(YgvI s ev l hp bs tx msg fence first z last rec Fe Slot Packet Qz _ _).
+destruct(YnS entry last ev rec err v[strlit "ev"]ltac:(vm_compute;reflexivity)Mz Bz Ez Cz Fe Gap Arg Exec)as(_&Foot).
intros p _ _ Hand;exact(Foot p Hand).
+intros owns Rt;refine(Yi0 z last bs tx msg fence first owns Rt Dom Be Keys _).
intros p H0;apply Words;lia.
Qed.
End Dispatch.
End Qbkp.
Module Qbkq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qjt Qbkj Qbkk Qbkb Qbkd Qbkm Qbkp Qbkh Qb83 Q6P Qbhf Q8Y Qyq Qty Qar QT Qfa Qan QaJ Qaj Qwo QaD QQ QbO Qbk Qab Qai QJ Qaa QN QG.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Section Loss.
Context(s t:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Theorem YgvK input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys YA s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->YrE msg tx s ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YfB s bs pl rows n bo arr tx log buf address msg fence first lo ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->forall root stack ev rec tail l aa ak,Ycd s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak s ->eval s Yaq=Some(ValWord(n2w 255)) ->evaluate(YA,s)=(None,t) ->YeA bs tx msg fence first s ->
~YfB t bs pl rows n bo arr tx log buf address msg fence first lo ->False.
Proof.
intros D start main Root Site U P Time Floor Orders Before After Old Layout
root stack ev rec tail l aa ak B Fetch Call Saved Bad.
pose proof(proj1(proj1 Old))as Res.
pose proof Saved as(Loc&Marks&_).
pose proof B as(_&_& ((Ev&_) &L) &_).
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(Yfw input ctxt s0 k s bs tx D(Yn _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(Ygpz input ctxt s0 k main sys s t start address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first aa ak lower
D Root U P Ms Site Fetch B(Loc ev Ev)Order Floor Time Layout Orders Marks(Res ev Ev)Call)as(Pres&Et&Ct&SavedCells).
pose proof(Yguy s bs pl rows n bo arr tx log buf address msg fence first lo kb
input ctxt s0 k sys t lower root stack ev rec tail l aa ak D Root Site U P Time Floor Before After Orders Marks Old Layout
B(Loc ev Ev)Order Fetch Call)as Keep.
apply Bad;refine(Ygv1 s t bs pl rows n bo arr tx log buf address msg fence first lo kb start ev hp Layout Old Ev Et Hp ltac:(lia)Pres _ Keep).
destruct(YaN _ _ _(proj1 B))as((Fr&Gap&_) &_).
pose proof(proj1(proj1(proj2 B)))as(St& (Packet&_) &_&Slot).
refine(YgvA s ev l hp bs tx msg fence first t Slot _).
refine(YgvJ s ev rec l hp bs tx msg fence first main sys t lower
Ms(proj1 St)Site Fetch Fr Gap(YcE s ev rec St)Slot Packet Time _ Call).
intros h site f args x body ls rt v z Hit Eq Name At Here Pre En Run Bound.
destruct(Y7y start s bs pl rows n bo arr tx log buf address msg fence first lo kb
Layout(proj1(proj2(proj2(proj2 B))))Orders Marks)as(Init&Journal).
change(List.In f(List.map strlit["warm_address";"is_account_alive";"get_account";"move_ether"] ++
[strlit "emit_transfer_log";strlit "htab_set"]))%list in Name.
apply in_app_or in Name as[Prefix|[<-|[<-|[]]]].
- exact(YgvG input ctxt s0 k main sys hp s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak lower
D Root U P Ms Site Fetch B(Loc ev Ev)Floor Order Time Init Journal h site f args x body ls rt v z Hit Eq Prefix At Here En Run Bound Pre).
- exact(YgvE input ctxt s0 k address lo kb hp sys s h site args x body ls rt v z root stack ev rec tail l
bs pl rows n bo arr tx log buf msg fence first aa ak lower D Layout Old Root U P Before After Ms Site Fetch B(Loc ev Ev)Order Floor Time
Init Journal Hit Eq At Here En Run Bound Hp).
- exact(YgvD input ctxt s0 k address lo kb hp sys s h site args x body ls rt v z root stack ev rec tail l
bs pl rows n bo arr tx log buf msg fence first aa ak lower D Orders Marks Layout Old Root U P Before After Ms Site Fetch B(Loc ev Ev)Order Floor Time
Init Journal Hit Eq At Here En Run Bound Hp).
Qed.
End Loss.
End Qbkq.
Module Qbkr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbjI QbbS QHs Q0m Q6P Qbfb QbfL Q8Y QbY7 Qyq QTl QbEZ Qkd Qes QaJ FrameIterationWork QbD QaF QaD QYH QaN QQ QbO Qab QJ Qac QeN QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Section Loss.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
 
Lemma YgvL(s d h t y:S)second r start kb root stack parent cont tail l:Ygje bs pl rows n bo arr tx log buf address msg fence first lo s ->reached YU s YA d ->Yl d=Yl s ->reached YA d(creation_body second)h ->Yl h=Yl s ->mapped h ->evaluate(creation_body second,h)=(r,t) ->
((exists val,r=Some(panSem.Return val) /\Yl y=Yl t) \/
(exists exn z u,r=Some(Exception(strlit "EvmErr")exn) /\Yl z=Yl t/\
FLOOKUP(locals z)(strlit "err")=Some exn/\evaluate(Yv0,z)=(None,u) /\Yl y=Yl u)) ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->nested_frames root stack((parent,cont)::tail) ->xinv parent cont tail l s ->Ycr s bs tx msg fence first((parent,cont)::tail) ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfB s bs pl rows n bo arr tx log buf address msg fence first lo ->
~YfB y bs pl rows n bo arr tx log buf address msg fence first lo ->YgkT bs pl rows n bo arr tx log buf address msg fence first lo s h t second r.
Proof.
intros Prepare Local Frame Via EntryH M Call End Before After Nest X Chain Layout Old Lost.
assert(Fail:forall pre ex,r=Some(Exception(strlit "EvmErr")ex) ->Yl t=Yl pre ->Ygjd bs pl rows n bo arr tx log buf address msg fence first lo s h pre second ->False).
{ intros pre ex R Back(ev&rec&_&_&Stack&_&_&_&Ok&_).
pose proof(proj1(proj1 Stack))as Act.
pose proof(proj1(proj1(proj1 X)))as Parent.
unfold YF in Act,Parent;rewrite Parent in Act;injection Act as<-.
destruct End as[(v&V&_)|(exn&z&u&_&Ez&Err&Catch&Ey)];[congruence|].
assert(Mp:mapped pre)by(change(mapped(Yl pre));rewrite<-Back;exact(YQ _ _ _ _ Call M)).
apply Lost.
exact(YgT0 s pre parent bs pl rows n bo arr tx log buf address msg fence first lo
start y root stack cont tail l kb Before After Nest X Chain Layout Old(Ygsb s pre y z u parent bs pl rows n bo arr tx log buf address msg fence first lo exn
Before After Mp(eq_trans Ez Back)Err Catch Ey)Ok). }
assert(Result:(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)).
{ destruct End as[(v&Eq&_)|(ex&z&q&Eq&_)];[left;now exists v|right;now exists ex]. }
destruct(YPv h t second r M Result Call)as[(ex&Early)|(pre&u&ls&rt&mid&Exec&Data&Path&Entry&Site&Out)].
{ destruct Result as[(v&V)|(e&E)].
- subst r.
assert(Cut:prefix_target Yjk[] (creation_body second)=Some(YCd second))by(destruct second;[exact create2_cut|exact YfZr]).
destruct(YgK _ _ _ _ Cut _ _ _ _ _(reached_root _ h)Call)as(u&last&Path&_).
destruct(Yz0 _ _ _ _ _ Path)as(z&Z&_).
change(evaluate(creation_prefix second,h)=(None,z))in Z;congruence.
- exfalso;exact(Fail t e E eq_refl(Prepare d second h t _ Local Frame Via EntryH Early eq_refl)). }
pose proof(Prepare d second h pre _ Local Frame Via EntryH Exec Logic.I)as Setup.
set(en:=set_locals ls(dec_clock u))in*.
destruct(Yz0 _ _ _ _ _ Path)as(z&E&Eq).
change(evaluate(creation_prefix second,h)=(None,z))in E;rewrite Exec in E;injection E as<-.
change(Yl pre=Yl en)in Eq.
pose proof Setup as(ev&rec&Fr&_&_& ((Ev&_&Emp&_) &_) &_&_&_&Good&_&_&
(tail0&root0&stack0&_&_&hp&_&_&Room&Cap&_) &_).
pose proof(path_mapped _ _ _ _ M Site)as Me.
pose proof(Ynu bs tx msg fence first pre en(eq_sym Eq)Good)as Le.
assert(A:YF en ev)by(unfold YF;rewrite<-(f_equal globals Eq:globals pre=globals en);exact Ev).
assert(B:Ybh en)by(unfold Ybh;rewrite<-(f_equal globals Eq:globals pre=globals en);exact Emp).
enough(exists o,evaluate(YbF,en)=(o,mid) /\
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\
(forall ex,o=Some(Exception(strlit "EvmErr")ex) ->Yl t=Yl mid))as(o&Body&Flow&Throw).
{ destruct(YgZn en mid o Me Flow Body)as[(Back&ex&Failed)|Run].
- exfalso;refine(Fail pre ex _(eq_trans(Throw ex Failed)(eq_trans Back(eq_sym Eq)))Setup).
destruct Out as[(e&E0&Run0&_)|(v&w&Run0&_)];congruence.
- exists pre,u,ls,rt,mid,o.
refine(conj Exec(conj Eq(conj Path(conj Entry(conj Site(conj Out(conj Setup(conj Body(conj Flow _))))))))).
intros other Act;assert(other=ev)by(unfold YF in Act,Ev;rewrite Ev in Act;now injection Act).
subst other;exact(YgkS en mid ev msg bs tx fence first o Me Fr A B(proj1 Le ev A)ltac:(lia)Flow Run). }
destruct Out as[(ex& -> &Body&Back)|(v&w&Body&_)].
- exists(Some(Exception(strlit "EvmErr")ex));split;[exact Body|split;[right;now exists ex|auto]].
- exists(Some(panSem.Return v));split;[exact Body|split;[left;now exists v|intros;discriminate]].
Qed.
End Loss.
End Qbkr.
Module Qbks.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Q0m Qhe QQG QbeZ QbeY QbVu Qbfk Qbfn Qbfl Q8Y Qb6 QbVz Qyq Qar QY Qgw QU Qan QaJ QaD QQ Qa6 Qai QJ Qac Qah QN Qaq QdC QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Entry.
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Tables:=(fun x:S=>Ybv x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Key:=(fun(x:S)ca=>Ycb x bs tx msg fence first ca).
Theorem YgvM(y:S)input ctxt s0 k d kb h t second r lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA d ->reached YA d(creation_body second)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(YA,d))) ->w2n YG<=w2n bs ->Yl d=Yl s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yak bs tx ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->mapped h ->Ygko s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->YHF y ->
((exists val,r=Some(panSem.Return val) /\Yl y=Yl t) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->exists en ca z last o m,Ygkx bs pl rows n bo arr tx log buf msg fence first h second en ca o last t r/\
Y69 en z/\YZe en z/\Ya z(strlit "cm")m/\Ya z(strlit "kind")(n2w 2) /\
Ya z(strlit "contract_address")ca/\YiZ z(strlit "csnap"::YfI) /\
FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) /\
scratchStart<=w2n m/\w2n m+176<=dimword 64/\
(forall a,w2n m<=w2n a ->memory z a=memory en a) /\Yj z m 32=panSem.Word ca/\
reached YA d YTo z/\
Tables z/\Key z ca/\Yb8 en z bs tx msg fence first/\
(forall a,YB msg 176 a ->memory z a=memory en a) /\
Yl t=Yl last/\
(exists x,r=Some(Exception(strlit "EvmErr")x) /\Yl t=Yl z/\YeA bs tx msg fence first t).
Proof.
intros D start Site Route U P Time Floor Eq Layout SK Before After M Loss Shape End.
destruct(Ygl4 s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb h t second r lower
D Site Route U P Time Floor Eq Layout SK Before After M Loss)as(en&ca&z&last&o&m&Init&Loc&Keys&Cm&Kind&Addr&Args&Ptr&Low&High&Keep&Target&Reach&Tb&K&Preserve&Msg&Back& [Thrown|
(v&depth&w&ev&rec&sp&R&_&_&_&_&_&_&open_en&opened&child&cr&entry&final&out&
(_&_&_&_&_&_&_&_&_&_&_&_&_&_&Safe) &_)]).
- exists en,ca,z,last,o,m;repeat first[assumption|split].
- destruct End as[(val&_&Same)|(ex&E)];[|congruence].
exfalso;exact(Safe(YgNY y t(f_equal(@Yy _)Same)Shape)).
Qed.
End Entry.
End Qbks.
Module Qbkt.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qei QCV QbbW QZc Q0m QNO QbXy Qe0 Qkd QEr Qbn QQ QeF Qac QN.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YgvN(s t:S)ev:Yl t=Yl s ->YrS s t ev.
Proof.
intros E orig bs tx msg fence first rec a Fr Gap Cls Away W.
exact(conj(watch_frame orig s t _ _ _ _ _ _ _ _ E W)(YBX s t E)).
Qed.
Lemma YgvO(s t u:S)ev:YrS s t ev ->YrS t u ev ->YrS s u ev.
Proof.
intros A B orig bs tx msg fence first rec a Fr Gap Cls Away W.
destruct(A orig bs tx msg fence first rec a Fr Gap Cls Away W)as(Wt&Path).
destruct(B orig bs tx msg fence first rec a Fr Gap Cls Away Wt)as(Wu&Rest).
exact(conj Wu(refund_trans _ _ _ Path Rest)).
Qed.
Lemma YgvP(s t:S)ev stmt fuel r:Yeh(effect_function YcH fuel)stmt=true ->mapped s ->evaluate(stmt,s)=(r,t) ->YaX r ->YrS s t ev.
Proof.
intros Check M Run Flow orig bs tx msg fence first rec a Fr Gap Cls Away W.
exact(conj(watch_stack stmt orig s t ev rec fuel r bs tx msg fence first a Check M Fr Gap Cls Run Flow W)
(refund_stack _ s t ev rec fuel _ Check M Fr(proj1(proj1(proj2 W)))Run Flow)).
Qed.
Lemma YgvQ(s t:S)ev r:mapped s ->((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->evaluate(after_sender,s)=(r,t) ->YrS s t ev \/Yga0 s t r.
Proof.
intros M Flow Run.
destruct(Yga1 _ _ _ M Flow Run)as[(u&last&Eq&Rej&Exit)|Warm];[left|now right].
assert(Mu:mapped u)by(unfold mapped;rewrite(f_equal code Eq:code u=code s),
(f_equal(@memaddrs 64 _)Eq:memaddrs u=memaddrs s);exact M).
assert(Check:Yeh(effect_function YcH 1)YfZy=true)by(vm_compute;reflexivity).
assert(Fl:YaX r)by(destruct Flow as[(v& ->)|(v& ->)];[exact I|reflexivity]).
exact(YgvO s u t ev(YgvN _ _ _ Eq)
(YgvO u last t ev(YgvP _ _ ev _ 1 _ Check Mu Rej Fl)
(YgvN _ _ _ Exit))).
Qed.
Lemma creation_packet_exit(u en mid t post last:S)ev r:mapped en ->YaX r ->Y1c u en mid t r ->Yl mid=Yl last ->YrS post last ev ->YrS post t ev.
Proof.
intros M Flow[(ex&_&Run&Exit)|(val&w&Run&Tail&Exit)]E A.
- exact(YgvO post last t ev A(YgvN _ _ _(eq_trans Exit E))).
- set(v:=set_var(strlit "started")val(set_locals(locals u)mid))in*.
assert(Mv:mapped v)by exact(YQ _ _ _ _ Run M).
exact(YgvO post last t ev A(YgvO last v t ev(YgvN last v ev E)
(YgvO v w t ev(YgvP _ _ ev _ 1 _ started_tail_checked Mv Tail Flow)
(YgvN _ _ _ Exit)))).
Qed.
End Qbkt.
Module Qbku.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import alignment.
Import QbbZ Qbbo Qbbp QMK QZc Qbkt QNP Q1z QNO QbXy Qar QY QU Qap Q0E QaD QQ Qab QJ Qaa QN.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
End Loss.
End Qbku.
Module Qbkv.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QaB QbW4 QbeV Qbkt QB9 QOZ QNO QbXy QY QqV QaL QaG QbU Qak QbDI QQ Qfb Qhy Qrq QN QbDM Qa5.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example collision_shape:nonce_tail true=Seq(YuF 184 "create_gas")(Seq YpL YIX).
Proof. reflexivity. Qed.
Local Example credit_safe:evm_free YeH YpL=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YgvR(s t:S)ev:evaluate(YuF 184 "create_gas",s)=(None,t) ->YrS s t ev.
Proof.
intros Run orig bs tx msg fence first rec a Fr Gap Cls Away(R&X&Apart&Old).
pose proof(proj1(proj1 X))as Ev.
pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
pose proof(proj2(Ybl _ _ _ _ Run))as Gl.
pose proof Run as E;unfold YuF in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s _)as[[[ptr]| |]|]eqn:A;try discriminate E.
destruct(eval s(Op asm.Add[Ya9(strlit "ev")184;Var Local(strlit "create_gas")]))as[v|]eqn:V;try discriminate E.
destruct(mem_stores _ _ _ _)eqn:St in E;try discriminate E.
destruct(YAq[184] (Yfs(strlit "ev")184)
(Op asm.Add[Ya9(strlit "ev")184;Var Local(strlit "create_gas")])s ev ptr v eq_refl Ev A V)as(i&scalar& [<-|[]] & -> & ->).
pose proof(proj2(proj2(YbK _ _ _ _ _ _ A V Run)))as Keep.
pose proof(Yghi s t ev rec Fr Gap X Run)as((Live&_) &_).
assert(Heap:Yln s t).
{ refine(conj Gl(conj D(conj B _)));intros q Low;apply Keep.
apply Yqj;[exact Fr|lia|lia]. }
refine(conj(conj(YVx orig s t _ _ _ _ _ Heap R)(conj Live(conj _ _)))(refund_memory s t Heap)).
- intros b c L8 L232;unfold Yj in L8,L232.
rewrite Keep in L8,L232 by(intro H;apply Yds in H;change(dimword 64)with 18446744073709551616 in*;lia).
exact(Apart b c L8 L232).
- rewrite Keep;[exact Old|apply(proj2(proj1 Cls));cbn;auto 8].
Qed.
Theorem YgvS(s t:S)ev r:mapped s ->
((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->evaluate(nonce_tail true,s)=(r,t) ->YrS s t ev.
Proof.
intros M Flow Run;rewrite collision_shape in Run.
assert(Split:exists u v,evaluate(YuF 184 "create_gas",s)=(None,u) /\
evaluate(YpL,u)=(None,v) /\evaluate(YIX,v)=(r,t)).
{ destruct Flow as[(v& ->)|(ex& ->)].
- destruct(YaD(YuF 184 "create_gas")_ _ _ _ eq_refl Run)as(u&A&Rest).
destruct(YaD YpL _ _ _ _ eq_refl Rest)as(w&B&C);exists u,w;auto.
- destruct(YFL(YuF 184 "create_gas")_ s t ex(proj1 M)eq_refl Run)as(u&A&Rest).
destruct(YFL _ _ u t ex(proj1(YQ _ _ _ _ A M))credit_safe Rest)as(w&B&C);exists u,w;auto. }
destruct Split as(u&v&A&B&C).
pose proof(YQ _ _ _ _ A M)as Mu.
refine(YgvO s u t ev(YgvR _ _ ev A)(YgvO u v t ev _ _)).
- intros orig bs tx msg fence first rec a Fr Gap Cls Away W.
exact(YgSe orig u bs tx msg fence first ev rec a Fr Gap Away u v Mu(conj W(YBX u u eq_refl))B).
- refine(YgvP v t ev _ 2 _ reject_push_effect(YQ _ _ _ _ B Mu)C _).
destruct Flow as[(val& ->)|(ex& ->)];[exact I|reflexivity].
Qed.
End Qbkv.
Module Qbkw.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbjI QCV QbdC QbbV Qhe Qbkt Q6P QHV Q1z QbbY Qee QbY7 QNO QbXy Qbbu Qyq Qar QT QU Qkd Qd2 Qb0 Qes Qan QaJ Qap QaF Q0E QaD QgB Qgv QQ Qa6 QbO Qhy Qai QJ Qac QeN Qaa Qm3 QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem YgvT input ctxt s0 k sys lower kb ev rec pre en x ls z val target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let a:=(ev+n2w 112)%w in let g:=set_locals ls(dec_clock x)in
reached QG.entry_call start main sys ->reached main sys YbF en ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yak bs tx ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->Yl pre=Yl en ->Live ev rec a pre ->YIF en x ev ->reached YbF en(Yi guestFn_get_account)g ->Ya g(strlit "addr")target ->Ycv bs tx msg fence first en target ->evaluate(Yi guestFn_get_account,g)=(Some(panSem.Return val),z) ->let post:=set_var(strlit "sender")val(set_locals(locals x)z)in
YC3 s pre ev bs pl rows n bo arr tx log buf address msg fence first lo ->forall q,Yex ev rec q ->(forall i,List.In i YjD ->q<>(ev+n2w i)%w) ->Qd2.YeF ev rec q ->cellP s ev rec q(memory s q) ->Live ev rec q post.
Proof.
intros D start main a g Sys Site U P Time Floor Order Before After Layout Fr Gap Stack E L ClearStep Visit Addr Mode Run post(Watch&_)q Cls Away Hand Cell.
assert(Frame:YIF pre x ev).
{ destruct ClearStep as(G&Dom&Byte&Words).
unfold YIF;rewrite(f_equal globals E:globals pre=globals en),(f_equal(@memaddrs 64 _)E:memaddrs pre=memaddrs en),
(f_equal(@be 64 _)E:be pre=be en),(f_equal memory E:memory pre=memory en);auto. }
destruct(YgeX s bs pl rows n bo arr tx log buf address msg fence first lo ev rec pre x Fr Gap Before After Frame L)as(Lx&Wx).
pose proof(Watch rec q Fr Gap Cls Hand Cell)as W.
destruct Frame as(G&Dom&Byte&Words).
assert(Wxq:YkD s x bs tx msg fence first ev rec q).
{ refine(proj1(YgSc s pre bs tx msg fence first ev rec q Fr Gap Away pre x G Dom Byte _(conj W(YBX pre pre eq_refl)))).
intros b Free;apply Words;intros i I;apply Free;cbn[YjD List.In]in*;tauto. }
destruct Lx as((_&Rest) &X).
assert(Cx:Live ev rec q x)by exact(conj(conj Wxq Rest)X).
pose proof(YkT s bs pl rows n bo arr tx log buf address msg fence first lo ev rec q x g
Fr Gap Cls Before After eq_refl eq_refl eq_refl Cx)as Le.
pose proof(Yn _ _ _ _ _ _ Site Visit)as Path.
refine(YkT s bs pl rows n bo arr tx log buf address msg fence first lo ev rec q z post
Fr Gap Cls Before After eq_refl eq_refl eq_refl _).
destruct Mode as[Mode|Mode].
{ assert(KeyArg:Yd6 g bs tx target).
{ destruct Mode as[Low|Hi];[|now left].
destruct Le as((_&_& (Ix&_) &_) &_).
exact(YoS g bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Low). }
exact(YgTf input ctxt s0 k sys g z val lower s ev rec q kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys Path U P Time Floor Before After Fr Gap Cls Layout Order Addr KeyArg Le Run). }
assert(Key:Ycb g bs tx msg fence first target).
{ refine(Yca en g _ _ _ _ _ _ _ Mode).
intros owns R.
refine(Yi0 en g _ _ _ _ _ _ R(proj1(proj2 ClearStep)) (proj1(proj2(proj2 ClearStep)))_ _).
- intros key _;rewrite<-(proj1 ClearStep);reflexivity.
- intros loc B;apply(proj2(proj2(proj2 ClearStep)));intros i I;apply Yqj;[exact Fr|cbn in I;lia|lia]. }
destruct(Ygb3 input ctxt s0 k sys g z val lower s ev rec q kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys Path U P Time Floor Before After Fr Gap Cls Layout Order Addr(proj1 Key) (proj2(proj2 Key))Le Run)as(_&Lz&High).
exact Lz.
Qed.
Lemma YgvU start kb root stack ev rec tail l(post t y:S) (r:option(result 64)):w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Ycr s bs tx msg fence first((ev,rec)::tail) ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfB s bs pl rows n bo arr tx log buf address msg fence first lo ->
(forall q,Yex ev rec q ->(forall i,List.In i YjD ->q<>(ev+n2w i)%w) ->YeF ev rec q ->cellP s ev rec q(memory s q) ->Live ev rec q post) ->YrS post t ev ->mapped t ->
((exists val,r=Some(panSem.Return val) /\Yl y=Yl t) \/
(exists exn z u,r=Some(Exception(strlit "EvmErr")exn) /\Yl z=Yl t/\
FLOOKUP(locals z)(strlit "err")=Some exn/\evaluate(Yv0,z)=(None,u) /\Yl y=Yl u)) ->YfB y bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros Before After N X C Layout Old LivePost Reject M End.
refine(YgT0 s s ev bs pl rows n bo arr tx log buf address msg fence first lo start y root stack rec tail l kb
Before After N X C Layout Old _ _).
2:{ split;[|split;auto].
intros a q Fr Gap Cls Hand Cell;split;[intros owns R;exists owns;auto|exact Cell]. }
intros other q Fr Gap Cls Away Hand(_&Cell).
pose proof(proj1(proj2(proj1(proj1 X))))as Cur.
pose proof(proj1(proj2(proj1(proj1 Cell))))as Cur'.
rewrite Cur in Cur';injection Cur' as<-.
destruct(LivePost q Cls Away Hand Cell)as((Watch& ((Rows&Cache) &_) &_) &_).
assert(Tail:YgSz s post ev bs pl rows n bo arr tx log buf address msg fence first lo y).
{ destruct End as[(v&_&Y)|(ex&z&u&_&Z&Err&Catch&Y)].
- intros cont a Fr0 Gap0 Cls0 Away0 _ W.
destruct(YgvO post t y ev Reject(YgvN t y ev Y)s bs tx msg fence first cont a
Fr0 Gap0 Cls0 Away0 W)as((Regions& ((Et&_) &_) &_&Eq) &Path).
refine(conj Regions(conj Eq(conj Et(conj _ _)))).
+intro L;exact(YHc post y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path).
+intros ws item key;exact(YHb post y ws item key bs pl rows n bo arr tx log builder msg fence first Path).
- exact(Ygsc s post t y ev bs pl rows n bo arr tx log buf address msg fence first lo Before After Reject(Ygsb s t y z u ev bs pl rows n bo arr tx log buf address msg fence first lo ex Before After M Z Err Catch Y)). }
destruct(Tail rec q Fr Gap Cls Away Hand Watch)as(Reg&Eq&Act&R&K).
exact(conj Reg(conj Eq(conj Act(conj(fun L H=>R L(Rows L H))(fun w i k H=>K w i k(Cache w i k H)))))).
Qed.
Definition creation_watched ev rec(post:S):Prop:=forall q,Yex ev rec q ->(forall i,List.In i YjD ->q<>(ev+n2w i)%w) ->YeF ev rec q ->cellP s ev rec q(memory s q) ->Live ev rec q post.
Definition YgvV(t:S):Prop:=forall ev rec post,Yaz s ev rec ->creation_watched ev rec post ->YrS post t ev ->False.
Lemma YgvW start kb root stack parent cont tail l(t y:S) (r:option(result 64)):w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->nested_frames root stack((parent,cont)::tail) ->xinv parent cont tail l s ->Ycr s bs tx msg fence first((parent,cont)::tail) ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfB s bs pl rows n bo arr tx log buf address msg fence first lo ->
~YfB y bs pl rows n bo arr tx log buf address msg fence first lo ->mapped t ->
((exists val,r=Some(panSem.Return val) /\Yl y=Yl t) \/
(exists exn z u,r=Some(Exception(strlit "EvmErr")exn) /\Yl z=Yl t/\
FLOOKUP(locals z)(strlit "err")=Some exn/\evaluate(Yv0,z)=(None,u) /\Yl y=Yl u)) ->YgvV t.
Proof.
intros Before After N X C Layout Old Bad M End ev rec post St Watch Refund.
pose proof(proj1 St)as(E&R&_).
pose proof(proj1(proj1 X))as(E0&R0&_).
unfold YF in E,E0;rewrite E in E0;injection E0 as<-.
rewrite R in R0;injection R0 as<-.
exact(Bad(YgvU start kb root stack ev rec tail l post t y r Before After N X C Layout Old Watch Refund M End)).
Qed.
End Loss.
End Qbkw.
Module Qbkx.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import alignment.
Import QMK Qbkw Q1z QbfL Q8Y Qbfi Qee Qyq Qar QY QT QU Qb0 Qan QZ Qap Q0E QaD QQ Qa6 Qai QJ Qac QaR QN QG Qa5.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ready:=(Ygjd bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Launch:=(YeA bs tx msg fence first).
Local Abbreviation Watch:=(creation_watched s bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma YgvX(post v:S)ev rec:YH ev ->w2n rec+104<=w2n ev ->Watch ev rec post ->Live ev rec(ev+n2w 112)%w v ->
(forall q,w2n rec<=w2n q ->memory v q=memory post q) ->Watch ev rec v.
Proof.
intros Fr Gap Old(((Reg&St&_) &Rest) &Data)Keep q Clear Away Hand Cell.
destruct(Old q Clear Away Hand Cell)as(((_&_&Apart&Eq) &_) &_).
refine(conj(conj(conj Reg(conj St(conj _ _)))Rest)Data).
- pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
intros b c L8 L232;apply(Apart b c);unfold Yj in*.
+rewrite<-Keep;[exact L8|rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia].
+rewrite<-Keep;[exact L232|rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia].
- rewrite Keep;[exact Eq|exact(proj1(proj2(proj2 Clear)))].
Qed.
Lemma creation_watch_gas(post v:S)ev rec:YH ev ->w2n rec+104<=w2n ev ->Watch ev rec post ->Live ev rec(ev+n2w 112)%w v ->gas_step post v ev ->Watch ev rec v.
Proof.
intros Fr Gap Old(((Reg&St&_) &Rest) &Data) (_&_&_&Keep)q Clear Away Hand Cell.
destruct(Old q Clear Away Hand Cell)as(((_&_&Apart&Eq) &_) &_).
refine(conj(conj(conj Reg(conj St(conj _ _)))Rest)Data).
- intros b c L8 L232;apply(Apart b c);unfold Yj in*;rewrite<-Keep;try assumption;intros i I E;apply Qa5.Yds in E;change(dimword 64)with 18446744073709551616 in*;cbn in I;lia.
- rewrite Keep;[exact Eq|intros i I;apply Away;cbn[YjD List.In]in*;tauto].
Qed.
Theorem YgvY input ctxt s0 k sys lower kb ev rec(x t:S)rv addr ca:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let a:=(ev+n2w 112)%w in let nonce:=Yi guestFn_increment_nonce in
reached QG.entry_call start main sys ->reached main sys nonce x ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yak bs tx ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->mapped x ->Ya x(strlit "addr")addr ->Ycv bs tx msg fence first x addr ->Watch ev rec x ->Live ev rec a x ->(exists owns,Y7 x bs tx msg fence first owns/\owns ca 24) ->evaluate(nonce,x)=(Some(panSem.Return rv),t) ->exists u last v,reached nonce x(Yi guestFn_modify_state_commit)u/\Ya u(strlit "addr")addr/\
Ycv bs tx msg fence first u addr/\Watch ev rec u/\Live ev rec a u/\(exists owns,Y7 u bs tx msg fence first owns/\owns ca 24) /\
(forall q,w2n rec<=w2n q ->memory u q=memory x q) /\
evaluate(Yi guestFn_modify_state_commit,u)=(Some(panSem.Return v),last) /\Yl t=Yl last.
Proof.
intros D start main a nonce Sys Site U P Time Floor Order Before After Layout Fr Gap Stack M Arg Mode Old L Own Run.
destruct(Ygkh s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec x t rv addr ca
D Sys Site U P Time Floor Order Before After Layout Fr Gap Stack M Arg Mode L Own Run)as(u&last&v&Reach&A&Key&Lu&Held&High&Commit&Exit).
exists u,last,v.
refine(conj Reach(conj A(conj Key(conj _(conj Lu(conj Held(conj High(conj Commit Exit)))))))).
exact(YgvX x u ev rec Fr Gap Old Lu High).
Qed.
End Loss.
End Qbkx.
Module Qbky.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjh Qbe QkL Q3h QCV QbcO QHV Q1z QbbY QRi QbfI QbfU Qee QIy Qbbu QPD QTS Qyq Qar Qx7 QY QT QU Qkh Qan QZ Qap QbEa Qbp QaF Qf1 Qaj QaD QgB Qgv Qk3 QQ Qa6 QSw Qab Qai Qao QJ QaV Qac Qah Qaa QN QkC QG Qam Qau Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Slot.
Context(off:N)(Small:off<=232).
Theorem YgvZ input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=Ye9 o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in
reached QG.entry_call start main sys ->reached main sys(Yi guestFn_get_account)en ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YH ev ->w2n rec+104<=w2n ev ->Yex ev rec a ->storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yak bs tx ->Ya en(strlit "addr")target ->Yd6 en bs tx target ->C en ->evaluate(Yi guestFn_get_account,en)=(Some(panSem.Return ret),z) ->record_words en z rec/\Yj z ev off=Yj en ev off.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Order Addr Mode(((Reg&Cell) & ((Rows&Cache) &aa&ak&Linked) & (Ix&Ord&Links) &Saved) &Bf&Ga)Run.
pose proof(YaO _ _ _ _ Visit)as End;rewrite Run in End;cbn[snd]in End.
assert(T:lower<=clock z)by lia.
pose proof(Yn _ _ _ _ _ _ Sys Visit)as At.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as M.
destruct(YeX en ev rec(proj1 Cell))as(sp&Sp&Low&Cap).
pose proof(proj1 Ix)as(RM&Code&Read).
destruct(Yf5 en bs tx target Read Mode)as(Kp&Kb).
destruct(Y6T input ctxt s0 k en z ret lower ev rec bs pl rows n bo arr tx log builder msg fence first
D At U P Run T(proj1 Cell)RM Sponge target Kp Kb Addr)as(R&High).
split.
2:{ unfold Yj;apply High;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
intros i I;unfold Yj;apply High.
rewrite Yq by(pose proof(w2n_lt ev);lia);lia.
Qed.
Theorem Ygva input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=Ye9 o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in
reached QG.entry_call start main sys ->reached main sys(Yi guestFn_get_account_optional)en ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YH ev ->w2n rec+104<=w2n ev ->Yex ev rec a ->storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yak bs tx ->Ya en(strlit "addr")target ->Yd6 en bs tx target ->C en ->evaluate(Yi guestFn_get_account_optional,en)=(Some(panSem.Return ret),z) ->record_words en z rec/\Yj z ev off=Yj en ev off.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Order Addr Mode(((Reg&Cell) & ((Rows&Cache) &aa&ak&Linked) & (Ix&Ord&Links) &Saved) &Bf&Ga)Run.
pose proof(YaO _ _ _ _ Visit)as End;rewrite Run in End;cbn[snd]in End.
assert(T:lower<=clock z)by lia.
pose proof(Yn _ _ _ _ _ _ Sys Visit)as At.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as M.
destruct(YeX en ev rec(proj1 Cell))as(sp&Sp&Low&Cap).
pose proof(proj1 Ix)as(RM&Code&Read).
destruct(Yf5 en bs tx target Read Mode)as(Kp&Kb).
assert(High:forall q,w2n rec<=w2n q ->memory z q=memory en q).
{ intros q Hq;exact(YfaB input ctxt s0 k en z target ret q sp lower bs pl rows n bo arr tx log builder msg fence first
D At RM Kp Addr Sp ltac:(lia)ltac:(lia)U P Run T). }
split.
2:{ unfold Yj;apply High;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
intros i I;unfold Yj;apply High.
rewrite Yq by(pose proof(w2n_lt ev);lia);lia.
Qed.
Theorem Ygvb input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=Ye9 o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in
reached QG.entry_call start main sys ->reached main sys(Yi guestFn_is_account_alive)en ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YH ev ->w2n rec+104<=w2n ev ->Yex ev rec a ->storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yak bs tx ->Ya en(strlit "addr")target ->(w2n Yz<=w2n target/\w2n target+20<=dimword 64) ->C en ->evaluate(Yi guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->record_words en z rec/\Yj z ev off=Yj en ev off.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Order Addr Mode Live Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
assert(Move:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->C x ->C y)by(intros x y;exact(YkT o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x y Fr Fit Clear Before After)).
rewrite evaluate_eqn in Run;cbn[Yi body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as<-.
assert(Fn:FLOOKUP Yh(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yi guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Enter with QJ.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached main sys(Yi guestFn_get_account_optional)x)by(eapply reached_child;[exact Visit|cbn[Yi body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yi guestFn_get_account_optional)in Run end.
destruct(evaluate(Yi guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_&&_)%bool in Run;[|discriminate Run].
pose proof(Ygva input ctxt s0 k sys x y _ lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys At U P Time Sponge Before After Fr Fit Clear Layout Order eq_refl(or_introl Mode) (Move en x eq_refl eq_refl eq_refl Live)B)as(Mid&Len).
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YQ _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(Ydq _(YbV 12)_ Check u last _(proj1 My)Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom&_&Byte&_).
split.
2:{ transitivity(Yj y ev off);[exact(f_equal(fun m=>m(ev+n2w off)%w)(f_equal fst Data))|exact Len]. }
intros i I;unfold Yj.
transitivity(memory y(rec+n2w i)%w);[exact(f_equal(fun m=>m(rec+n2w i)%w)(f_equal fst Data))|exact(Mid i I)].
Qed.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem Ygvc input ctxt s0 k sys h op ev rec a lower kb:let f0:=YaA op in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yi f0)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yak bs tx ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
(op=241 \/op=242) ->mapped h ->YF h ev ->Yl h=Yl s ->Y8 s ->YjS s bs pl rows n bo arr tx log builder msg fence first ev ->Yj4 bs pl rows n bo arr tx log buf msg fence first s ->YcB bs tx msg fence first s ev ->YH ev ->w2n rec+104<=w2n ev ->Yex ev rec a ->cellP s ev rec a(memory s a) ->forall site f args x p ls rt val z,(f=strlit "get_account" \/f=strlit "is_account_alive") ->YN site f args ->reached(before_mark Yb0(Yi f0))h site x ->Live ev rec a x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->
(f=strlit "get_account" ->sender_site site=true) ->Live ev rec a z/\record_words x z rec/\Yj z ev off=Yj x ev off.
Proof.
intros f0 D start main Sys Handler U P Time Floor Order Before After Layout Op Mh Ev E Ga Root Tables Loc Fr Gap Clear Cell
site f args x p ls rt val z Names Here At LiveX Enter Run Sender.
destruct Names as[->| ->].
- destruct(Ygk6 bs tx msg fence first op h x ev site args p ls rt Op Mh Fr Ev At(Sender eq_refl)Here Enter(YZQ s h x ev bs pl rows n bo arr tx log buf msg fence first Fr E Tables Loc(proj2(proj2(proj2(proj1 LiveX)))) (proj1(proj1(proj1 LiveX)))))as(target&Addr&Mode).
set(en:=set_locals ls(dec_clock x))in*.
destruct(YgQ Yb0 _ _ _ _ _ _ _ _ Handler At Here)as(site' &Visit&There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yi guestFn_get_account)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YN]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(YkT s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x en
Fr Gap Clear Before After eq_refl eq_refl eq_refl LiveX)as Le.
destruct Mode as[Mode|(Al&_&owns&R&Own)].
2:{ destruct(Ygb3 input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr Al(ex_intro _ owns(conj(Yhg x en bs tx msg fence first owns eq_refl R)Own))Le Run)as(_&New&High).
split;[exact New|].
destruct Fr as(_&Roof&_);change(w2n ev+280<=2965299200)in Roof.
split.
- intros i I;apply High;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- apply High;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(KeyArg:Yd6 en bs tx target).
{
destruct Mode as[Low|Hi];[|now left].
destruct Le as((_&_& (Ix&_) &_) &_).
exact(YoS en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Low).
}
split.
+exact(YgTf input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Run).
+exact(YgvZ input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Run).
- assert(Addr:Ya(set_locals ls(dec_clock x))(strlit "addr")(ev+n2w 240)%w).
{ exact(YWz op h ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr(YJT bs pl rows n bo arr tx log buf msg fence first s h ev rec E Ga(proj1 Cell)Root)site x args p ls rt At Here Enter). }
set(en:=set_locals ls(dec_clock x))in*.
destruct(YgQ Yb0 _ _ _ _ _ _ _ _ Handler At Here)as(site' &Visit&There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yh(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yi guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yi guestFn_is_account_alive)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YN]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(YkT s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x en
Fr Gap Clear Before After eq_refl eq_refl eq_refl LiveX)as Le.
assert(KeyArg:w2n Yz<=w2n(ev+n2w 240)%w/\w2n(ev+n2w 240)%w+20<=dimword 64).
{
destruct Fr as(Lo&Hi&_);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yz)with scratchStart;change(dimword 64)with 18446744073709551616;lia.
}
split.
+exact(paid_alive input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo(ev+n2w 240)%w
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Run).
+exact(Ygvb input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo(ev+n2w 240)%w
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Run).
Qed.
End Loss.
End Slot.
End Qbky.
Module Qbkz.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCV QbdC QMK QbbV Qhe QbbE QHV Q1z QbbY Qee Qbbu Qbky Qyq Qar QY QT QU Qkd Qb0 Qan QZ Qap QaD QgB Qa6 Qhy Qai QJ Qac Qaa Qm3 QN QG Qa5.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem Ygvd input ctxt s0 k sys lower kb ev rec pre en x ls z val target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let a:=(ev+n2w 112)%w in let g:=set_locals ls(dec_clock x)in
reached QG.entry_call start main sys ->reached main sys YbF en ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yak bs tx ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->Yl pre=Yl en ->Live ev rec a pre ->YIF en x ev ->reached YbF en(Yi guestFn_get_account)g ->Ya g(strlit "addr")target ->Ycv bs tx msg fence first en target ->evaluate(Yi guestFn_get_account,g)=(Some(panSem.Return val),z) ->let post:=set_var(strlit "sender")val(set_locals(locals x)z)in
forall i,i=16 \/i=232 ->Yj post ev i=Yj pre ev i.
Proof.
intros D start main a g Sys Site U P Time Floor Order Before After Layout Fr Gap Stack E L ClearStep Visit Addr Mode Run post.
destruct(Ykg s ev rec 112 Fr Gap Stack eq_refl)as(K&Hand&Unt&Lev&Cell).
assert(Clear:Yex ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa5.Yds in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
assert(Frame:YIF pre x ev).
{ destruct ClearStep as(G&Dom&Byte&Words).
unfold YIF;rewrite(f_equal globals E:globals pre=globals en),(f_equal(@memaddrs 64 _)E:memaddrs pre=memaddrs en),
(f_equal(@be 64 _)E:be pre=be en),(f_equal memory E:memory pre=memory en);auto. }
destruct(YgeX s bs pl rows n bo arr tx log buf address msg fence first lo ev rec pre x Fr Gap Before After Frame L)as(Lx&Wx).
pose proof(YkT s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x g
Fr Gap Clear Before After eq_refl eq_refl eq_refl Lx)as Le.
intros i J;unfold Yj;transitivity(memory x(ev+n2w i)%w).
2:{ apply(proj2(proj2(proj2 Frame)));intros j Small Eq.
apply Qa5.Yds in Eq;change(dimword 64)with 18446744073709551616 in*;cbn in Small;lia. }
change(Yj z ev i=Yj g ev i).
destruct Mode as[Mode|Mode].
{
assert(KeyArg:Yd6 g bs tx target).
{ destruct Mode as[Low|Hi];[|now left].
destruct Le as((_&_& (Ix&_) &_) &_).
exact(YoS g bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Low). }
pose proof(Yn _ _ _ _ _ _ Site Visit)as Path.
exact(proj2(YgvZ i ltac:(lia)input ctxt s0 k sys g z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Run)). }
assert(Key:Ycb g bs tx msg fence first target).
{ refine(Yca en g _ _ _ _ _ _ _ Mode).
intros owns R.
refine(Yi0 en g _ _ _ _ _ _ R(proj1(proj2 ClearStep)) (proj1(proj2(proj2 ClearStep)))_ _).
- intros key _;rewrite<-(proj1 ClearStep);reflexivity.
- intros q B;apply(proj2(proj2(proj2 ClearStep)));intros j I;apply Yqj;[exact Fr|cbn in I;lia|lia]. }
pose proof(Yn _ _ _ _ _ _ Site Visit)as Path.
destruct(Ygb3 input ctxt s0 k sys g z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr(proj1 Key) (proj2(proj2 Key))Le Run)as(_&Lz&High).
apply High;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma Ygve(post v t:S)ev(rec:word 64):YH ev ->w2n rec+104<=w2n ev ->
(forall q,w2n rec<=w2n q ->memory v q=memory post q) ->gas_step v t ev ->
(forall q,w2n rec<=w2n q<w2n ev ->memory t q=memory post q) /\(forall i,(i=168 \/i=176) \/i=88 \/i=216 \/i=16 \/i=232 ->Yj t ev i=Yj post ev i).
Proof.
intros(_&End&_)Gap High(_&_&_&Keep).
change(w2n ev+280<=2965299200)in End.
assert(Top:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
split.
- intros q I;rewrite Keep.
+apply High;lia.
+intros j J Eq;subst q;cbn in J;rewrite Yq in I by lia;lia.
- intros i I;unfold Yj;rewrite Keep.
+apply High;rewrite Yq by lia;lia.
+intros j J Eq;apply Qa5.Yds in Eq;cbn in J;change(dimword 64)with 18446744073709551616 in*;lia.
Qed.
End Loss.
End Qbkz.
Module Qbl0.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import alignment.
Import QbeQ QCV QbbZ Qbbo Qbbp QMK QZc QbZc Qbkw Qbkt Qbkx Qbbv Qbc3 Qbbw QNP QbbE QB9 Q1z QbbY Qee QNO QbXy Qbc7 Qyq QbcA Qar QY QT QU Qkd Qb0 Qan Qap Q0E QaD QQ Qa6 QSw Qab Qai QJ Qac Qah Qaa QaR QN QG Qa5 Qbkz.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Watched:=(creation_watched s bs pl rows n bo arr tx log buf address msg fence first lo).
Definition Ygvf(post last:S)ev rec ca o:Prop:=exists v final,reached after_sender post YGc v/\Ya v(strlit "contract_address")ca/\
Live ev rec(ev+n2w 112)%w v/\
Watched ev rec v/\
(forall q,w2n rec<=w2n q<w2n ev ->memory v q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 \/i=16 \/i=232 ->Yj v ev i=Yj post ev i) /\
(exists owns,Y7 v bs tx msg fence first owns/\owns ca 24) /\
evaluate(YGc,v)=(o,final) /\Yl last=Yl final.
Theorem Ygvg post last ev rec ca o:mapped post ->YH ev ->w2n rec+104<=w2n ev ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->Watched ev rec post ->Ygac s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o ->
(exists v,Live ev rec(ev+n2w 112)%w v/\(forall q,w2n rec<=w2n q<w2n ev ->memory v q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yj v ev i=Yj post ev i) /\reached after_sender post YTd v/\
(forall q,w2n rec<=w2n q ->memory v q=memory post q) /\YrS v last ev) \/Ygvf post last ev rec ca o.
Proof.
intros M Fr Gap Before After F Old(v&final&At&Key&L&High& (owns&R&Own) &Run&Exit).
pose proof(proj1(proj2(proj1(proj1 L))))as St.
assert(Self:gas_step v v ev)by(repeat split;intros;reflexivity).
destruct(Ygar ev v v final o(path_mapped _ _ _ _ M At)(proj1(proj1 St))
(reached_root _ _)Self(fun _ _=>eq_refl)F Run)as[(G&D&B&W)|(u&stop&Site&Move&Loc&Tail&End)].
- left;exists v.
destruct(YQP post v v ev rec Fr Gap High Self)as(Rec&Fields).
refine(conj L(conj Rec(conj Fields(conj At(conj High _))))).
refine(YgvO v final last ev _(YgvN _ _ _ Exit)).
intros orig b t m f i cont a Frame Space Cls Away Watch.
refine(YgSc orig v b t m f i ev cont a Frame Space Away v final G D B _(conj Watch(YBX v v eq_refl))).
intros x Free;apply W;intros j J;apply Free;cbn[YjD List.In]in*;tauto.
- right;exists u,stop.
destruct(Ygaf s bs pl rows n bo arr tx log buf address msg fence first lo ev rec v u Fr Gap Before After Move L)as(Lu&_&Hold).
destruct(Ygve post v u ev rec Fr Gap High Move)as(Rec&Fields).
refine(conj(Yn _ _ _ _ _ _ At Site)(conj _(conj Lu(conj _(conj Rec(conj Fields(conj _(conj Tail(eq_trans Exit End))))))))).
+unfold Ya;rewrite Loc by(left;reflexivity);exact Key.
+exact(creation_watch_gas s bs pl rows n bo arr tx log buf address msg fence first lo v u ev rec Fr Gap(YgvX s bs pl rows n bo arr tx log buf address msg fence first lo post v ev rec Fr Gap Old L High)Lu Move).
+exists owns;exact(conj(Hold owns R)Own).
Qed.
Definition Ygvh(post last:S)ev rec ca o:Prop:=exists x exit z v final,reached after_sender post deploy_checks x/\Ya x(strlit "addr")ca/\
Live ev rec(ev+n2w 112)%w x/\
Watched ev rec x/\
(forall q,w2n rec<=w2n q<w2n ev ->memory x q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 \/i=16 \/i=232 ->Yj x ev i=Yj post ev i) /\
(exists owns,Y7 x bs tx msg fence first owns/\owns ca 24) /\
evaluate(deploy_checks,x)=(Some(panSem.Return v),exit) /\
Yl z=Yl exit/\reached after_sender post gc_t2 z/\
Ya z(strlit "contract_address")ca/\FLOOKUP(locals z)(strlit "deployable")=Some v/\
evaluate(gc_t2,z)=(o,final) /\Yl last=Yl final.
Theorem Ygvi input ctxt s0 k sys lower kb post last ev rec ca o:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys after_sender post ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yak bs tx ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->mapped post ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->aligned 3 ca ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->Ygvf post last ev rec ca o ->Ygvh post last ev rec ca o.
Proof.
intros D start main Sys Site U P Time Floor Order Before After Layout M Fr Gap St Al Flow(w&fin&At&Key&L&Watch&Rec&Fields& (owns&R&Own) &Run&Exit).
destruct(Ygb6 w fin o ca(path_mapped _ _ _ _ M At)Key Flow Run)as(ls&z&val&final&Visit&Addr&Read&Tail&Arg&Eval&End).
set(en:=set_locals ls(dec_clock w)).
set(v:=set_var(strlit "deployable")val(set_locals(locals w)z)).
destruct(Ykg s ev rec 112 Fr Gap St eq_refl)as(K&_&Unt&Lev&_).
assert(Cls:Yex ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qa5.Yds in E;change(dimword 64)with 18446744073709551616 in*;lia. }
pose proof(YkT s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ w en
Fr Gap Cls Before After eq_refl eq_refl eq_refl L)as Le.
destruct(Ygb4 input ctxt s0 k sys en z val lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo ca
D Sys(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ At Visit))U P Time Floor Before After Fr Gap Cls Layout Order Addr Al(ex_intro _ owns(conj(Yhg w en bs tx msg fence first owns eq_refl R)Own))Le Read)as(x&exit&SiteX&KeyX&Held&Lx&Keep&Rest&Done).
assert(Self:gas_step x x ev)by(repeat split;intros;reflexivity).
destruct(Ygve w x x ev rec Fr Gap Keep Self)as(Rx&Fx).
exists x,exit,v,val,final.
refine(conj _(conj KeyX(conj Lx(conj(YgvX s bs pl rows n bo arr tx log buf address msg fence first lo w x ev rec Fr Gap Watch Lx Keep)(conj _(conj _(conj Held(conj Rest(conj Done(conj _(conj Arg(conj _(conj Eval(eq_trans Exit End)))))))))))))).
- exact(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Visit SiteX)).
- intros i I;exact(eq_trans(Rx i I)(Rec i I)).
- intros i I;exact(eq_trans(Fx i I)(Fields i I)).
- exact(Yn _ _ _ _ _ _ At Tail).
- unfold v;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Definition Ygvj(post last:S)ev rec ca o:Prop:=exists z v final,reached after_sender post gc_t2 z/\Ya z(strlit "contract_address")ca/\
FLOOKUP(locals z)(strlit "deployable")=Some v/\
Live ev rec(ev+n2w 112)%w z/\
Watched ev rec z/\
(forall q,w2n rec<=w2n q<w2n ev ->memory z q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 \/i=16 \/i=232 ->Yj z ev i=Yj post ev i) /\
(exists owns,Y7 z bs tx msg fence first owns/\owns ca 24) /\
evaluate(gc_t2,z)=(o,final) /\Yl last=Yl final.
Theorem Ygvk input ctxt s0 k sys lower kb post last ev rec ca o:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys after_sender post ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->mapped post ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->aligned 3 ca ->Ygvh post last ev rec ca o ->Ygvj post last ev rec ca o.
Proof.
intros D start main Sys Site U P Time Floor Before After Layout M Fr Gap St Al(x&exit&z&v&final&At&Key&L&Watch&Rec&Fields& (owns&R&Own) &Run&Ez&To&LocalKey&Val&Tail&End).
destruct(Ykg s ev rec 112 Fr Gap St eq_refl)as(K&_&Unt&Lev&_).
assert(Cls:Yex ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qa5.Yds in E;change(dimword 64)with 18446744073709551616 in*;lia. }
set(C:=Live ev rec(ev+n2w 112)%w).
set(Hold:=fun u:S=>Y7 u bs tx msg fence first owns).
set(Ok:=fun u:S=>C u/\Hold u/\forall q,w2n rec<=w2n q ->memory u q=memory x q).
assert(Move:forall a b:S,Yl b=Yl a ->Ok a ->Ok b).
{ intros a b E(I&H&Keep).
refine(conj(YkT s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ a b Fr Gap Cls Before After(f_equal(@Yy HostMemory.HostMemory)E)(f_equal(@memaddrs 64 HostMemory.HostMemory)E)(f_equal(@be 64 HostMemory.HostMemory)E)I)
(conj(Yhg a b _ _ _ _ _ _ E H)_)).
intros q Q;exact(eq_trans(f_equal(fun st:S=>memory st q)E)(Keep q Q)). }
assert(Initial:Ok x)by exact(conj L(conj R(fun _ _=>eq_refl))).
pose proof(path_mapped _ _ _ _ M At)as Mx.
assert(Result:Ok exit).
{ destruct(Ygbe _ _ _ _ _ _(reached_root _ _) (proj1 Mx)Key Run)as[Same|(m&y&a&b&r&q&Mark&Em&Km&Write&Root&Ea&Read&Eb)].
- exact(Move x exit Same Initial).
- destruct(Move x m Em Initial)as(Lm&Rm&High).
pose proof Lm as((_&_& ((Ix&_) &_) &_) &_).
destruct(YUH m bs tx msg fence first ca(ex_intro _ owns(conj Rm Own))Al(proj2(proj2 Ix)))as(_&Kb).
destruct(deploy_mark m y r s ev rec _ bs pl rows n bo arr tx log buf address msg fence first lo ca(path_mapped _ _ _ _ Mx Mark)Before After Fr Gap Cls Km Kb Lm Write)as(Res&Hy&Ly).
assert(Oy:Ok y)by exact(conj Ly(conj(Res owns Rm)(fun c Q=>eq_trans(Hy c Q)(High c Q)))).
destruct(Move y a Ea Oy)as(La&Ra&Ha).
destruct(root_paid input ctxt s0 k sys a b q lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo
D Sys(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ At Root))U P Time Floor Before After Fr Gap Cls Layout La Read)as(Held&Hb&Lb).
exact(Move b exit Eb(conj Lb(conj(Held owns Ra)(fun c Q=>eq_trans(Hb c Q)(Ha c Q))))). }
destruct(Move exit z Ez Result)as(Lz&Rz&Keep).
assert(Self:gas_step z z ev)by(repeat split;intros;reflexivity).
destruct(Ygve x z z ev rec Fr Gap Keep Self)as(Rx&Fx).
exists z,v,final;refine(conj To(conj LocalKey(conj Val(conj Lz(conj(YgvX s bs pl rows n bo arr tx log buf address msg fence first lo x z ev rec Fr Gap Watch Lz Keep)(conj _(conj _(conj(ex_intro _ owns(conj Rz Own))(conj Tail End))))))))).
- intros i I;exact(eq_trans(Rx i I)(Rec i I)).
- intros i I;exact(eq_trans(Fx i I)(Fields i I)).
Qed.
Definition Ygvl(post last:S)ev rec ca o:Prop:=exists hit en fin rv after stop addr,reached after_sender post(Yi guestFn_increment_nonce)en/\
Ya en(strlit "addr")addr/\Ycv bs tx msg fence first en addr/\
Live ev rec(ev+n2w 112)%w en/\
Watched ev rec en/\
(forall q,w2n rec<=w2n q<w2n ev ->memory en q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 \/i=16 \/i=232 ->Yj en ev i=Yj post ev i) /\
(exists owns,Y7 en bs tx msg fence first owns/\owns ca 24) /\
evaluate(Yi guestFn_increment_nonce,en)=(Some(panSem.Return rv),fin) /\
Yl after=Yl fin/\Ya after(strlit "contract_address")ca/\
Ya after(strlit "sender_address")addr/\
reached after_sender post(nonce_tail hit)after/\evaluate(nonce_tail hit,after)=(o,stop) /\
Yl last=Yl stop.
Theorem Ygvm(x z last:S)ls rt val addr ev rec ca o:code x=Yh ->QJ.entry_call x(strlit "get_account")sender_args(Yi guestFn_get_account)ls rt ->Ya(set_locals ls(dec_clock x))(strlit "addr")addr ->Ycv bs tx msg fence first s addr ->let post:=set_var(strlit "sender")val(set_locals(locals x)z)in
mapped post ->YH ev ->w2n rec+104<=w2n ev ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->Ygvj post last ev rec ca o ->Ygvl post last ev rec ca o.
Proof.
intros C Ent A Key post M Fr Gap Before After F(p&v&final&At&CA&Val&L&Watch&Rec&Fields& (owns&R&Own) &Run&End).
pose proof(Ygha x z p ls rt val addr C Ent A(proj1 M)At)as Sender.
pose proof(path_mapped _ _ _ _ M At)as Mp.
pose proof(proj1(proj2(proj1(proj1 L))))as St.
destruct(nonce_route p final ev o Mp(proj1(proj1 St))F Run)as(hit&u&stop&To&Step&Loc&Arm&Exit).
assert(K:Ya u(strlit "sender_address")addr)by(unfold Ya;rewrite Loc by(right;reflexivity);exact Sender).
destruct(Yghd u stop hit addr o(path_mapped _ _ _ _ Mp To)K F Arm)as(en&fin&rv&after&Site&Init&Arg&Body&Out&Names&Next&Tail).
assert(G:gas_step p en ev).
{ destruct Step as(G&D&B&W).
refine(conj(eq_trans(f_equal(@globals 64 HostMemory.HostMemory)Init)G)
(conj(eq_trans(f_equal(@memaddrs 64 HostMemory.HostMemory)Init)D)
(conj(eq_trans(f_equal(@be 64 HostMemory.HostMemory)Init)B)_))).
intros q I;exact(eq_trans(f_equal(fun st:S=>memory st q)Init)(W q I)). }
destruct(Ygaf s bs pl rows n bo arr tx log buf address msg fence first lo ev rec p en Fr Gap Before After G L)as(Le&_&Hold).
destruct(Ygve p p en ev rec Fr Gap(fun _ _=>eq_refl)G)as(Re&Fe).
pose proof(Yn _ _ _ _ _ _ At To)as Here.
exists hit,en,fin,rv,after,stop,addr.
split;[exact(Yn _ _ _ _ _ _ Here Site)|].
refine(conj Arg(conj(Ylu bs tx msg fence first s en addr(proj1(proj1(proj1 Le)))Key)(conj Le(conj(creation_watch_gas s bs pl rows n bo arr tx log buf address msg fence first lo p en ev rec Fr Gap Watch Le G)(conj _(conj _(conj(ex_intro _ owns(conj(Hold owns R)Own))
(conj Body(conj Out(conj _(conj _(conj(Yn _ _ _ _ _ _ Here Next)(conj Tail(eq_trans End Exit)))))))))))))).
- intros i I;exact(eq_trans(Re i I)(Rec i I)).
- intros i I;exact(eq_trans(Fe i I)(Fields i I)).
- unfold Ya;rewrite Names,Loc by(left;reflexivity);exact CA.
- unfold Ya;rewrite Names;exact K.
Qed.
End Loss.
End Qbl0.
