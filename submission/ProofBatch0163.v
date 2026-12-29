From Candidate Require Import ProofBatch0006 ProofBatch0000 ProofBatch0004 ProofBatch0010 ProofBatch0154 ProofBatch0014 ProofBatch0017 ProofBatch0025 ProofBatch0156 ProofBatch0157 ProofBatch0161 ProofBatch0162 ProofBatch0003 ProofBatch0155 ProofBatch0160 ProofBatch0019 ProofBatch0007 ProofBatch0041 ProofBatch0043 ProofBatch0015 ProofBatch0001 ProofBatch0034 ProofBatch0042 ProofBatch0018 ProofBatch0063 ProofBatch0035 ProofBatch0022 ProofBatch0045 ProofBatch0013 ProofBatch0020 ProofBatch0011 ProofBatch0044 ProofBatch0021 ProofBatch0120 ProofBatch0119 ProofBatch0065 ProofBatch0152 ProofBatch0153 ProofBatch0150 ProofBatch0159 ProofBatch0005 ProofBatch0026 ProofBatch0002 ProofBatch0009 ProofBatch0012 ProofBatch0023 ProofBatch0008 ProofBatch0024 ProofBatch0086 ProofBatch0096 ProofBatch0101 ProofBatch0060 ProofBatch0127 ProofBatch0128 ProofBatch0126 ProofBatch0047 ProofBatch0078 ProofBatch0088 ProofBatch0090 ProofBatch0102 ProofBatch0069 ProofBatch0046 ProofBatch0053 ProofBatch0055 ProofBatch0089 ProofBatch0087 ProofBatch0057 ProofBatch0040 ProofBatch0054 ProofBatch0036 ProofBatch0056 ProofBatch0084 ProofBatch0066 ProofBatch0037 ProofBatch0098 ProofBatch0099 ProofBatch0111 ProofBatch0125 ProofBatch0097 ProofBatch0100 ProofBatch0085 ProofBatch0122 ProofBatch0121 ProofBatch0067 ProofBatch0062 ProofBatch0039 ProofBatch0080 ProofBatch0147 ProofBatch0109 ProofBatch0064 ProofBatch0103 ProofBatch0058 ProofBatch0072 ProofBatch0059 ProofBatch0082 ProofBatch0095 ProofBatch0106 ProofBatch0075 ProofBatch0081 ProofBatch0077 ProofBatch0129 ProofBatch0123 ProofBatch0070 ProofBatch0083 ProofBatch0124 ProofBatch0093 ProofBatch0092 ProofBatch0131 ProofBatch0149 ProofBatch0138 ProofBatch0076 ProofBatch0158 ProofBatch0130 ProofBatch0114 ProofBatch0091 ProofBatch0104 ProofBatch0118 ProofBatch0134 ProofBatch0051 ProofBatch0073 ProofBatch0052 ProofBatch0028 ProofBatch0061 ProofBatch0146 ProofBatch0136 ProofBatch0144 ProofBatch0132 ProofBatch0068 ProofBatch0151 ProofBatch0148 ProofBatch0142 ProofBatch0139 ProofBatch0116 ProofBatch0135 ProofBatch0029 ProofBatch0032 ProofBatch0038.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment byte.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list rich_list.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.compiler.backend Require wordLang backend_common.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.InitE Require SourceSemantics Challenge NatE SubmissionModel Observations Parameters SourceAllocation.
From InitE.Guest Require Ast GasLimit HostMemory Basic.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
From Galette.cakeml.semantics Require ast.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Stdlib Require Relations ZArith List Lia.
From Galette.HOL.src.coretypes Require option.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.

Module QdZq.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QtG QfG Qei Qa1 QxA QsO QK8 QKP Qjm QPz QRf QdOl QdOo QdOp QdP1 QdOk QdP2 QdP4 QdL9 QdP5 QdWW.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.



Import QdZb QdZh.

Import QdZl QdWX.
Local Transparent Yi guestAst.
Lemma from_decl:YlI(strlit "bn_from_be") [(strlit "p",One);(strlit "nbytes",One);(strlit "d",One)] (Yh guestFn_bn_from_be)One.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst.
Definition decode_args(vs:list(panSem.v 64)) (_:world):Prop:=match vs with
[_;panSem.Val(Word n);_]=>w2n n<=1024|_=>False end.
Definition same_away d n w u:=forall x,(forall i,i<n ->cell d i<>x) ->wm u x=wm w x.
Definition decoded(vs:list(panSem.v 64))w(_:panSem.v 64)u:Prop:=match vs with
[_;panSem.Val(Word n);panSem.Val(Word d)]=>let m:=(w2n n+3)/4 in
YlIP u d m/\same_away d m w u/\wg u=wg w/\(0<m ->ordinaryDomain d)|_=>False end.
Definition reading_digits E d w n cnt c cap(first:bool) (l:env) (u:world)k:Prop:=
exists i,i<=cnt/\l=upd(strlit "i") (ValWord(n2w i))E/\k+c*(cnt-i)<=cap/\
YlIP u d(if first then i else n) /\same_away d n w u/\wg u=wg w/\ (0<(if first then i else n) ->ordinaryDomain d).
Lemma again_away d n w u i y:same_away d n w u ->i<n ->same_away d n w(stored u(cell d i)y).
Proof. intros K L x P;rewrite YlI6 by(apply P;exact L);exact(K x P). Qed.
Lemma extend_small w d i:i<256 ->YlIP w d i ->YlIP(stored w(cell d i)(n2w 0))d(i+1).
Proof.
intros L S j J;destruct(N.eq_dec i j)as[<-|Ne];[rewrite YlHo;reflexivity|].
rewrite Ykuu by(apply YlHp;lia);apply S;lia.
Qed.
Theorem from_spec F:@spec_ok F(strlit "bn_from_be") (tracked decode_args 160000 decoded).
Proof.
apply(body_ok F[]40 _ _ _ _ _ specs_nil from_decl eq_refl).
intros vs w kx kr Sh(Few&X&R).
destruct vs as[|[[p]|?|? ?] [|[[nb]|?|? ?] [|[[d]|?|? ?] [|? ?]]]];try discriminate Sh;clear Sh;change(w2n nb<=1024)in Few.
cbn[decoded]in R;rewrite<-(n2w_w2n nb);set(n:=w2n nb)in*;clearbody n;clear nb.
set(m:=(n+3)/4)in*;assert(M:m<=256)by(unfold m;lia).
unfold guestFn_bn_from_be;cbn[Yh body].
Ltac spend X:=try solve[apply X;unfold after in*;lia].
Ltac iterate X:=apply kept_turn;[let c:=fresh in set(c:=pcost _);vm_compute in c;subst c;spend X|reduce;split;intro G].
lwalk;spend X.
match goal with S:wordLang.word_sh ast.Lsr _ _=Some ?z|- _=>apply shr2 in S;rewrite word_add_n2w,small_word in S by(unfold wrap;lia);fold m in S;subst z end.
match goal with|- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(Yfk(reading_digits l d w m m 70 20000 true))end.
{ exists 0;split;[lia|split;[reflexivity|split;[unfold after;lia|split;[intros j J;cbn in J;lia|split;[intros x _;reflexivity|split;[reflexivity|change(0<0 ->ordinaryDomain d);lia]]]]]]. }
intros l u k(i&Le& -> &Pay&Small&Same&Globals&First);iterate X.
- apply more_up in G;[|unfold wrap;lia|unfold wrap;lia].
lwalk;spend X.
exists(i+1);split;[lia|split;[rewrite plus_one;reflexivity|split;[unfold after in*;lia|]]].
split;[apply extend_small;[lia|exact Small]|split;[apply again_away;assumption|split;[exact Globals|]]].
destruct(N.eq_dec i 0)as[->|];[|intros;apply First;lia].
intros;rewrite word_mul_n2w,N.mul_0_l,(proj1 WORD_ADD_0)in H;exact H.
- assert(i=m)by(destruct(N.eq_dec i m);[assumption|exfalso;apply YAu in G;cbn[word_cmp]in G;rewrite YqR,!small_word in G by(unfold wrap;lia);apply N.ltb_ge in G;lia]).
subst i;clear G;lwalk;spend X.
match goal with|- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(Yfk(reading_digits l d w m n 120 150000 false))end.
{ exists 0;split;[lia|split;[reflexivity|split;[unfold after in*;lia|auto]]]. }
clear k Pay;intros l u1 k(i&Li& -> &Pay&Ready&Out&Wg&Ok);iterate X.
+apply more_up in G;[|unfold wrap;lia|unfold wrap;lia].
lwalk;spend X.
apply shr2 in Sh;rewrite sub_value,?small_word in Sh by(unfold wrap;rewrite ?small_word by(unfold wrap;lia);lia);subst w0.
assert(Lt:(n-1-i)/4<m)by(unfold m;lia).
exists(i+1);split;[lia|split;[rewrite plus_one;reflexivity|split;[unfold after in*;lia|]]].
split;[apply YlIQ;[exact Lt|exact M|exact Ready|eapply digit_join;[exact(Ready _ Lt)|exact Sh0]]|split;[apply again_away;assumption|split;[exact Wg|exact Ok]]].
+lwalk;spend X;apply R;[unfold after in*;lia|auto].
Qed.
End QdZq.

Module QdZr.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QtG QfG Qei Qa1 QxA QsO QK8 QKP Qjm QPz QRf QdOl QdOo QdOp QdP1 QdOk QdP2 QdP4 QdL9 QdP5 QdWW.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.



Import Qae QxB.
Local Transparent Yi guestAst.
Lemma reserve_decl:YlI(strlit "alloc") [(strlit "n",One)] (Yh guestFn_alloc)One.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst.

Import QdZj QdZp.
Lemma YlIf p b:ordinaryDomain p ->w2n b<=4096 ->
w2n p+w2n b<=w2n(Yab p b).
Proof.
intros O B;destruct(YkPK p O)as[_ A];unfold YcP in A.
unfold Yab;rewrite w2n_align.
unfold word_add;rewrite !w2n_n2w;change(w2n(n2w 7:word 64))with 7;change(dimword 64)with 18446744073709551616.
rewrite !N.mod_small by lia;change(2^3)with 8;pose proof(N.div_mod(w2n p+(w2n b+7))8 ltac:(discriminate));pose proof(N.mod_lt(w2n p+(w2n b+7))8 ltac:(discriminate));lia.
Qed.
Definition YlIg(vs:list(panSem.v 64))w v u:Prop:=match vs with[panSem.Val(Word n)]=>exists p,
v=ValWord p/\cursor w=w2n p/\cursor u<=2952790016/\wm u=wm w/\
(cursor w<=2952790016 \/ordinaryDomain p/\ w2n n<=4096 ->w2n p+w2n n<=cursor u)
|_=>False end.
Definition YlIh:=tracked(fun _ _=>True)100 YlIg.
Lemma YlIi F:@spec_ok F(strlit "alloc")YlIh.
Proof.
intros ps body sh D s w vs kx kr M W L Sh(_&Hx&Hr)r t k E Nt K.
pose proof(Y0w F ps body sh D s w vs kx(fun _ _ k=>k<=100)M W L Sh(conj Hx(fun _ _ _ B _=>B))r t k E Nt K)as P.
destruct r as[[]|];try exact P.
destruct P as(_&_&Le).
pose proof reserve_decl as B;unfold YlI in B;rewrite B in D;injection D as<- <- <-.
destruct vs as[|[[n]|?|? ?] [|? ?]];try discriminate Sh.
assert(N0:Ya s(strlit "n")n)by(unfold Ya;rewrite L;reflexivity).
destruct(YdT s t n _(proj1 M)N0 E)as(p&P&G&Hi&V&Mem&Gt).
destruct W as[Wm Wg];rewrite Wg in P.
exists {|wm:=memory t;wg:=FLOOKUP(globals t)|};split;[apply YLY|apply Hr;[exact Le|]].
exists p;split;[exact V|].
unfold cursor;cbn[wg wm];rewrite Gt,FLOOKUP_UPDATE,P;cbn[fst snd].
split;[reflexivity|split;[exact Hi|split;[congruence|]]].
intros[C|(O&Bn)];[exact(G C)|exact(YlIf p n O Bn)].
Qed.
Lemma YlIj p u v bytes:YlIg[ValWord bytes]u(ValWord p)v ->
cursor u=w2n p/\ (cursor u<=2952790016 \/ordinaryDomain p/\ w2n bytes<=4096 ->w2n p+w2n bytes<=cursor v) /\cursor v<=2952790016/\wm v=wm u.
Proof. intros(q&E&U&C&M&B);injection E as<-;auto. Qed.
End QdZr.

Module QdZs.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QtG QfG Qei Qa1 QxA QsO QK8 QKP Qjm QPz QRf QdOl QdOo QdOp QdP1 QdOk QdP2 QdP4 QdL9 QdP5 QdWW.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QdZa QdZb.

Import QdZc.

Import QdZd QdZe QdZf QdZg QdZh.


Import QdZi QdZj QdZk QdZm QxB QdZn QdZq QdZr.
Definition copy_choice:spec:=fun vs w kx kr=>exists a,YlHw a 2952790016 vs w kx kr.
Definition mod_helpers:specs:=[(strlit "heap_mark",mark_result);(strlit "max",YlIK);
(strlit "alloc",YlIh);(strlit "bn_from_be",tracked decode_args 160000 decoded);
(strlit "digits_len",tracked word_pair 26000 counted);(strlit "be_top_bit",exponent);
(strlit "memcpy",copy_choice);(strlit "memzero",YlHq);
(strlit "bn_to_be",tracked encode_args 160000(fun _ _ _ _=>True));(strlit "heap_release",Ygo 100)].
Definition mod_specs:=List.app(YlIB 2952790016)mod_helpers.
Theorem helpers_ok F:@specs_ok F mod_specs.
Proof.
unfold mod_specs;cbn[YlIB List.app].
apply specs_cons;[|apply specs_cons].
{ exact(YlIC F 2952790016 ltac:(reflexivity) (strlit "bn_mul")YlI9 eq_refl). }
{ exact(YlIC F 2952790016 ltac:(reflexivity) (strlit "bn_mod") (YlIA 2952790016)eq_refl). }
unfold mod_helpers;repeat apply specs_cons.
- apply Yl2q.
- apply max_ok.
- apply YlIi.
- apply from_spec.
- apply QdZa.count_spec.
- apply YlIO.
- intros ps p sh D s w vs kx kr M W L Sh(a&Spec);exact(YlHx F a 2952790016 ltac:(reflexivity)ps p sh D s w vs kx kr M W L Sh Spec).
- exact(YlHr F _ 36 65 _ ltac:(discriminate)ltac:(discriminate) (YkPl F)).
- apply YlIS.
- apply YkS1.
- apply specs_nil.
Qed.
End QdZs.

Module QdZt.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QtG QfG Qei Qa1 QxA QsO QK8 QKP Qjm QPz QRf QdOl QdOo QdOp QdP1 QdOk QdP2 QdP4 QdL9 QdP5 QdWW.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QdZa QdZb.

Import QdZc.

Import QdZd QdZe QdZf QdZg QdZh.


Import QdZi QdZj QdZk QdZm QxB.

Import QdZn QdZo QdZp QdZs QdZq QdZr.
Local Transparent Yi guestAst.
Lemma mod_decl:YlI(strlit "modexp") [(strlit "bp",One);(strlit "blen",One);(strlit "ep",One);(strlit "elen",One);(strlit "mp",One);(strlit "mlen",One);(strlit "out",One)] (Yh guestFn_modexp)One.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst.
Definition YlIk(vs:list(panSem.v 64)) (_:world):Prop:=match vs with
[_;panSem.Val(Word blen);_;panSem.Val(Word elen);_;panSem.Val(Word mlen);_]=>
w2n blen<=1024/\ w2n elen<=1024/\w2n mlen<=1024|_=>False end.
Definition YlIl:N:=1530000000000.
Theorem YlIm F:@spec_ok F(strlit "modexp") (tracked YlIk YlIl(fun _ _ _ _=>True)).
Proof.
apply(body_ok F mod_specs 60 _ _ _ _ _(helpers_ok F)mod_decl eq_refl).
intros vs w kx kr Sh(Few&X&R).
change(List.map snd _)with[One;One;One;One;One;One;One]in Sh.
destruct(QdVd.next_word _ _ Sh)as(bp&vs1& -> &Sh1).
destruct(QdVd.next_word _ _ Sh1)as(blen&vs2& -> &Sh2).
destruct(QdVd.next_word _ _ Sh2)as(ep&vs3& -> &Sh3).
destruct(QdVd.next_word _ _ Sh3)as(elen&vs4& -> &Sh4).
destruct(QdVd.next_word _ _ Sh4)as(mp&vs5& -> &Sh5).
destruct(QdVd.next_word _ _ Sh5)as(mlen&vs6& -> &Sh6).
destruct(QdVd.next_word _ _ Sh6)as(out&vs7& -> &Sh7).
destruct vs7;[|discriminate Sh7];clear Sh Sh1 Sh2 Sh3 Sh4 Sh5 Sh6 Sh7.
destruct Few as(Bl&El&Ml).
unfold guestFn_modexp,mod_specs,mod_helpers,mark_result,YlIK,YlIh,YlHq,exponent,YlIl in*;cbn[Yh body List.app YlIB].
Ltac pay X R:=solve[apply X;unfold after in*;lia|apply R;[unfold after in*;lia|exact I]].
lwalk;try(pay X R).


- exact Ml.
- change(w2n w1<=512);pose proof(YlIa _ _ Ml Sh);lia.
- change(w2n mlen<=4096);lia.
- exact Bl.
- destruct(YlIa _ _ Ml Sh)as(Me&Mlim);destruct(YlIa _ _ Bl Sh0)as(Be&Blim).
destruct H9 as(E9&maxw&Eq9&Max);injection Eq9 as<-;subst w'3.
destruct H6 as(E6&j&Eq6&J&_&Nz);subst w'2.
assert(Cn:w2n w3=j)by(injection Eq6 as ->;apply small_word;unfold wrap;lia).
assert(N1:0<j)by(destruct j;[injection Eq6 as ->;vm_compute in H7;discriminate H7|lia]).
rewrite YlIb in Max by lia.
destruct H4 as(Sm&_&G&Ordinary);rewrite<-Me in Sm,Ordinary.
assert(Cur:cursor w'1=cursor w'0)by(unfold cursor;rewrite G;reflexivity).
destruct H25 as(_&Frame&_);rewrite<-Be in Frame.
apply YlIj in H2;destruct H2 as(P2&L2&B2&W2).
apply YlIj in H11;destruct H11 as(P11&L11&B11&W11).
apply YlIj in H13;destruct H13 as(P13&L13&B13&W13).
apply YlIj in H15;destruct H15 as(P15&L15&B15&W15).
apply YlIj in H17;destruct H17 as(P17&L17&B17&W17).
apply YlIj in H19;destruct H19 as(P19&L19&B19&W19).
apply YlIj in H21;destruct H21 as(P21&L21&B21&W21).
apply YlIj in H23;destruct H23 as(P23&L23&B23&W23).
rewrite !YlId in L2,L11,L19,L21 by lia.
rewrite YlIc in L13,L15,L23 by lia.
rewrite YlIc,YlIb in L17 by(rewrite ?YlIb by lia;lia).
match type of L2 with ?P ->_=>assert(Init:P)by(right;split;[apply Ordinary;lia|lia]);specialize(L2 Init)end.
match type of L11 with ?P ->_=>assert(Next:P)by(left;lia);specialize(L11 Next)end.
specialize(L13(or_introl B11)).
specialize(L15(or_introl B13)).
specialize(L17(or_introl B15)).
specialize(L19(or_introl B17)).
specialize(L21(or_introl B19)).
specialize(L23(or_introl B21)).
assert(A:arranged w12 w11 w10 w9 w8 w7 w6 w5 w4 w3 w2 w1)by(unfold arranged;repeat split;lia).
set(dig:=Yjc w'1 w2(w2n w3-1)).
assert(Good:0<w2n dig/\w2n dig<2^32)by(unfold dig;rewrite Cn;apply(YlIe _ _ _ _ Sm N1 J(Nz N1))).
set(addr:=cell w2(w2n w3-1)).
assert(Top:YgO w'11 addr=dig).
{ unfold YgO;rewrite Frame by(exact(YlIW _ _ _ _ _ _ _ _ _ _ _ _ A)).
rewrite W23,W21,W19,W17,W15,W13,W11;reflexivity. }
exists dig,addr;split;[exact(proj1 Good)|split;[exact(proj2 Good)|]].
apply conj;[split|].
+exact(YlIY _ _ _ _ _ _ _ _ _ _ _ _ A w6 w4 w7 _ _ ltac:(lia)Top).
+exact(YlIZ _ _ _ _ _ _ _ _ _ _ _ _ A w6 w4 w7 ltac:(lia)ltac:(lia)ltac:(lia)).
+split;intros;[apply X;unfold after,fast_price,quick_long,quick_round in*;lia|].

assert(Ns:w2n w3<=256)by lia.
assert(Rclear:QbFY.YkG addr 2952790016 w8(8*w2n w3))by exact(YlIX _ _ _ _ _ _ _ _ _ _ _ _ A).
assert(Lt:2*w2n w3<=w2n w5)by lia.
clear P2 L2 B2 W2 P11 L11 B11 W11 P13 L13 B13 W13 P15 L15 B15 W15 P17 L17 B17 W17 P19 L19 B19 W19 P21 L21 B21 W21 P23 L23 B23 W23.
unfold fast_price,quick_long,quick_round in H2.
lwalk;try(pay X R).
*constructor;[apply QkL.top_all|constructor;[apply QkL.inside_of;cbn[fst snd];lia|constructor]].
*change(w2n(w3*n2w 8)%w<=4096);rewrite YlIc by lia;lia.
*exact Ml.
*exact Ml.
*exists addr;unfold YlHw;open_tracked.
-- split;[change(w2n(w3*n2w 8)%w<=4096);rewrite YlIc by lia;lia|].
change(QbFY.YkG addr 2952790016 w8(w2n(w3*n2w 8)%w));rewrite YlIc by lia;exact Rclear.
-- intros;pay X R.
-- intros;lwalk;try(pay X R).

destruct H9 as(Bits&Eq);subst w'3.
change(18446744073709551615<=w2n w13 \/w2n w13<=8191)in Bits.
assert(Steps:w2n w13<=8192).
{ destruct Bits;[|lia].
pose proof(Ymu w13)as Hi;unfold wrap in Hi.
assert(E:w13=n2w 18446744073709551615)by(rewrite<-(n2w_w2n w13);f_equal;lia).
rewrite E in H11;vm_compute in H11;discriminate. }
assert(T12:YgO w'12 addr=dig)by(unfold YgO;rewrite H15,H4;exact Top).
rewrite<-(n2w_w2n w13).
refine(YlIF w12 w11 w10 w9 w8 w7 w6 w5 w4 w3 w2 w1 w0 bp blen ep elen mp mlen out 2952790016 dig w'12(w2n w13)_ 46 mod_helpers _ _ _ _(proj1 Good) (proj2 Good)Ns(YlIV _ _ _ _ _ _ _ _ _ _ _ _ A)_ _ Steps _ _).
++exact(YlIY _ _ _ _ _ _ _ _ _ _ _ _ A w9(n2w 2*w3)%w w8 _ _ ltac:(rewrite YlIb by lia;lia)T12).
++exact(YlIZ _ _ _ _ _ _ _ _ _ _ _ _ A w9(n2w 2*w3)%w w8 ltac:(rewrite YlIb by lia;lia)ltac:(unfold arranged in A;lia)ltac:(unfold arranged in A;lia)).
++intros;pay X R.
++intros;unfold YlID;lwalk;try(pay X R);exact Ml.
Qed.
End QdZt.

Module QdZu.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QtG QfG Qei Qa1 QxA QK8 QKP Qjm QPz QsO QbS QcV Qa5U QkL QdM5 Qpw QdMF QdMG.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work YKN YaX length_state.

Import QdMH QdVe QdZt.
Definition sizes:list rng:=[top;(0,1024);top;(0,1024);top;(0,1024);top].
Definition YlIn:row:=(strlit "modexp",(sizes,(YlIl,top))).
Lemma YlIo F:row_fine F YlIn.
Proof.
refine(Ykci F(strlit "modexp")sizes YlIl top _).
intros ps p sh D s w vs kx kr M W L Sh(A&X&R).
refine(YlIm F ps p sh D s w vs kx kr M W L Sh(conj _(conj X(fun v u k B _=>R v u k B(top_all v))))).
pose proof mod_decl as B;unfold YlI in B;cbn[fst snd]in D;rewrite B in D;injection D as<- <- <-.
unfold sizes in A.

change(List.map snd _)with[One;One;One;One;One;One;One]in Sh.
destruct(QdVe.next_word _ _ Sh)as(bp&vs1& -> &Sh1).
destruct(QdVe.next_word _ _ Sh1)as(blen&vs2& -> &Sh2).
destruct(QdVe.next_word _ _ Sh2)as(ep&vs3& -> &Sh3).
destruct(QdVe.next_word _ _ Sh3)as(elen&vs4& -> &Sh4).
destruct(QdVe.next_word _ _ Sh4)as(mp&vs5& -> &Sh5).
destruct(QdVe.next_word _ _ Sh5)as(mlen&vs6& -> &Sh6).
destruct(QdVe.next_word _ _ Sh6)as(out&vs7& -> &Sh7).
destruct vs7;[|discriminate Sh7];clear Sh Sh1 Sh2 Sh3 Sh4 Sh5 Sh6 Sh7.

destruct(next_range _ _ _ _ A)as(_&A1);destruct(next_range _ _ _ _ A1)as(B1&A2).
destruct(next_range _ _ _ _ A2)as(_&A3);destruct(next_range _ _ _ _ A3)as(E1&A4).
destruct(next_range _ _ _ _ A4)as(_&A5);destruct(next_range _ _ _ _ A5)as(M1&A6).
apply Ykco in B1,E1,M1;cbn[YlIk];lia.
Qed.
Definition YlIp:state2:=List.fold_left(take trial_text) (List.firstn 11 sharp_plan) (YKN,[YlIn]).
Lemma YlIq F:good F YlIp.
Proof.
unfold YlIp;apply(plan_good F trial_text(trial_text_ok F)).
split;[exact(@Qa5U.YarT F)|constructor;[apply YlIo|constructor]].
Qed.
End QdZu.

Module QdZv.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG QjJ QjC Qis QyL QG1 QaE Qat Qqo QN QT QQ QJ Qaj Qei Qzl QsL Qob QIA QHq QGq Qb0 Qw8 Qmx QFi QHr Quc QhA QjQ QGA QsB QG0 Qod QmV Qbi Qbe QaL Qw9 QGl QG5 QHc QaX QnU QtR Qwc Qsj Qgq QcT QHw QcV QBB Qvv QHe Qcy Qof QGm Qba Qom Qi6 QGy Qam QjN Qn0 Qqf Qja Qav Qqs Qij QeM QeO Qlh Qo8 Qoq Qfm QJm QiJ QsD QLi Qa4 QsH QjS QeA Qc9 Qc7 Qaa.

Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.

Import QLp Qgk QNb QEA QFB QMl QB5 QyV QJ Qaa.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QL5 QMr QJ0 QNz QNj QMR Qfm QkJ QFB QMZ QNn Qld QNX QL7 Qrp Qq1 QuZ QkL QaX QbS Qc2 QOp.

Import Qpb QtV QxZ QhI QQp QmM Qfp.


Import Qdh.

Import words.

Import QQW QAG QdVc QdM8 Qpw QdM5 Qa6i Qa6r QdZu QdVg.
 
Definition lean_rate:N:=3200000000000000.
Definition rows_fun:=mlstring ->list rng ->option(N*rng).
Definition least(A B:rows_fun):rows_fun:=fun f args=>match A f args,B f args with Some x,Some y=>Some(if fst x<=?fst y then x else y)|Some x,None=>Some x|None,o=>o end.
Definition holds {F} root(start:state 64 F) (T:rows_fun):Prop:=forall f args out,T f args=Some out ->YDb root start f args out.
Lemma least_holds {F} root(start:state 64 F)A B:holds root start A ->holds root start B ->holds root start(least A B).
Proof.
intros Ha Hb f args out Q;unfold least in Q;destruct(A f args)as[x|]eqn:X;destruct(B f args)as[y|]eqn:Y;try discriminate Q;
[destruct(_<=? _)|..];injection Q as<-;first[exact(Ha _ _ _ X)|exact(Hb _ _ _ Y)].
Qed.
Lemma fine_rows {F} root(start:state 64 F)T:rows_ok T F ->holds root start T.
Proof. intros H f args out Q ps body sh D s vs _;exact(H f args out Q ps body sh D s vs). Qed.
Definition no_loops:renv ->exp 64 ->prog 64 ->option N:=fun _ _ _=>None.
Lemma no_loops_hold {F} root(start:state 64 F):YJ2 root start no_loops.
Proof. intros l e q n Q;discriminate Q. Qed.
Definition base_rows:rows_fun:=known(Ydo Yie)sharp_rows.
Definition curves:rows_fun:=known YHA YJc.
Definition digits:rows_fun:=least base_rows(known(fst YlIp) (snd YlIp)).
Local Abbreviation grown T p:=(tier lean_rate T no_loops 100[]p).
Definition run_body:prog 64:=Yh guestFn_run_precompile.
Lemma grown_paid {F} root(start:state 64 F)T p n:holds root start T ->grown T p=Some n ->
forall s,reached root start p s ->mapped s ->has_heap s ->Yfx lean_rate s p n.
Proof.
intros H Q s Re M Hp;exact(YlC1 lean_rate T no_loops root start H(no_loops_hold root start)100%nat p[]n s Q Re M Hp(knows_none F s)).
Qed.
Definition body_of(o:option(list(mlstring*shape)*(prog 64*shape))):prog 64:=match o with Some(_,(p,_))=>p|None=>panLang.Skip end.
Lemma row_from {F} root(start:state 64 F)f p n:FLOOKUP Yi f=Some([],(p,One)) ->
(forall s,reached root start p s ->mapped s ->has_heap s ->Yfx lean_rate s p n) ->YdY lean_rate root start(f,([],n)).
Proof.
intros D P ps body sh D' s vs Re M Hp _ _ _.
assert(E:body=p)by exact(f_equal body_of(eq_trans(eq_sym D')D)).
clear D D';subst body;exact(P s Re M Hp).
Qed.
Lemma grown_holds {F} root(start:state 64 F)T f p n:FLOOKUP Yi f=Some([],(p,One)) ->holds root start T ->grown T p=Some n ->YdY lean_rate root start(f,([],n)).
Proof. intros D H Q;exact(row_from root start f p n D(grown_paid root start T p n H Q)). Qed.
Definition modexp_paid:N:=14854561479910.
Definition grown_names:list(mlstring*N):=[(strlit "pre_ecrecover",127);(strlit "pre_sha256",175);(strlit "pre_ripemd160",175);(strlit "pre_p256verify",127);
(strlit "pre_bls_g1_msm",4773);(strlit "pre_bls_g2_msm",4775);(strlit "pre_bls_pairing",2454);(strlit "pre_modexp",modexp_paid)].
Definition grown_rows:list Ydu:=List.map(fun a=>(fst a,([],snd a)))grown_names.
Definition pair_row:Ydu:=(strlit "pre_alt_bn128_pairing_check",([],few_wrapper_price)).
Lemma check_ecrecover:YfN(grown base_rows(Yh guestFn_pre_ecrecover))127=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_sha:YfN(grown base_rows(Yh guestFn_pre_sha256))175=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_ripemd:YfN(grown base_rows(Yh guestFn_pre_ripemd160))175=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_p256:YfN(grown base_rows(Yh guestFn_pre_p256verify))127=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_g1:YfN(grown curves(Yh guestFn_pre_bls_g1_msm))4773=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_g2:YfN(grown curves(Yh guestFn_pre_bls_g2_msm))4775=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_pairs:YfN(grown curves(Yh guestFn_pre_bls_pairing))2454=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_modexp:YfN(grown digits(Yh guestFn_pre_modexp))modexp_paid=true. Proof. vm_compute;reflexivity. Qed.
 
Definition pre_new:N:=735866798490317.


Lemma new_computed:YfN(walk lean_rate base_rows no_loops(pair_row::grown_rows)200[]run_body)pre_new=true. Proof. vm_compute;reflexivity. Qed.


Lemma pair_decl:FLOOKUP Yi(strlit "pre_alt_bn128_pairing_check")=Some([],(Yh guestFn_pre_alt_bn128_pairing_check,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma pair_floor:floor_ok(Yh guestFn_pre_alt_bn128_pairing_check)=true.
Proof. vm_compute;reflexivity. Qed.
Ltac declared:=vm_compute;reflexivity.
Lemma decl_ecrecover:FLOOKUP Yi(strlit "pre_ecrecover")=Some([],(Yh guestFn_pre_ecrecover,One)). Proof. declared. Qed.
Lemma decl_sha:FLOOKUP Yi(strlit "pre_sha256")=Some([],(Yh guestFn_pre_sha256,One)). Proof. declared. Qed.
Lemma decl_ripemd:FLOOKUP Yi(strlit "pre_ripemd160")=Some([],(Yh guestFn_pre_ripemd160,One)). Proof. declared. Qed.
Lemma decl_p256:FLOOKUP Yi(strlit "pre_p256verify")=Some([],(Yh guestFn_pre_p256verify,One)). Proof. declared. Qed.
Lemma decl_g1:FLOOKUP Yi(strlit "pre_bls_g1_msm")=Some([],(Yh guestFn_pre_bls_g1_msm,One)). Proof. declared. Qed.
Lemma decl_g2:FLOOKUP Yi(strlit "pre_bls_g2_msm")=Some([],(Yh guestFn_pre_bls_g2_msm,One)). Proof. declared. Qed.
Lemma decl_pairs:FLOOKUP Yi(strlit "pre_bls_pairing")=Some([],(Yh guestFn_pre_bls_pairing,One)). Proof. declared. Qed.
Lemma decl_modexp:FLOOKUP Yi(strlit "pre_modexp")=Some([],(Yh guestFn_pre_modexp,One)). Proof. declared. Qed.
Local Opaque tier walk base_rows curves digits.
Section Prices.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall(YbV root start)Yie.
Lemma base_hold:holds root start base_rows.
Proof. exact(Ylj root start Yie Given). Qed.
Lemma curves_hold:holds root start curves.
Proof. exact(fine_rows root start curves(known_ok F YHA YJc YUa YVO)). Qed.
Lemma digits_hold:holds root start digits.
Proof.
refine(least_holds root start _ _ base_hold(fine_rows root start _ _)).
assert(G:good F YlIp).
{ exact(YlIq F). }
exact(known_ok F _ _(proj1 G) (proj2 G)).
Qed.
Lemma grown_hold:List.Forall(YdY lean_rate root start)grown_rows.
Proof.
unfold grown_rows,grown_names;cbn[List.map fst snd].
repeat apply List.Forall_cons;[..|apply List.Forall_nil].
- exact(grown_holds root start _ _ _ _ decl_ecrecover base_hold(Ygh _ _ check_ecrecover)).
- exact(grown_holds root start _ _ _ _ decl_sha base_hold(Ygh _ _ check_sha)).
- exact(grown_holds root start _ _ _ _ decl_ripemd base_hold(Ygh _ _ check_ripemd)).
- exact(grown_holds root start _ _ _ _ decl_p256 base_hold(Ygh _ _ check_p256)).
- exact(grown_holds root start _ _ _ _ decl_g1 curves_hold(Ygh _ _ check_g1)).
- exact(grown_holds root start _ _ _ _ decl_g2 curves_hold(Ygh _ _ check_g2)).
- exact(grown_holds root start _ _ _ _ decl_pairs curves_hold(Ygh _ _ check_pairs)).
- exact(grown_holds root start _ _ _ _ decl_modexp digits_hold(Ygh _ _ check_modexp)).
Qed.
Lemma run_from R n:List.Forall(YdY lean_rate root start)R ->walk lean_rate base_rows no_loops R 200[]run_body=Some n ->Yb7 lean_rate root start run_body n.
Proof.
intros Rs Q s Re M H;refine(walk_ok lean_rate base_rows no_loops R root start base_hold(no_loops_hold root start)Rs 200 run_body[]n s Q Re M H _).
intros x a u Bad;discriminate Bad.
Qed.


 
Definition pairs_funded:Prop:=forall s,reached root start YnT s ->mapped s ->frame_values s.
Theorem run_precompile_paid:pairs_funded ->Yb7 lean_rate root start run_body pre_new.
Proof.
intro V;refine(run_from _ _(List.Forall_cons _ _ grown_hold) (Ygh _ _ new_computed)).
refine(row_from root start _ _ _ pair_decl _);intros s Re M H.
exact(YIf lean_rate s _ _ pair_floor M H(few_pairs_work root start s Re M(V s Re M))).
Qed.
End Prices.
End QdZv.

Module QdZw.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbL QTP Qvk QTX QUe QTY QTZ Qvx QJ Qa2v Qa3b Qa2u QcV QkJ Qa3d Qa3W QbW QaE Qat QQ QaN QaD Qa6A.
Import extra.
Import Qa6B QaP Qi0 QO8 Qa6C Qa3a Qa2v Qa3W Qa3b Qa2i Qa2Z Qa24 Qh6 Qa2d Qa6E QfI QcD Qhm Qa2V Qa2a QeY Qa2Y Qig Qa21 Qa6 Qa2c.
Import lemmas.
Import Qa2i Qa6U Qa6 Qvk Qa0h Qa1b Qa24 QaG Qa5n Qa6V QB7 Qa6e QQt Qa6f Qa6g Qay QZ Qdt.
Import alignment.
Import QAH Qo0 Qbc Qvl Qa6D QbS QEM QdY Qdl QtG Qa0t Qa5B Qa2j.

Import QaN QJ Qa6h Qa6i Qa6k Qak QN Qa2u.

Import Qa6o Qa6l QoD QU QT QQ Qbm Qaa Qag QcD.
Import Classical.
Import Qab.
Import Base Classical.
Import QaE Qc7 Qat Qc2 QT QN QQ QbW Qnn Qav Qc9 QbS QBr QJ QoD Qa6i Qa6k Qa6B Qbr QSH Qa6j Qa6D Qa2u QaN QcV QkJ Qvl Qa5U QUJ QAQ Qa6f Qa2j Qa5q Qbm Qa5B QU Qa5p QlX.
Import Qc0 Qap QjK Qzt QY Qak MessageFields.
Import Qa6p.
Import panSem.
Import QN QT QU Qak QY Qag QQ Qay QaN Qdt Qgw QaZ QJ Qsg QlX Qc0 Qab Qa6h Qa6i QoD Qa6q Qa6r.
Open Scope N_scope.
Local Opaque evaluate Yi.
 
Definition YlIr:=881.


Theorem YlIs {F} (s t:state 64 F)ev balance q r:
code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
eval s(Yba(strlit "ev")64)=Some(ValWord balance) ->
FLOOKUP(locals s)(strlit "qr")=Some(panSem.RStruct[ValWord q;ValWord r]) ->
Yb3u(w2n q)<dimword 64 ->w2n balance<=30002500 ->evaluate(Yb3t,s)=(None,t) ->
exists left,memory t(ev+n2w 64)%w=panSem.Word left/\w2n left+Yb3u(w2n q)=w2n balance/\w2n q<=YlIr.
Proof.
intros C Ev Gas QR Fits Cap E;destruct(YbC _ _ _ _ _ E Logic.I)as(vs&p&ls&sh&ret&mid&Args&Look&Run&_& ->).
change(match eval s Yb3s with Some v=>Some[v]|None=>None end=Some vs)in Args.
rewrite(Yb3w s q r QR)in Args;injection Args as<-.
assert(Decl:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?entry)=_=>destruct(Y2w entry mid ev balance(n2w(Yb3u(w2n q)))ret Ev eq_refl Gas Run)as(left&Cell&Eq)end.
rewrite w2n_n2w,N.mod_small in Eq by exact Fits;exists left;split;[exact Cell|split;[lia|unfold Yb3u in Eq;unfold YlIr;lia]].
Qed.
Lemma YlIt {F} (charge paid at_call:state 64 F)ev balance q rem pc ls rt:
code charge=Yi ->FLOOKUP(globals charge)(strlit "ev")=Some(ValWord ev) ->
eval charge(Yba(strlit "ev")64)=Some(ValWord balance) ->
FLOOKUP(locals charge)(strlit "qr")=Some(panSem.RStruct[ValWord q;ValWord rem]) ->
Yb3u(w2n q)<dimword 64 ->w2n balance<=30002500 ->evaluate(Yb3t,charge)=(None,paid) ->
evaluate(length_guard,paid)=(None,at_call) ->
entry_call at_call(strlit "bn254_pairing_check")Yb3y pc ls rt ->
pc=Yh guestFn_bn254_pairing_check/\Ya(set_locals ls(dec_clock at_call)) (strlit "n_pairs")q/\w2n q<=YlIr.
Proof.
intros C Ev G QR Fit Cap E Guard Entry;pose proof(Yb3z _ _ Guard);subst at_call.
destruct(YlIs _ _ _ _ _ _ C Ev G QR Fit Cap E)as(left&_&_&Bound).
assert(Loc:locals paid=locals charge)by(exact(proj1(Qa0.YxT _ _ _ _ E))).
destruct Entry as(vs&Args&Look&_).
change(Yb3y)with([panLang.Load One(Op asm.Add[Var Local(strlit "msg");Const(n2w 88)]);RField 0(Var Local(strlit "qr"))]:list(exp 64))in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval paid(panLang.Load One(Op asm.Add[Var Local(strlit "msg");Const(n2w 88)])))as[ptr|]eqn:ReadPtr in Args;[|discriminate Args].
assert(Q:eval paid(RField 0(Var Local(strlit "qr")))=Some(ValWord q))by(cbn[eval];rewrite Loc,QR;reflexivity).
rewrite Q in Args;injection Args as<-.
assert(Decl:FLOOKUP Yi(strlit "bn254_pairing_check")=Some([(strlit "pairs",One);(strlit "n_pairs",One)],(Yh guestFn_bn254_pairing_check,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(evaluate_code_invariant _ _ _ _ E),C,Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
split;[reflexivity|split;[reflexivity|exact Bound]].
Qed.
Definition YlIu {F} (s:state 64 F):=exists ev balance q rem,
code s=Yi/\ FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\
eval s(Yba(strlit "ev")64)=Some(ValWord balance) /\
FLOOKUP(locals s)(strlit "qr")=Some(panSem.RStruct[ValWord q;ValWord rem]) /\
Yb3u(w2n q)<dimword 64/\w2n balance<=30002500.

Definition YlIv {F} (s:state 64 F):=forall caller,
caller_path Yb4F YAy caller YnT s ->exists charge paid,
YlIu charge/\evaluate(Yb3t,charge)=(None,paid) /\evaluate(length_guard,paid)=(None,caller).
Definition YlIw {F} (s:state 64 F):=exists ev bal,
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\
eval s(Yba(strlit "ev")64)=Some(ValWord bal) /\w2n bal<=30002500.
Lemma YlIx {F} (s t:state 64 F):
Yy t=Yy s ->memaddrs t=memaddrs s ->
YlIw s ->YlIw t.
Proof.
intros Frame Domain(ev&bal&Ev&Read&Cap);unfold Yy in Frame;injection Frame as Mem Globals.
exists ev,bal;rewrite Globals;split;[exact Ev|split;[|exact Cap]].
unfold Yba in Read|-*;cbn[eval]in Read|-*.
rewrite(Ydx s _ _ _ Ev)in Read;rewrite(Ydx t _ ev _ ltac:(rewrite Globals;exact Ev)).
cbn[ValWord mem_load mem_load_f is_wf_shape]in Read|-*;rewrite Domain,Mem;exact Read.
Qed.
Theorem YlIy {F} (s caller:state 64 F)n:
mapped s ->Yb53 s n ->w2n n<=2^32 ->YlIw s ->
caller_path Yb4F YAy caller YnT s ->
exists charge paid,YlIu charge/\evaluate(Yb3t,charge)=(None,paid) /\
evaluate(length_guard,paid)=(None,caller).
Proof.
intros M Len Fit Balance Path.
destruct(Yb55 _ _ _(proj1 M)Len Path)as(charge&paid&Frame&Code&QR&R&Fee&Guard).
pose proof(path_mapped _ _ _ _ M R)as MC.
destruct(YlIx s charge Frame(eq_trans(proj2 MC)(eq_sym(proj2 M)))Balance)
as(ev&bal&Ev&G&Cap).
exists charge,paid;split;[|auto].
exists ev,bal,(n2w(w2n n/192)),(n2w(w2n n mod 192));repeat split;try assumption.
unfold Yb3u;rewrite w2n_n2w,N.mod_small;[apply Yb4l;exact Fit|].
pose proof(N.div_mod(w2n n)192 ltac:(discriminate));pose proof(w2n_lt n);lia.
Qed.
Definition YlIz {F} (s:state 64 F):=exists ev msg n gas,
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\
memaddrs s(ev+n2w 112)%w/\Yj s ev 112=panSem.Word msg/\
memaddrs s(msg+n2w 96)%w/\Yj s msg 96=panSem.Word n/\
memaddrs s(ev+n2w 64)%w/\Yj s ev 64=panSem.Word gas/\w2n n<=2^32/\w2n gas<=30002500.
Lemma YlJ0 {F} (s:state 64 F):mapped s ->YlIz s ->YlIv s.
Proof.
intros M(ev&msg&n&gas&Ev&DM&Msg&DN&Len&DG&Gas&Fit&Cap)caller.
apply(YlIy s caller n M).
- exists msg;split;[exact(YeI _ _ _ _ Ev DM Msg)|].
set(st:=set_var(strlit "msg")(ValWord msg)s).
change(eval st(panLang.Load One(QU.increment(strlit "msg")(n2w 96)))=Some(ValWord n)).
cbn[eval];rewrite(Ybd st(strlit "msg")msg(n2w 96)eq_refl).
cbn[ValWord mem_load mem_load_f is_wf_shape];destruct(classical_dec _);[change(Some(Val(memory s(msg+n2w 96)%w))=Some(ValWord n));unfold Yj in Len;rewrite Len;reflexivity|contradiction].
- exact Fit.
- exists ev,gas;split;[exact Ev|split;[exact(YeI _ _ _ _ Ev DG Gas)|exact Cap]].
Qed.
Definition frame_values {F} (s:state 64 F):=exists ev msg n gas,
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\Yj s ev 112=panSem.Word msg/\
Yj s msg 96=panSem.Word n/\Yj s ev 64=panSem.Word gas/\w2n n<=2^32/\w2n gas<=30002500.

Lemma frame_values_preserved {F} (s t:state 64 F):
Yy t=Yy s ->frame_values s ->frame_values t.
Proof.
intros Fm(ev&msg&n&gas&Ev&Msg&Len&Gas&Fit&Cap);unfold Yy in Fm;injection Fm as Mem Gl.
exists ev,msg,n,gas;unfold Yj in*;rewrite Mem,Gl;auto 8.
Qed.
Theorem YlJ1 {F} (s:state 64 F):mapped s ->frame_values s ->YlIv s.
Proof.
intros Map(ev&msg&n&gas&Ev&Msg&Len&Gas&Fit&Cap)caller Path.
pose proof Path as P;rewrite wrapper_reads in P.
destruct(Yb5G _ _ _ _ _ _ _ _ eq_refl P)as(v&Read).
assert(DM:memaddrs s(ev+n2w 112)%w)by exact(YWf s(Yfn(strlit "ev")112)_ v(Ydx s _ ev _ Ev)Read).
pose proof(YeI s ev 112 msg Ev DM Msg)as M.
pose proof(Y0q _ _ _ _ _ _ _ _ _ eq_refl M P)as NPath.
destruct(Yb5G _ _ _ _ _ _ _ _ eq_refl NPath)as(v' &ReadN).
set(st:=set_var(strlit "msg")(ValWord msg)s).
assert(DN:memaddrs s(msg+n2w 96)%w)by exact(YWf st(QU.increment(strlit "msg")(n2w 96))_ v' (Ybd st(strlit "msg")msg(n2w 96)eq_refl)ReadN).
assert(L:Yb53 s n).
{ exists msg;split;[exact M|];change(eval st(panLang.Load One(QU.increment(strlit "msg")(n2w 96)))=Some(ValWord n)).
cbn[eval];rewrite(Ybd st(strlit "msg")msg(n2w 96)eq_refl).
cbn[ValWord mem_load mem_load_f is_wf_shape];destruct(classical_dec _);[change(Some(Val(memory s(msg+n2w 96)%w))=Some(ValWord n));unfold Yj in Len;rewrite Len;reflexivity|contradiction]. }
destruct(Yb55 _ _ _(proj1 Map)L Path)as(charge&paid&Frame&C&QR&R&Fee&Guard).
unfold Yy in Frame;injection Frame as Mem Gl.
assert(EvC:FLOOKUP(globals charge)(strlit "ev")=Some(ValWord ev))by(rewrite Gl;exact Ev).
pose proof(Yb5F charge paid ev _ _ C EvC QR Fee)as DG.
assert(MapC:=path_mapped _ _ _ _ Map R).
refine(YlJ0 s Map _ caller Path);exists ev,msg,n,gas;repeat first[assumption|split].
rewrite(proj2 Map),<-(proj2 MapC);exact DG.
Qed.
End QdZw.

Module QdZx.
Import byte.
Import QjA QOL QOk Qiz Qag QoY QMb QDo QuE QvG QLy QhT QaV QpP QdP Qax Qbq Qbg QEh QeC QDX QPG QKq QgZ Qau QaT Qa9 QxE Qca Qbk QaU Qa8 Qbn Qc8 QdW QdG QzM Qs5 QN8 QaR Qaq Qaz Qby QmR Qk6 Qas QmE QOE QGf QPw QNc QMc QcA QcZ QiU Qgp QoQ QiT Qkg Qxm QjU QxW QQP QoA Qbp Qux Qdr.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QOM QPq QON QQ0 QI0 Qtz Qar Qda Qjt QbF QaC QbI QAU Qcd QPv QC1 QRz Qni QRA QRB QRw QRC QhH QaW.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QME Qhh Qya QQQ QBd QRy QPc QN7 QBY Qef QeE QY QT QU Qke QQG QIG QEF QQA QSh QyR Qb3 Qan QaJ QZ Qap Qbh QaF Qaj Qu4 Qm5 Qkb QQ Qab QA1 Qai QJ Qac QC7 Qaa QmS QN QkE QdF QG Qad Qbi Qae Quf QNa QOo Qbo QRO QRj Qah Qci QcR QxJ Qb6 QJk Qaf Qgu QAe Qmi QM6 Qa3 Qmp Qao Qjh QjV Qak QaK QaG Qa2 Qqy Qvu QB2 QFa Qav Qj3 QbT.

Import QyW QRW QSm QjF Qlk.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation YjW:=(Yh guestFn_frame_start).
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem.
Import Ast.
Import Qbg QT QU Qax Qdv QdG Qag Qaf Qao QJ QN Qam.

Import QHM Qa6i Qa6r Qa2j QaAK Qgw QacM Qbw Qbl Qbx QdZw.
Local Opaque evaluate Yi guestAst.
 
 
Definition blue_pair:=Yh guestFn_pre_bls_pairing.
Definition pair_mark(p:prog 64):bool:=match p with Dec x _ _ _=>bool_decide(x=strlit "msg") &&hasc(strlit "bls_pairing_exec")p|_=>false end.
Example pair_marked:pair_mark blue_pair=true.
Proof. vm_compute;reflexivity. Qed.
Definition pair_users:list funname:=Eval vm_compute in Nat.iter 24 more_users[strlit "pre_bls_pairing"].
Definition apart f:=negb(in_list pair_users f).
Example apart_closed:forallb(YaG pair_mark apart)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition pairs_ok {F}(root:prog 64)(s:state 64 F):=forall e,reached root s blue_pair e ->frame_values e.
Theorem pairs_lexical {F}(names:list funname)(root:prog 64)(s:state 64 F):code s=Yi ->
excludes_site pair_mark(fun f=>named names f||apart f)root=true ->
(forall f c x args b ls rt,named names f=true ->lreach root s c x ->YN c f args ->QJ.entry_call x f args b ls rt ->
pairs_ok b(set_locals ls(dec_clock x))) ->pairs_ok root s.
Proof.
intros C O All e At.
destruct(Yop pair_mark(named names)apart apart_closed root s _ e C O At ltac:(vm_compute;reflexivity))
as(f&c&x&args&b&ls&rt&N&L&Here&En&In).
exact(All f c x args b ls rt N L Here En e In).
Qed.
 
Local Abbreviation check_name:=(strlit "pre_bls_pairing").
Lemma leaf_never_falls {F}(s t:state 64 F)name:evaluate(Yld name,s)=(None,t) ->False.
Proof.
unfold Yld;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
destruct(evaluate(panLang.Call _ _ _,s))as[[o|]u];[discriminate|].
rewrite evaluate_eqn;cbn[evaluate_body eval];destruct(_<=? _);discriminate.
Qed.
Lemma arm_falls {F} i name(s u:state 64 F):evaluate(If(pre_guard i)(Yld name)panLang.Skip,s)=(None,u) ->u=s.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s(pre_guard i))as[[[w]|fs|nm fs]|];try discriminate.
destruct(negb _);[intro E;destruct(leaf_never_falls _ _ _ E)|rewrite evaluate_eqn;cbn[evaluate_body];congruence].
Qed.
Fixpoint last_free p(plan:pre_plan p):bool:=match plan with Last q=>negb(hasc check_name q)|Arm _ _ _ r=>last_free _ r end.
Lemma leaf_site {F} name(s x:state 64 F)c a:lreach(Yld name)s c x ->YN c check_name a ->x=s.
Proof.
intros L Here;unfold Yld in L;destruct(YeD _ _ _ _ _ L)as[(-> &_)|[In|(u&_&Bad)]];[contradiction Here| |].
- destruct(YXi _ _ _ _ In)as[(_& ->)|(b&v&Down&_)];[reflexivity|inversion Down].
- exfalso;exact(YgA _ _ _ _ _ _ Bad Here eq_refl).
Qed.
Lemma arm_site {F} p(plan:pre_plan p):last_free p plan=true ->forall(s x:state 64 F)c a,lreach p s c x ->YN c check_name a ->x=s.
Proof.
induction plan as[p|i name tail rest IH];cbn[last_free];intros Free s x c a L Here.
- apply negb_true_iff in Free;exfalso;exact(YgA _ _ _ _ _ _ L Here Free).
- unfold YaVc in L;destruct(YeD _ _ _ _ _ L)as[(-> &_)|[In|(u&Run&Tail)]];[contradiction Here| |].
+destruct(YXi _ _ _ _ In)as[(-> &_)|(b&v&Down&Later)];[contradiction Here|].
inversion Down;subst;match type of Later with context[if ?g then _ else _]=>destruct g end;[exact(leaf_site _ _ _ _ _ Later Here)|].
exfalso;exact(YgA _ _ _ _ _ _ Later Here eq_refl).
+rewrite<-(arm_falls _ _ _ _ Run);exact(IH Free _ _ _ _ Tail Here).
Qed.
Example route_free:last_free _ YaVd=true.
Proof. vm_compute;reflexivity. Qed.
 
Example wrapper_inside:match blue_pair with Dec _ _ _ q=>excludes_site pair_mark apart q|_=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Lemma wrapper_once {F}(s e:state 64 F):code s=Yi ->reached blue_pair s blue_pair e ->e=s.
Proof.
intros C R;destruct(Ya2 _ _ _ _ R)as[(_&E)|(q&u&Edge&Tail)];[first[exact E|exact(eq_sym E)]|exfalso].
pose proof wrapper_inside as In;pose proof(Yfb _ _ _ _ C Edge)as Cu.
destruct blue_pair eqn:Shape;try discriminate In.
inversion Edge;subst.
pose proof(YaT pair_mark apart apart_closed _ _ _ _ Cu In Tail)as Bad;rewrite<-Shape in Bad.
rewrite pair_marked in Bad;discriminate Bad.
Qed.
Theorem route_pairs {F}(s:state 64 F):code s=Yi ->frame_values s ->pairs_ok YNK s.
Proof.
intros C V;refine(pairs_lexical[check_name]YNK s C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En e In.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
pose proof(arm_site _ YaVd route_free _ _ _ _ L Here)as ->.
assert(b=blue_pair)as ->by(rewrite(Qci.entry_body s _ _ _ _ _ C En);reflexivity).
rewrite(wrapper_once _ _(C:code(set_locals ls(dec_clock s))=Yi)In).
exact(frame_values_preserved s _ eq_refl V).
Qed.
End QdZx.

Module QdZy.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QvA QaP QJ QYq QbS QhI QmH QkL QyJ QcV Qqt Qit QZ8 QXu Qpw QZ9 Qdl QbW QQ Qyf QmM.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.

 
Import QdLH.
Lemma less_true {F}(s:state 64 F)a b w:eval s(Cmp asm.Less a b)=Some(ValWord w) ->w<>n2w 0 ->
exists va vb,eval s a=Some(ValWord va) /\eval s b=Some(ValWord vb) /\word_lt va vb=true.
Proof.
cbn[eval];destruct(eval s a)as[[[va]| |]|];try discriminate;destruct(eval s b)as[[[vb]| |]|];try discriminate.
intros E Nz;injection E as E;exists va,vb;split;[reflexivity|split;[reflexivity|]];cbn[asm.word_cmp]in E.
destruct(word_lt va vb)eqn:Lt;[reflexivity|subst w;contradiction Nz;reflexivity].
Qed.

Definition count_quote(price:prog 64 ->option N) (l:renv) (e:exp 64)p:option N:=match e with
|Cmp asm.Less(Var Local i) (Var Local n)=>if(framed n p&& (snd(flat(range l(Var Local i)))<?half) && (snd(flat(range l(Var Local n)))<?half))then match framed_stride i p,price p with
|Some 1,Some b=>let hi:=snd(flat(range l(Var Local n)))in Some(YI(While e p)+(YI(While e p)+b)*hi)|_,_=>None end else None
|_=>None end.
Section Count.
Context {F:Type}.
Theorem count_loop i n p b hi(s:state 64 F):framed n p=true ->framed_stride i p=Some 1 ->@Ycm F YI p b ->mapped s ->hi<half ->(forall w,FLOOKUP(locals s)i=Some(ValWord w)->w2n w<half)->
(forall w,FLOOKUP(locals s)n=Some(ValWord w) ->w2n w<=hi) ->let e:=Cmp asm.Less(Var Local i) (Var Local n)in
forall r t k,evaluate(While e p,s)=(r,t) ->r<>Some TimeOut ->source_work YI(While e p)s=Some k ->k<=YI(While e p)+(YI(While e p)+b)*hi.
Proof.
intros Fx St Pay M Small Init Hi e r t k E Nt W.
set(rank:=fun st:state 64 F=>hi-Yuv w2n st i).
set(inv:=fun(st:state 64 F) (m:N)=>mapped st/\FLOOKUP(locals st)n=FLOOKUP(locals s)n/\(forall w,FLOOKUP(locals st)i=Some(ValWord w)->w2n w<half)/\m=rank st).
eapply N.le_trans with(m:=YI(While e p)+(YI(While e p)+b)*rank s);[|unfold rank;nia].
refine(Ynt YI e p inv b _(rank s)s r t _ E Nt k W);[|split;[exact M|split;[reflexivity|split;[exact Init|reflexivity]]]].
intros st m v res u(Map&Sn&Iw& ->)G Nz Fuel Run OK;split;[intros h H;exact(Pay(dec_clock st)res u h Map Run OK H)|].
destruct(less_true _ _ _ _ G Nz)as(w&upper&Wd&U&Lt).
cbn[eval]in U;rewrite Sn in U;specialize(Hi upper U).
assert(Test:word_cmp asm.Less w upper=true)by exact Lt.
rewrite(YkS9 w upper(Iw w Wd)ltac:(lia))in Test;apply N.ltb_lt in Test.
pose proof(Yary _ _ _ St(dec_clock st)w Wd)as Next;rewrite Run in Next.
assert(Rk:rank st=hi-w2n w)by(unfold rank;rewrite(Yv9 w2n st i w Wd);reflexivity);rewrite Rk.
destruct res as[res|];[destruct res;try lia;destruct Next|].
pose proof(w2n_lt upper)as Top.
assert(Up:w2n(w+n2w 1)%w=w2n w+1).
{ unfold word_add;rewrite w2n_n2w,w2n_n2w;change(1 mod dimword 64)with 1;apply N.mod_small;lia. }
exists(hi-w2n(w+n2w 1)%w);rewrite Up;split;[lia|split;[exact(YQ _ _ _ _ Run Map)|split]].
- rewrite<-Sn;exact(Ybk _ _ Fx(dec_clock st)u None Run ltac:(cbn;auto)).
- split;[intros v0 V;unfold Ya in Next;rewrite Next in V;injection V as<-;lia|].
unfold rank;rewrite(Yv9 w2n u i _ Next),Up;reflexivity.
Qed.
Theorem count_quote_sound price l e p c:(forall q k,price q=Some k ->@Ycm F YI q k) ->count_quote price l e p=Some c ->
forall(s:state 64 F)r t k,knows s l ->mapped s ->evaluate(While e p,s)=(r,t) ->r<>Some TimeOut ->source_work YI(While e p)s=Some k ->k<=c.
Proof.
intros Pay Q s r t k K M E Nt W;unfold count_quote in Q.
destruct e as[ | | | | | | | | | | |f a z| | | |];try discriminate Q;destruct f;try discriminate Q;destruct a as[ |[]i| | | | | | | | | | | | | |];try discriminate Q;destruct z as[ |[]n| | | | | | | | | | | | | |];try discriminate Q.
destruct(andb _ _)eqn:Checks;[|discriminate Q];apply andb_true_iff in Checks as[A B];apply andb_true_iff in A as[Fx I];apply N.ltb_lt in I,B;destruct(framed_stride i p)as[[|[]]|]eqn:St;try discriminate Q;destruct(price p)as[b|]eqn:P;[|discriminate Q];cbv zeta in Q;injection Q as<-.
refine(count_loop i n p b _ s Fx St(Pay p b P)M B _ _ r t k E Nt W);intros w Wd.
- exact(N.le_lt_trans _ _ _(proj2(flat_inside _ _(range_sound s l K(Var Local i)(ValWord w)Wd)))I).
-
pose proof(range_sound s l K(Var Local n) (ValWord w)Wd)as R;exact(proj2(flat_inside _ _ R)).
Qed.
End Count.

 
Definition all_loops(L:list text)m T n(l:renv)e q:option N:=lower(count_quote(fun b=>option_map rc(price(known m T) (YkbN L m T n)n b[]))l e q) (YkbN L m T n e q).
Lemma all_loops_ok F L n m T:texts_ok F L ->@Yds F(YaX m) ->List.Forall(row_fine F)T ->Ykba(all_loops L m T n)F.
Proof.
intros Ls Env All l e q c Q s r t k K M E Nt W;unfold all_loops,lower in Q.
pose proof(YkbP F L Ls n m T Env All)as Rd.
assert(Cq:forall c0,count_quote(fun b=>option_map rc(price(known m T) (YkbN L m T n)n b[]))l e q=Some c0 ->k<=c0).
{ intros c0 Q0;refine(count_quote_sound _ l e q c0 _ Q0 s r t k K M E Nt W);intros b j P s0 r0 t0 k0 M0 E0 N0 W0.
destruct(price _ _ _ b _)as[o|]eqn:B;[|discriminate P];injection P as<-.
exact(proj1(price_sound _ _ n F(known_ok F m T Env All)Rd b s0[]o M0(knows_none F s0)B r0 t0 k0 E0 N0 W0)). }
destruct(count_quote _ l e q)as[a|];destruct(YkbN L m T n e q)as[b|]eqn:R;try discriminate Q;injection Q as<-.
- apply N.min_glb;[exact(Cq a eq_refl)|exact(Rd e q b R s r t k M E Nt W)].
- exact(Cq a eq_refl).
- exact(Rd e q b R s r t k M E Nt W).
Qed.
 
Definition all_price(L:list text) (a:state2)n p l:=cost(known(fst a) (snd a)) (all_loops L(fst a) (snd a)n)n p l.
Definition take_cost(L:list text) (a:state2) (x:step):state2:=match x with
|Sink n f=>match FLOOKUP Yi(strlit f)with None=>a|Some(ps,(p,_))=>match all_price L a n p[]with None=>a
|Some o=>match YaX(fst a) (strlit f)with Some old=>if rc o<?old then(fst a|+ (strlit f,rc o),snd a)else a|None=>(fst a|+ (strlit f,rc o),snd a)end end end
|Row n f args=>match FLOOKUP Yi(strlit f)with None=>a|Some(ps,(p,_))=>match all_price L a n p(List.combine(List.map fst ps)args)with None=>a
|Some o=>if andb(distinct(List.map fst ps)) (Nat.eqb(List.length ps) (List.length args))then(fst a,(strlit f,(args,(rc o,match rr o with Some r=>r|None=>top end)))::snd a)else a end end end.
Section Sound.
Variable F:Type.
Variable L:list text.
Hypothesis Ls:texts_ok F L.
Lemma cost_good a x:good F a ->good F(take_cost L a x).
Proof.
intros[Env All];destruct x as[n f|n f args];cbn[take_cost];destruct(FLOOKUP Yi(strlit f))as[[ps[p sh]]|]eqn:D;try(split;assumption);
destruct(all_price _ _ _ _ _)as[o|]eqn:B;try(split;assumption).
- assert(P:@Yds F(YaX(fst a|+ (strlit f,rc o)))).
{ refine(YmM(fst a) (strlit f)ps p sh _ Env D _);intros s r t k M E Nt W.
exact(proj1(cost_sound(known(fst a) (snd a))_ n p s[]o(known_ok F(fst a) (snd a)Env All) (all_loops_ok F L n(fst a) (snd a)Ls Env All)M(knows_none F s)B r t k E Nt W)). }
destruct(YaX(fst a) (strlit f))as[old|];[destruct(_<?_)|];split;assumption.
- destruct(andb _ _)eqn:Ok;[|split;assumption];apply andb_true_iff in Ok as[Di Le];apply Nat.eqb_eq in Le;split;[exact Env|].
constructor;[|exact All];intros ps' body sh' D' s vs M Loc Sh V r t k E Nt W;cbn[fst snd]in D',V;rewrite D in D';injection D' as<- <- <-.
assert(Kn:knows s(List.combine(List.map fst ps)args))by(apply(knows_args F _ _ vs);[exact Di|exact V|rewrite length_map;exact Le|exact Loc]).
pose proof(cost_sound(known(fst a) (snd a))_ n p s _ o(known_ok F(fst a) (snd a)Env All) (all_loops_ok F L n(fst a) (snd a)Ls Env All)M Kn B r t k E Nt W)as[Lk Out].
cbn[fst snd];split;[exact Lk|intros v ->;destruct Out as(b& -> &Ra);exact Ra].
Qed.


End Sound.
End QdZy.

Module QdZz.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW QvA QaP QJ QYq QbS QhI QmH QkL QyJ QcV Qqt Qit QZ8 QXu Qpw QZ9.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import backend_common.
Import Ast.
Import QT Qa1b Qa1c Qa1d Qa1e Qa26 Qa1f.
Import lemmas.
Import Qa21 Qa1y Qa23 Qa26 Qa27 Qig QeY QU.
Import SourceSemantics.
Import QN Qa5G Qa5H Qa5I Qa5J QbW Qa5K Qa2s Qa21 QdY Qi0 Qyf QmM.

Open Scope N_scope.
Local Opaque evaluate Yi source_work.

Import QdMI QdOg.
Local Abbreviation B:= (4294967296%N).
Local Abbreviation W:= (18446744073709551616%N).
Definition YlJ2(n:N) (x:word 64):Prop:=w2n x<=n \/W<=w2n x+n.
Lemma YlJ3(x:word 64):YlJ2 W x.
Proof. left;apply N.lt_le_incl;exact(w2n_lt x). Qed.
Lemma YlJ4 n m x y:YlJ2 n x ->YlJ2 m y ->YlJ2(n+m) (x+y)%w.
Proof.
pose proof(w2n_lt x);pose proof(w2n_lt y);unfold YlJ2;unfold word_add;rewrite !w2n_n2w;
change(dimword 64)with W in*.
destruct(N.lt_ge_cases(w2n x+w2n y)W).
- rewrite N.mod_small by lia;lia.
- replace(w2n x+w2n y)with((w2n x+w2n y-W)+1*W)by lia.
rewrite N.mod_add by discriminate;rewrite N.mod_small by lia;lia.
Qed.
Lemma YlJ5 n m x y:YlJ2 n x ->YlJ2 m y ->YlJ2(n+m) (x-y)%w.
Proof.
pose proof(w2n_lt x);pose proof(w2n_lt y);pose proof(w2n_lt(x-y)%w);
change(dimword 64)with W in*;pose proof(YkuH x y);unfold YlJ2;lia.
Qed.
Lemma YlJ6(x:word 64):YlJ2 B(word_lsr x 32).
Proof. left;rewrite shr_hi;pose proof(word_hi x);lia. Qed.
Lemma YlJ7(x:word 64):YlJ2 B(word_asr x 32).
Proof. unfold YlJ2;rewrite YkuG;pose proof(word_hi x);destruct(_<=?_);lia. Qed.
Lemma YlJ8(x:word 64):YlJ2 B(word_and x(n2w 4294967295)).
Proof.
left;unfold word_and;change(w2n(n2w 4294967295:word 64))with(N.ones 32);
rewrite N.land_ones,w2n_n2w;change(2^32)with B;change(dimword 64)with W.
pose proof(N.mod_lt(w2n x)B ltac:(discriminate));rewrite N.mod_small by lia;lia.
Qed.
Lemma YlJ9(x:word 64):YlJ2(32*B)x ->
w2n(word_asr x 32)<33 \/W-33<=w2n(word_asr x 32).
Proof.
unfold YlJ2;rewrite YkuG;destruct(N.leb_spec 9223372036854775808(w2n x));intros.
- right;assert(W/B-32<=w2n x/B).
{ change(W/B-32)with((W-32*B)/B);apply N.div_le_mono;lia. }
change(W/B)with B in*;lia.
- left;apply N.Div0.div_lt_upper_bound;lia.
Qed.
End QdZz.

Module Qda0.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import ast.
Import QdZz.
Open Scope N_scope.
Local Abbreviation B:= (4294967296%N).
Local Abbreviation W:= (18446744073709551616%N).
Definition lens:=mlstring->N.
Definition sized {F} (s:state 64 F) (L:lens):Prop:=forall x w,FLOOKUP(locals s)x=Some(ValWord w)->YlJ2(L x)w.
Definition YlJA(b:binop) (y:exp 64)n m:N:=match b with
|Add|Sub=>n+m
|And=>match y with Const c=>if w2n c=?4294967295 then B else W|_=>W end
|_=>W end.
Definition YlJB(b:shift) (y:exp 64):N:=match b,y with
|Lsr,Const c|Asr,Const c=>if w2n c=?32 then B else W
|_,_=>W end.
Fixpoint radius(L:lens) (e:exp 64):N:=match e with
|Const w=>w2n w
|Var Local x=>L x
|Op b[x;y]=>YlJA b y(radius L x) (radius L y)
|Op Add[a;b;c]=>radius L a+(radius L b+radius L c)
|Op Add[a;b;c;d;e]=>radius L a+(radius L b+(radius L c+(radius L d+radius L e)))
|panLang.Shift b _ y=>YlJB b y
|_=>W end.
Lemma YlJC(w:word 64)n:(w2n w=?n)=true ->w=n2w n.
Proof. rewrite N.eqb_eq;intros<-;symmetry;apply n2w_w2n. Qed.
Lemma YlJD {F}(s:state 64 F)L(S:sized s L):forall e w,eval s e=Some(ValWord w)->YlJ2(radius L e)w.
Proof.
fix IH 1;intros e w;destruct e as[w0|k key| | | | | | | |b l| | |s0 e1 e2| | | ];cbn[radius];try solve[intros;apply YlJ3].
- cbn[eval];intros[= <-];left;apply N.le_refl.
- destruct k;[apply S|intros;apply YlJ3].
- destruct l as[|x[|y[|z zs]]].
1,2:destruct b;intros;apply YlJ3.
2:{ destruct zs as[|u[|v[|h hs]]];destruct b;try solve[intros;apply YlJ3].
{ cbn[eval extra.OPT_MMAP];destruct(eval s x)as[[[a]| | ]|]eqn:X;try discriminate;
destruct(eval s y)as[[[b]| | ]|]eqn:Y;try discriminate;
destruct(eval s z)as[[[c]| | ]|]eqn:Z;try discriminate.
intros E;change(Some(ValWord(a+(b+(c+n2w 0)))%w)=Some(ValWord w))in E.
rewrite(proj1 WORD_ADD_0)in E;injection E as<-.
exact(YlJ4 _ _ _ _(IH x a X)(YlJ4 _ _ _ _(IH y b Y)(IH z c Z))). }
cbn[eval extra.OPT_MMAP];destruct(eval s x)as[[[a]| | ]|]eqn:X;try discriminate;
destruct(eval s y)as[[[b]| | ]|]eqn:Y;try discriminate;
destruct(eval s z)as[[[c]| | ]|]eqn:Z;try discriminate;
destruct(eval s u)as[[[d]| | ]|]eqn:U;try discriminate;
destruct(eval s v)as[[[f]| | ]|]eqn:V;try discriminate.
intros E;change(Some(ValWord(a+(b+(c+(d+(f+n2w 0)))))%w)=Some(ValWord w))in E.
rewrite(proj1 WORD_ADD_0)in E;injection E as<-.
exact(YlJ4 _ _ _ _(IH x a X)(YlJ4 _ _ _ _(IH y b Y)(YlJ4 _ _ _ _(IH z c Z)(YlJ4 _ _ _ _(IH u d U)(IH v f V))))). }
cbn[eval extra.OPT_MMAP];destruct(eval s x)as[[[a]| | ]|]eqn:X;try discriminate;
destruct(eval s y)as[[[d]| | ]|]eqn:Y;try discriminate.
destruct b;cbn[YlJA];try solve[intros;apply YlJ3].
+intros E;change(Some(ValWord(a+(d+n2w 0))%w)=Some(ValWord w))in E.
rewrite(proj1 WORD_ADD_0)in E;injection E as<-;exact(YlJ4 _ _ _ _(IH x a X)(IH y d Y)).
+intros[= <-];exact(YlJ5 _ _ _ _(IH x a X)(IH y d Y)).
+destruct y;try solve[intros;apply YlJ3].
cbn[eval]in Y;injection Y as ->;destruct(w2n d=?4294967295)eqn:D;[|intros;apply YlJ3].
apply YlJC in D;subst d;intros[= <-];exact(YlJ8 a).
- destruct s0;destruct e2 as[w0| | | | | | | | | | | | | | | ];cbn[YlJB];try solve[intros;apply YlJ3].
all:cbn[eval];destruct(eval s e1)as[[[a]| | ]|]eqn:X;try discriminate.
all:try solve[intros;apply YlJ3];
destruct(w2n w0=?32)eqn:D;try solve[intros;apply YlJ3];
apply YlJC in D;subst w0;intros[= <-];first[exact(YlJ6 a)|exact(YlJ7 a)].
Qed.
End Qda0.

Module Qda1.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW QvA QaP QJ QYq QbS QhI QmH QkL QyJ QcV Qqt Qit QZ8 QXu Qpw QZ9.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import backend_common.
Import Ast.
Import QT Qa1b Qa1c Qa1d Qa1e Qa26 Qa1f.
Import lemmas.
Import Qa21 Qa1y Qa23 Qa26 Qa27 Qig QeY QU.
Import SourceSemantics.
Import QN Qa5G Qa5H Qa5I Qa5J QbW Qa5K Qa2s Qa21 QdY Qi0 Qyf QmM.

Open Scope N_scope.
Local Opaque evaluate Yi source_work.

Import QdMI QdZz Qda0 QpD QxH.
Local Abbreviation W64:= (18446744073709551616%N).
Definition update(L:lens)x e:lens:=let n:=radius L e in fun y=>if decide(x=y)then n else L y.
Definition unknown:lens:=fun _=>W64.
Lemma YlJE {F}(s:state 64 F)L x e v:sized s L->eval s e=Some v->sized(set_var x v s)(update L x e).
Proof.
intros S E y w;unfold update;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide(x=y))as[->|D];[intros[= ->];exact(YlJD s L S e w E)|apply S].
Qed.
Fixpoint sweep depth(L:lens)(p:prog 64):option lens:=match depth with
|O=>Some L
|S d=>match p with
|Dec x _ e q|Seq(Assign Local x e)q=>sweep d(update L x e)q
|_=>None end end.
Definition col:=strlit "col".
Definition YlJF d:=match sweep(Nat.pred(YaWd(Yh d)))unknown(Yh d)with
|Some L=>L col|None=>W64 end.
Example cols_ok:(YlJF guestFn_p256_fp_mul<=?32*4294967296)&&(YlJF guestFn_p256_fp_sqr<=?32*4294967296)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YlJG {F} c: @Yds F c ->forall depth p n L R,
prefix_price c depth p=Some n ->sweep depth L p=Some R->forall m,
(forall s:state 64 F,mapped s->sized s R->Qc9.YbL s(suffix_at depth p)m)->
forall s:state 64 F,mapped s->sized s L->Qc9.YbL s p(n+m).
Proof.
intros env depth;induction depth as[|depth IH];intros p n L R Q U m tail st M S0.
{ injection Q as<-;injection U as<-;exact(tail st M S0). }
destruct p;cbn[sweep]in U;try discriminate U;cbn[prefix_price]in Q;cbn[suffix_at]in tail.
- destruct(prefix_price c depth p)as[j|]eqn:J;[|discriminate Q];injection Q as<-.
intros r t k E ok W.
eapply N.le_trans;[apply(YqP m0 s e p st t r k(j+m));[|exact E|exact ok|exact W]|change((1+operand_steps e)+(j+m)<=(1+operand_steps e+j)+m);lia].
intros v V;exact(fun u o h=>IH p j _ _ J U m tail(set_var m0 v st)M(YlJE st L m0 e v S0 V)o u h).
- destruct(YdJ c p1)as[a|]eqn:A,(prefix_price c depth p2)as[b|]eqn:J;try discriminate Q.
change(Some(1+(a+b))=Some n)in Q;injection Q as<-.
intros r t k E good W.
rewrite Ybb in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,st))as[[z|]u]eqn:D;rewrite<-?Ybb in W;
destruct(YaN YI p1 st)as[j Y];rewrite Y in W.
+injection E as<- <-;pose proof(Ye6 c env _ _ A st _ _ _ M D good Y);injection W as<-;change(1+j<=1+(a+b)+m);lia.
+destruct(YaN YI p2 u)as[h H];rewrite H in W.
pose proof(Ye6 c env _ _ A st _ _ _ M D ltac:(discriminate)Y)as LJ.
pose proof(YQ _ _ _ _ D M)as Mu.
destruct p1;try discriminate U;match type of U with context[match ?vk with Local=>_|Global=>_ end]=>destruct vk end;try discriminate U.
rewrite evaluate_eqn in D;cbn[evaluate_body]in D;destruct(eval st e)eqn:V;try discriminate D.
destruct(is_valid_value _ _ _ _);try discriminate D;injection D as<-.
pose proof(IH p2 b _ _ J U m tail _ Mu(YlJE st L _ _ _ S0 V)_ _ _ E good H).
injection W as<-;change(1+(j+h)<=1+(a+b)+m);lia.
Qed.
End Qda1.

Module Qda2.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW QvA QaP QJ QYq QbS QhI QmH QkL QyJ QcV Qqt Qit QZ8 QXu Qpw QZ9.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import backend_common.
Import Ast.
Import QT Qa1b Qa1c Qa1d Qa1e Qa26 Qa1f.
Import lemmas.
Import Qa21 Qa1y Qa23 Qa26 Qa27 Qig QeY QU.
Import SourceSemantics.
Import QN Qa5G Qa5H Qa5I Qa5J QbW Qa5K Qa2s Qa21 QdY Qi0 Qyf QmM.

Open Scope N_scope.
Local Opaque evaluate Yi source_work.

Import QdMI QdZz Qda0 QpD QxH.
Local Abbreviation W64:= (18446744073709551616%N).
Import Qda1.
Definition low_carry(w:word 64):Prop:=w2n w<33.
Definition small_carry(w:word 64):Prop:=low_carry w \/2^64-33<=w2n w.
Section Loops.
Context {F:Type}.
Definition carry_rounds:N:=2*33+3.
Theorem corrected p1 p2 p3 rest(s:state 64 F)a b c d w:@Ycm F YI(YFS true)p1 ->@Ycm F YI(YFS false)p2 ->@Ycm F YI rest p3 ->
mapped s ->Yik s r_key[a;b;c;d] ->Ya s c_key w ->small_carry w ->
let L1:=While(YXa true) (YFS true)in let L2:=While(YXa false) (YFS false)in let q:=Seq L1(Seq L2 rest)in
forall r t k,evaluate(q,s)=(r,t) ->r<>Some TimeOut ->source_work YI q s=Some k ->
k<=2+(YI L1+(YI L1+p1)*carry_rounds)+(YI L2+(YI L2+p2)*carry_rounds)+p3.
Proof.
intros P1 P2 P3 M R C Sm L1 L2 q r t k E Nt W.
assert(First:forall r1 u j,evaluate(L1,s)=(r1,u) ->r1<>Some TimeOut ->source_work YI L1 s=Some j ->j<=YI L1+(YI L1+p1)*carry_rounds/\
(r1=None ->mapped u/\exists a' b' c' d' w',Yik u r_key[a';b';c';d'] /\Ya u c_key w' /\w2n w'<33)).
{ intros r1 u j E1 N1 W1;pose proof(Ykcw s w C)as G;destruct(N.leb_spec(2^63) (w2n w))as[Neg|Pos].
- destruct Sm as[Lo|Hi];[unfold low_carry in Lo;lia|].
assert(Dw:debt w<=33)by(unfold debt;change radix with(2^64);destruct(w2n w=?0);lia).
assert(H:held true s(1+Y4Q true w(limbs_value[a;b;c;d])))by(split;[exact M|do 5 eexists;eauto]).
assert(Rk:1+Y4Q true w(limbs_value[a;b;c;d])<=carry_rounds)by(unfold Y4Q,carry_rounds,YaQC;destruct(_<? _);lia).
split;[pose proof(Ykcv true p1 _ s r1 u j P1 H E1 N1 W1)as Q;fold L1 in Q;nia|].
intros ->;destruct(Ykcy true _ s u H E1)as(m&Le& (Mu&a' &b' &c' &d' &w' &R' &C' &Eq) &Gu);split;[exact Mu|exists a',b',c',d',w';split;[exact R'|split;[exact C'|]]].
rewrite(Ykcw u w' C')in Gu;destruct(N.leb_spec(2^63) (w2n w'))as[N'|N'];[discriminate Gu|].
subst m;unfold Y4Q,debt in Le;change radix with(2^64)in Le;unfold YaQC in Le;destruct(N.eqb_spec(w2n w')0)as[->|Nw];[lia|].
exfalso;pose proof(w2n_lt w);destruct(N.eqb_spec(w2n w)0)as[Z0|Z0];[lia|];destruct(_<? _)in Le;destruct(_<? _)in Le;lia.
- assert(E1':=E1);unfold L1 in E1',W1;rewrite evaluate_eqn in E1';cbn[evaluate_body]in E1';rewrite G in E1'.
rewrite Ybb in W1;cbn[work_layer]in W1;unfold Yao in W1;rewrite G in W1.
injection E1' as<- <-;cbn in W1;injection W1 as<-;split;[eapply N.le_trans;[|apply N.le_add_r];apply N.leb_le;reflexivity|intros _;split;[exact M|exists a,b,c,d,w;split;[exact R|split;[exact C|]]]].
destruct Sm as[Lo|Hi];[exact Lo|exfalso;lia]. }
unfold q in E,W;rewrite Ybb in W;cbn[work_layer]in W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
rewrite<-?Ybb in W;destruct(YaN YI L1 s)as[j J];rewrite J in W.
destruct(evaluate(L1,s))as[r1 u]eqn:E1.
assert(N1:r1<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(First r1 u j eq_refl N1 J)as[Lj Next];clear First.
destruct r1 as[r1|];[assert(Kj:k=1+j)by(injection W as<-;reflexivity);clear -Lj Kj;lia|].
destruct(Next eq_refl)as(Mu&a' &b' &c' &d' &w' &R' &C' &Lw);clear Next.
destruct(YaN YI(Seq L2 rest)u)as[h H2];pose proof H2 as H3;rewrite Ybb in H3;cbn[work_layer]in H3;rewrite H3 in W.
assert(Lh:h<=1+(YI L2+(YI L2+p2)*carry_rounds)+p3).
{ rewrite<-N.add_assoc;refine(QxH.YGU L2 rest(YI L2+(YI L2+p2)*carry_rounds)p3 u Mu _ P3 r t h E Nt H2);intros o v x Eo No Wo.
assert(H:held false u(1+Y4Q false w' (limbs_value[a';b';c';d'])))by(split;[exact Mu|do 5 eexists;eauto]).
assert(Rk:1+Y4Q false w' (limbs_value[a';b';c';d'])<=carry_rounds)by(unfold Y4Q,carry_rounds,YaQD;destruct(_<? _);lia).
pose proof(Ykcv false p2 _ u o v x P2 H Eo No Wo)as Q;fold L2 in Q;nia. }
assert(Kj:k=1+(j+h))by(injection W as<-;reflexivity);clear -Lj Lh Kj;lia.
Qed.
Definition loops_cost p1 p2 p3:=2+(YI(While(YXa true) (YFS true))+(YI(While(YXa true) (YFS true))+p1)*carry_rounds)
+(YI(While(YXa false) (YFS false))+(YI(While(YXa false) (YFS false))+p2)*carry_rounds)+p3.
Theorem carry_tail_price es rest p1 p2 p3:@Ycm F YI(YFS true)p1 ->@Ycm F YI(YFS false)p2 ->@Ycm F YI rest p3 ->
forall(s:state 64 F),mapped s->(forall w,FLOOKUP(locals s)col=Some(ValWord w)->YlJ2(32*4294967296)w)->Qc9.YbL s(Ykcz es rest) (Ykd0 es rest+loops_cost p1 p2 p3).
Proof.
intros P1 P2 P3 s M Cols r t k E Nt W;unfold Ykcz in E,W;set(q:=Seq(While(YXa true) (YFS true))_)in E,W.
set(A:=Assign Local c_key _)in E,W;set(D:=Dec r_key Yg9(panLang.RStruct es)q)in E,W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
rewrite Ybb in W;cbn[work_layer]in W.
destruct(evaluate(A,s))as[ra u]eqn:EA.
assert(Ka:exists x,source_work YI A s=Some x/\x=YI A)by(destruct(YaN YI A s)as[x X];exists x;split;[exact X|];rewrite Ybb in X;cbn in X;injection X as<-;reflexivity).
destruct Ka as(x&X& ->);pose proof X as X';rewrite Ybb in X'.
rewrite evaluate_eqn in EA;unfold A in EA;cbn[evaluate_body eval]in EA.
destruct(FLOOKUP(locals s) (strlit "col"))as[[[w]|?|? ?]|]eqn:Col.
1:change(wordLang.word_sh ast.Asr w(w2n(n2w 32:word 64)))with(Some(word_asr w 32))in EA;cbn in EA.
1:destruct(is_valid_value s Local c_key(ValWord(word_asr w 32)))eqn:Vc.
1:{ injection EA as<- <-;set(u:=set_var c_key(ValWord(word_asr w 32))s)in*.
assert(Mu:mapped u)by exact M.
destruct(YaN YI D u)as[d Hd];assert(Kj:k=1+(YI A+d)).
{ pose proof Hd as Hd';rewrite Ybb in Hd';rewrite X' in W;assert(Ww:YjB(YI(Seq A D)) (Yp7(Some(YI A)) (work_layer YI(source_work YI)D u))=Some k)by exact W;rewrite Hd' in Ww;injection Ww as<-;reflexivity. }
assert(Ld:d<=YI D+loops_cost p1 p2 p3);[|change(Ykd0 es rest)with(1+YI A+YI D);clear -Kj Ld;lia].
clear W Kj;unfold D in E,Hd;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Ybb in Hd;cbn[work_layer]in Hd.
destruct(eval u(panLang.RStruct es))as[v|]eqn:Ev;[|injection E as<- <-;apply QkL.paid_eq in Hd;change(YI(Dec r_key Yg9(panLang.RStruct es)q))with(YI D)in Hd;clear -Hd;lia].
destruct(bool_decide(Yg9=shape_of v))eqn:Sv;[|injection E as<- <-;apply QkL.paid_eq in Hd;change(YI(Dec r_key Yg9(panLang.RStruct es)q))with(YI D)in Hd;clear -Hd;lia].
apply bool_decide_spec in Sv;destruct(QhL.YIP v(eq_sym Sv))as(a&b&c&d0& ->).
change(set_locals(locals u|+ (r_key,QeY.quad a b c d0))u)with(set_var r_key(QeY.quad a b c d0)u)in E,Hd;
destruct(evaluate(q,set_var r_key(QeY.quad a b c d0)u))as[o z]eqn:Eq;injection E as<- _.
destruct(YaN YI q(set_var r_key(QeY.quad a b c d0)u))as[h Hh].
assert(Kh:d=YI D+h)by(pose proof Hh as Hh';rewrite Ybb in Hh';rewrite Hh' in Hd;apply QkL.paid_eq in Hd;exact Hd).
subst d;apply N.add_le_mono_l.
refine(corrected p1 p2 p3 rest _ a b c d0(word_asr w 32)P1 P2 P3 _ _ _(YlJ9 w(Cols w Col))o z h Eq Nt Hh).
- exact Mu.
- unfold Yik;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;unfold u;cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
all:injection EA as<- <-;injection E as<- <-;rewrite X' in W;change(YjB(YI(Seq A D)) (Some(YI A))=Some k)in W;change(Ykd0 es rest)with(1+YI A+YI D);assert(Kk:k=1+YI A)by(injection W as<-;reflexivity);clear -Kk;lia.
Qed.
End Loops.
Definition carry_quote c d:=match prefix_price c(Nat.pred(YaWd(Yh d))) (Yh d),YdJ c(YFS true),YdJ c(YFS false),YdJ c(Ykd3 d)with
|Some a,Some p1,Some p2,Some p3=>Some(a+(Ykd0(Ykd2 d) (Ykd3 d)+loops_cost p1 p2 p3))|_,_,_,_=>None end.
Theorem carry_quote_sound F c d n:@Yds F c ->Ykd1 d=Ykcz(Ykd2 d) (Ykd3 d) ->YlJF d<=32*4294967296->carry_quote c d=Some n ->@Ycm F YI(Yh d)n.
Proof.
intros Env Sh Lim;unfold carry_quote;destruct(prefix_price c _ _)as[a|]eqn:A;[|discriminate];destruct(YdJ c(YFS true))as[p1|]eqn:Q1;[|discriminate];
destruct(YdJ c(YFS false))as[p2|]eqn:Q2;[|discriminate];destruct(YdJ c(Ykd3 d))as[p3|]eqn:Q3;[|discriminate];intros[= <-].
unfold YlJF in Lim;destruct(sweep _ _ _)as[R|]eqn:U;[|apply N.leb_le in Lim;discriminate Lim].
intros s r t k M.
refine(YlJG c Env _ _ _ _ _ A U _ _ s M(fun x w H=>YlJ3 w)r t k).
change(suffix_at(Nat.pred(YaWd(Yh d))) (Yh d))with(Ykd1 d);rewrite Sh.
intros st Ms S.
apply(carry_tail_price _ _ p1 p2 p3(@Ye6 F c Env _ _ Q1) (@Ye6 F c Env _ _ Q2) (@Ye6 F c Env _ _ Q3)st Ms).
intros w H;pose proof(S col w H);unfold YlJ2 in*;lia.
Qed.
End Qda2.

Module Qda3.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbW Qat QN QT QU QQ QbS QcV QhI QkL QK9 QNi Qpw Qyf QmM QxR Qyc QwV.
Open Scope N_scope.

Import Qa5K QdMI QtV Qda0 Qda1 Qda2.
Definition YlJH d:=match Qda2.carry_quote(YaX YaqE)d with Some n=>n|None=>0 end.
Definition cmul:=Eval vm_compute in YlJH guestFn_p256_fp_mul.
Definition csqr:=Eval vm_compute in YlJH guestFn_p256_fp_sqr.
Print cmul. Print csqr.
Definition repriced:=fact "p256_fp_mul" cmul::fact "p256_fp_sqr" csqr::Ykde.
Lemma YlJI F:List.Forall(@YNL F)repriced.
Proof.
destruct(proj1(andb_true_iff _ _)cols_ok)as[M S];apply N.leb_le in M,S.
constructor.
- refine(named "p256_fp_mul" (Yh guestFn_p256_fp_mul)_ _ _);[vm_compute;reflexivity|].
exact(Qda2.carry_quote_sound F _ _ cmul YkdB Ykd4 M ltac:(vm_compute;reflexivity)).
- constructor;[|exact(Ykdj F)].
refine(named "p256_fp_sqr" (Yh guestFn_p256_fp_sqr)_ _ _);[vm_compute;reflexivity|].
exact(Qda2.carry_quote_sound F _ _ csqr YkdB Ykd5 S ltac:(vm_compute;reflexivity)).
Qed.
Definition YlJJ:state2:=List.fold_left(Ykbk trial_text)
[Do(Sink 300 "p256_fp_reduce");Do(Sink 300 "p256_fp_add");Do(Sink 300 "p256_fp_sub");Do(Sink 300 "p256_on_curve");Do(Sink 300 "p256_ec_double");Do(Sink 300 "p256_ec_add_affine");Do(Sink 300 "p256_ec_mul2");Do(Sink 300 "p256_verify")]
(Ykaq repriced,sharp_rows).
Lemma YlJK F:good F YlJJ.
Proof.
unfold YlJJ;apply(Ykbm F _ _ _(trial_text_ok F));split;[exact(Ykas _(YlJI F))|exact(YYo F)].
Qed.
Eval vm_compute in(YaX(fst YlJJ) (strlit "p256_verify")).
End Qda3.

Module Qda4.
Import Base.
Import finite_map.
Import string.
Import words.
Import mlstring.
Import panSem.
Import Qa3b QTZ Qa2v Qa3Z QTY QTP Qa2Z Qa2d Qa24 Qa2u QcV QkJ QbS Qat QbW QxH Qc9 QU Qa9r QaA0 Qa3c QBO Qa3X Qa3W.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbL QTP Qvk QTX QUe QTY QTZ Qvx QJ Qa2v Qa3b Qa2u QcV QkJ Qa3d Qa3W QbW QaE Qat QQ QaN QaD Qa6A.
Import extra.
Import Qa6B QaP Qi0 QO8 Qa6C Qa3a Qa2v Qa3W Qa3b Qa2i Qa2Z Qa24 Qh6 Qa2d Qa6E QfI QcD Qhm Qa2V Qa2a QeY Qa2Y Qig Qa21 Qa6 Qa2c.
Import lemmas.
Import Qa6W Qa6X Qa6Y.
Import alignment.
Import Qa6Z Qa6b Qa6Y Qa6c Qa6d Qa6a Qbr Qa6D QbS Qc7 QaA3 Qa9u QaA2 Qa6f Qa6e Qa6g Qa6U QB7 Qav QSH.
Import Parameters SourceSemantics.

Import Qit QaA4 Qa6V Qvk QaK QaJJ QtD QaJL QaJK Qae QZ QaJM QaA1.
Import Base Classical.
Import words alignment.
Import list.
Import asm.

Import SourceSemantics.
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH Qwf QxA.


Import QdLh QxA QdLB QaP QcV QbS Qqt QkL.

Import QcV Qa5U QdM5 Qpw Qbr Qa6B Qa3d Qa6A Qa6D Qa6f QSH QaA1 QdMB QdMC Qa3b.
Open Scope N_scope.
Local Opaque evaluate source_work.
 
Definition YlJL:list step:=[Row 60 "fq_poly_submul" [top;top;(0,2^300);(0,12);(0,12)]].
Definition YlJM:state2:=List.fold_left(take trial_text)YlJL YkcI.
Definition YlJN:N:=586759.
Example rotate_checked:option_map rc(plan_price trial_text YlJM 420 Yaij[])=Some YlJN.
Proof. vm_compute;reflexivity. Qed.
Lemma YlJO F:good F YlJM.
Proof. unfold YlJM;apply(plan_good F trial_text(trial_text_ok F));exact(YkcK F). Qed.
Lemma YlJP {F} (st:state2)n p c:good F st ->option_map rc(plan_price trial_text st n p[])=Some c ->@Ycm F YI p c.
Proof.
intros[Env All]B0;unfold plan_price in B0;intros s r t k M E Nt W.
destruct(price _ _ n p[])as[o|]eqn:B;[|discriminate B0];injection B0 as<-.
exact(proj1(price_sound _ _ n F(known_ok F _ _ Env All) (any_loop_ok F trial_text(trial_text_ok F)_ Env)p s[]o M(knows_none F s)B r t k E Nt W)).
Qed.
Lemma YlJQ {F}:@Ycm F YI Yaij YlJN.
Proof. exact(YlJP YlJM 420 Yaij YlJN(YlJO F)rotate_checked). Qed.
Local Opaque YlJN.
Definition YlJR:N:=1+(913789+YlJN).
Definition YlJS:N:=1000+YlJR.
Theorem YlJT {F} (s:state 64 F)a b qb n lead inv v:
n<13 ->YaUG lead inv ->Yz9 a b ->Yz9 qb a ->Yz9 qb b ->
YbOp s a b qb n lead inv ->FLOOKUP(locals s)(strlit "d0")=Some v ->YYM s a 13 v ->
Qc9.YbL s YKa YlJR.
Proof.
intros N Inv AB QA QB Ctx Slot Cert;destruct(Yaip s a v Slot Cert)as[fuel Index].
apply(YGU(panLang.While YQf division_iteration)Yaij 913789 YlJN s(proj1 Ctx)).
- exact(YbPH s a b qb n lead inv fuel 913789 reflected_full_division N Inv AB QA QB Ctx Index).
- exact(@YlJQ F).
Qed.
Section Sharp.
Context {F:Type}.
Variable before finish start:N.
Definition YlJU:=YI YMk+(YI YMk+(before+YlJS))*14.
Hypothesis Before:@Ycm F YI(before_mark YazN YD6)before.
Hypothesis Finish:@Ycm F YI Yb3g finish.
Hypothesis Start:@Ycm F YI(before_mark Yb3e Qa6D.inverse_body)start.
Local Opaque YD6 YKa YaX YCP source_work evaluate.
Lemma YlJV(s t:state 64 F)r k:mapped s ->YbOx s ->
evaluate(YD6,s)=(r,t) ->r<>Some TimeOut ->source_work YI YD6 s=Some k ->k<=before+YlJS.
Proof.
intros M Arrays E Good W.
pose proof Before as Prefix.
destruct(Yb3Q _ _ _ _ inverse_normal_tail s)as[[BE BW]|(u&Path)].
- pose proof(Prefix _ _ _ _ M(eq_trans BE E)Good(eq_trans BW W));unfold YlJS,YlJR in*;lia.
- destruct(Yb3P _ _ _ _ _ Path _ _ E)as(last&Run).
destruct(YaN YI YKa u)as(j&J).
destruct(Yao3 _ _ _ _ _ Path _ _ W J)as(z&i&PE&PW&Eq).
pose proof(Prefix _ _ _ _ M PE ltac:(discriminate)PW)as Paid.
destruct(YbOy _ _ M Arrays Path)as(n&Inputs).
destruct Inputs as(a&b&qb&x&y&tmp&lead&inv&v&Small&Inv&AB&QA&QB&C&D&Deg&_).
pose proof(YlJT u a b qb n lead inv v Small Inv AB QA QB C D Deg r last j Run Good J)as Suffix.
unfold YlJS,YlJR in*;lia.
Qed.
Lemma YlJW(s t:state 64 F)r k:mapped s ->YbPP s ->
evaluate(YMk,s)=(r,t) ->r<>Some TimeOut ->source_work YI YMk s=Some k ->k<=YlJU.
Proof.
intros M Work E Good W.
set(inv:=fun(st:state 64 F)(n:N)=>mapped st/\YbPP st/\n=1+YVW st).
assert(B:k<=YI YMk+(YI YMk+(before+YlJS))*(1+YVW s)).
{ eapply(Ynt YI YazJ YD6 inv(before+YlJS));[|exact(conj M(conj Work eq_refl))|exact E|exact Good|exact W].
intros st n w exit u[Map[(a&b&qb&x&y&tmp&Init) ->]]G NZ C Run NT.
pose proof(YcA4 _ _ _ _ _ _ _ Init)as At.
assert(A:YbOx(dec_clock st))by(apply YbPQ;exists a,b,qb,x,y,tmp;exact At).
split;[intros h H;exact(YlJV(dec_clock st)_ _ _ Map A Run NT H)|].
destruct exit as[[]|];try lia;try solve[exfalso;exact(Yb02 _ _ _ Run)].
exists(1+YVW u);split.
- pose proof(YbPN(dec_clock st)_ _ Map A Run(or_introl eq_refl))as Drop.
assert(Same:YVW(dec_clock st)=YVW st).
{ unfold YVW;change(locals(dec_clock st))with(locals st);destruct(FLOOKUP(locals st)(strlit "r1"))as[[[b0]|fs|nm fs]|];try reflexivity;apply YaiO;reflexivity. }
rewrite Same in Drop;lia.
- split;[exact(YQ _ _ _ _ Run Map)|split;[exists b,a,qb,y,tmp,x;exact(YbPS(dec_clock st)u _ _ _ _ _ _ Map At Run)|reflexivity]]. }
unfold YlJU;pose proof(YazL s);nia.
Qed.
Local Opaque YMk Yb3g.
Lemma YlJX(s t:state 64 F)r k:mapped s ->YbPP s ->
evaluate(Yb3f,s)=(r,t) ->r<>Some TimeOut ->source_work YI Yb3f s=Some k ->
k<=1+YlJU+finish.
Proof.
intros M I E NT W;rewrite Yb3h in E,W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite Ybb in W;cbn[work_layer]in W.
destruct(evaluate(YMk,s))as[[exit|]mid]eqn:Loop.
- injection E as R T;subst r t;destruct(YaN YI YMk s)as(j&J).
pose proof(YlJW _ _ _ _ M I Loop NT J);rewrite<-!Ybb,J in W;injection W as<-;change(1+j<=1+YlJU+finish);lia.
- destruct(YaN YI YMk s)as(j&J).
pose proof(YlJW _ _ _ _ M I Loop ltac:(discriminate)J)as Outer.
destruct(YaN YI Yb3g mid)as(h&H).
pose proof(Finish mid r t h
(YQ _ _ _ _ Loop M)E NT H).
rewrite<-!Ybb,J,H in W;injection W as<-;change(1+(j+h)<=1+YlJU+finish);lia.
Qed.
Theorem YlJY(s t:state 64 F)r k:
mapped s ->YcA7 s ->evaluate(Qa6D.inverse_body,s)=(r,t) ->r<>Some TimeOut ->
source_work YI Qa6D.inverse_body s=Some k ->k+1<=start+(1+YlJU+finish).
Proof.
intros M Init E NT W;exact(Yb3d _ _ _ _ start(1+YlJU+finish)s r t k Yb3i Start ltac:(lia)
(fun u P Mu r' t' j=>YlJX u t' r' j Mu(Init u P))M E NT W).
Qed.
Theorem YlJZ(s t:state 64 F)r k:
mapped s ->evaluate(Qa6D.inverse_body,s)=(r,t) ->r<>Some TimeOut ->
source_work YI Qa6D.inverse_body s=Some k ->k+1<=start+(1+YlJU+finish).
Proof.
intros M E NT W;apply(YlJY s t r k M);try assumption.
intros u Path;destruct(YcAF s u M Path)as(hp&st&ls&Map&Loc&Bound&Init).
assert(Ptr:Ya st(strlit "r0")hp)by(unfold Ya;rewrite Loc;cbn[raw_bind YPZ List.map];rewrite !FLOOKUP_UPDATE;reflexivity).
pose proof(YbPV st u hp Map Ptr Init)as Dom.
assert(Space:Yb2u hp).
{ split;[exact(proj1(YB5 _ Dom))|split;[rewrite(YcAH hp 6 Dom ltac:(lia))in Bound;exact Bound|exact(YLF hp Dom)]]. }
refine(YcA9 u hp _ Space(Yb3m st u hp(YcAJ st hp ls Dom Loc)Init)).
exact(Qab.path_mapped _ _ _ _ Map(YR6 _ _ _ _ _ Init _ _(reached_root Yb2x st))).
Qed.
End Sharp.
Definition YlJa:N:=Eval vm_compute in start_price+(1+YlJU before_price+finish_price).
Print YlJa.
Section Sound.
Context {F:Type}.
Local Opaque YKN YaX YkcI.
Theorem YlJb:@Ycm F YI(Yh guestFn_fq12_inv)YlJa.
Proof.
pose proof(f_equal(fun a=>fst(fst a))straight_checked)as A;pose proof(f_equal(fun a=>snd(fst a))straight_checked)as C;pose proof(f_equal snd straight_checked)as D;cbn[fst snd]in A,C,D.
intros s r t k M E Nt W.
pose proof(YlJZ before_price finish_price start_price(YkcM _ _ _ A) (YkcM _ _ _ C) (YkcM _ _ _ D)s t r k M E Nt W)as L.
change(start_price+(1+YlJU before_price+finish_price))with YlJa in L;lia.
Qed.
End Sound.
End Qda4.

Module Qda5.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbW Qat QN QT QU QQ QbS QcV Qqt Qa5U QdM4 QhL QoW QhI QkL QXu QNi QdMC Qda4.
Open Scope N_scope.

 
Definition Y0Y:=Ykat|+ (strlit "fq12_inv",YlJa).
Lemma YlJc {F}:@Yds F(YaX Y0Y).
Proof.
assert(D:FLOOKUP Yi(strlit "fq12_inv")=Some([(strlit "d",One);(strlit "a",One)],(Yh guestFn_fq12_inv,One)))by(vm_compute;reflexivity).
exact(YmM _ _ _ _ _ _ Ykau D YlJb).
Qed.
Definition YlJd:list row:=Eval vm_compute in List.fold_left(Ykav Y0Y)Ykaw([]:list row).
Lemma few_computed:list_eqb Ykaz(List.fold_left(Ykav Y0Y)Ykaw[])YlJd=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma YlJe:List.fold_left(Ykav Y0Y)Ykaw[]=YlJd.
Proof. exact(Ykb1 _ row_same _ _ few_computed). Qed.
Theorem YlJf {F}:List.Forall(row_fine F)YlJd.
Proof. exact(eq_ind _(fun T=>List.Forall(row_fine F)T) (Ykb5 Y0Y Ykaw YlJc[] (List.Forall_nil _))_ YlJe). Qed.
End Qda5.

Module Qda6.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaE Qc7 Qat Qc2 QT QN QQ QbW Qnn.
Open Scope N_scope.
Import Qav Qc9 QbS QBr QJ QoD Qa6i Qa6k Qa6B Qbr QSH Qa6j Qa6D Qa2u QaN QcV QkJ Qa6h Qa6q Qa6r QU QXu QhI QkL QNi QdMD.
Local Opaque evaluate Yi source_work.
Import QdZw Qda4 Qda5.
 
Definition few_pairs:renv:=[(strlit "n_pairs",(0,YlIr))].
Definition few_check_price:N:=7968942534253.
Lemma few_computed:match body_price Y0Y YlJd 6000 Yb41 few_pairs with Some o=>rc o=?few_check_price|None=>false end=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
 
Lemma body_from_known {F} m T n p l k0(s:state 64 F):@Yds F(YaX m) ->List.Forall(row_fine F)T ->
match body_price m T n p l with Some o=>rc o=?k0|None=>false end=true ->mapped s ->knows s l ->YbL s p k0.
Proof.
intros Env All C M K r t k E Nt W;destruct(body_price m T n p l)as[o|]eqn:B;[|discriminate C];apply N.eqb_eq in C;rewrite<-C;unfold body_price in B.
exact(proj1(price_sound _ _ n F(known_ok F m T Env All) (loop_ok F m Env)p s l o M K B r t k E Nt W)).
Qed.
Local Opaque Y0Y YlJd body_price price.
Theorem few_check_work {F} (s:state 64 F)q:mapped s ->Ya s(strlit "n_pairs")q ->w2n q<=YlIr ->YbL s Yb41 few_check_price.
Proof.
intros M Q Le.
assert(K:knows s few_pairs).
{ intros x a u A V;unfold few_pairs in A;cbn[rassoc]in A;destruct(YeO x(strlit "n_pairs"))as[->|];[|discriminate A];injection A as<-.
unfold Ya in Q;rewrite Q in V;injection V as<-;apply inside_of;cbn[fst snd];lia. }
exact(body_from_known Y0Y YlJd 6000 Yb41 few_pairs few_check_price s YlJc YlJf few_computed M K).
Qed.
Definition few_wrapper_price:N:=YXR+YI YAy+few_check_price+Yb5B.
Theorem few_wrapper_work {F} root(start s:state 64 F):
reached root start YnT s ->mapped s ->
YlIv s ->
YbL s YnT few_wrapper_price.
Proof.
intros R M Inputs r t k E NT W.
set(suffix:=YI YAy+(few_check_price+Yb5B)).
assert(Suffix:forall u,caller_path Yb4F YAy u YnT s ->mapped u ->YbL u YAy suffix).
{ intros u Path Mu.
pose proof(YR6 _ _ _ _ _ Path _ _ R)as Bind.
destruct(Inputs u Path)as(charge&paid&Values&Meter&Guard).
destruct Values as(ev&bal&q&rem&C&Ev&G&QR&Fit&Cap).
change(YbL u(DecCall(strlit "res")One(strlit "bn254_pairing_check")Yb3y YR9)
(YI YAy+(few_check_price+Yb5B))).
apply(Yb59 _ _ _ _ _ few_check_price Yb5B _ Mu).
- intros body ls rt Entry.
destruct(YlIt _ _ _ _ _ _ _ _ _ _ C Ev G QR Fit Cap Meter Guard Entry)as(-> &Count&Bound).
exact(few_check_work _ q(Mu:mapped(set_locals ls(dec_clock u)))Count Bound).
- exact(@Ye6 F _ YaX6 _ _ post_price). }
pose proof(Yb3d _ _ _ _ YXR suffix s r t k checker_cut
(@Ye6 F _ YaX6 _ _ prefix_price)
ltac:(unfold suffix,Yb5B;lia)Suffix M E NT W).
unfold few_wrapper_price,suffix in*;lia.
Qed.
Theorem few_pairs_work {F} root(start s:state 64 F):reached root start YnT s ->mapped s ->frame_values s ->YbL s YnT few_wrapper_price.
Proof. intros R M V;exact(few_wrapper_work root start s R M(YlJ1 s M V)). Qed.
End Qda6.

Module Qda7.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG QjJ QjC Qis QyL QG1 QaE Qat Qqo QN QT QQ QJ Qaj Qei Qzl QsL Qob QIA QHq QGq Qb0 Qw8 Qmx QFi QHr Quc QhA QjQ QGA QsB QG0 Qod QmV Qbi Qbe QaL Qw9 QGl QG5 QHc QaX QnU QtR Qwc Qsj Qgq QcT QHw QcV QBB Qvv QHe Qcy Qof QGm Qba Qom Qi6 QGy Qam QjN Qn0 Qqf Qja Qav Qqs Qij QeM QeO Qlh Qo8 Qoq Qfm QJm QiJ QsD QLi Qa4 QsH QjS QeA Qc9 Qc7 Qaa.

Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.

Import QLp Qgk QNb QEA QFB QMl QB5 QyV QJ Qaa.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QL5 QMr QJ0 QNz QNj QMR Qfm QkJ QFB QMZ QNn Qld QNX QL7 Qrp Qq1 QuZ QkL QaX QbS Qc2 QOp.

Import Qpb QtV QxZ QhI QQp QmM Qfp.


Import Qdh.

Import words.

Import QQW QAG QdVc Qpw QdM5 Qa6i Qa6r QdZu QdVg.
 
Import QdZv QdZx QdZy QxR Qyc QdM8 Qda3 QlX QSH QaN Qa6B Qbr Qa6a.
Definition fee_rate:N:=67000000000000.
Definition pair_plan:=QdZy.take_cost trial_text(YHA,YJc) (Row 400 "bls_pairing_exec" [top;(0,920);top]).
Lemma pair_good F:good F pair_plan.
Proof.
unfold pair_plan;apply(QdZy.cost_good F trial_text(trial_text_ok F)).
split;[exact YUa|exact YVO].
Qed.
Definition charge_cut(p:prog 64):bool:=match p with Seq(panLang.Call _ f _)_=>bool_decide(f=strlit "charge_gas")|_=>false end.
Definition charge_tail:prog 64:=match blue_pair with Dec _ _ _(Dec _ _ _(Seq _(DecCall _ _ _ _(Seq _(Dec _ _ _ q)))))=>q|_=>panLang.Skip end.
Lemma cut_ok:normal_tail charge_cut(strlit "")blue_pair=Some charge_tail.
Proof. reflexivity. Qed.
Definition at_k:renv:=[(strlit "k",(0,920))].
Definition tail_table:=least curves(known(fst pair_plan)(snd pair_plan)).
Definition paid_tail:=tier fee_rate tail_table no_loops 100 at_k charge_tail.
Definition paid_front:=body_price YHA YJc 400(before_mark charge_cut blue_pair) [].
Import Qda6 QdZw.
Lemma tail_ok:paid_tail=Some 126.
Proof. vm_cast_no_check(eq_refl(Some 126)). Qed.
Lemma front_ok:match paid_front with Some o=>rc o=?2329|None=>false end=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma front_fine {F}:@QbW.Ycm F YI(before_mark charge_cut blue_pair)2329.
Proof.
intros s r t k M;exact(body_from_known YHA YJc 400(before_mark charge_cut blue_pair) []2329 s YUa YVO front_ok M(knows_none F s)r t k).
Qed.
Import Qpb QdOF.
Definition pair_debit:prog 64:=match charge_tail with Seq head _=>head|_=>panLang.Skip end.
Definition pair_after:prog 64:=match charge_tail with Seq _ q=>q|_=>panLang.Skip end.
Definition debit_price:=Eval vm_compute in tier fee_rate tail_table no_loops 100[]pair_debit.
Print debit_price.
Lemma debit_ok:tier fee_rate tail_table no_loops 100[]pair_debit=Some 39.
Proof. vm_compute;reflexivity. Qed.
Lemma priced_tail {F}(s:state 64 F):mapped s->has_heap s->(forall t,evaluate(pair_debit,s)=(None,t)->knows s at_k)->Yfx fee_rate s charge_tail 126.
Proof.
intros M H K;pose proof(pair_good F)as[Env Rows].
assert(T:holds charge_tail s tail_table).
{ apply least_holds;apply fine_rows;apply known_ok;assumption||first[exact YUa|exact YVO]. }
destruct(classic(exists u,evaluate(pair_debit,s)=(None,u)))as[(u&U)|No].
- specialize(K u U);exact(YlC1 fee_rate tail_table no_loops charge_tail s T(no_loops_hold _ _)100%nat charge_tail at_k 126 s tail_ok(reached_root _ _)M H K).
- change(Yfx fee_rate s(Seq pair_debit pair_after) (1+(39+86))).
refine(Qpb.at_seq _ _ _ _ _ _ _ _).
+exact(YlC1 fee_rate tail_table no_loops charge_tail s T(no_loops_hold _ _)100%nat pair_debit[]39 s debit_ok
(reached_child _ _ _ _ _ _(reached_root(Seq pair_debit pair_after)s)(seq_left_run _ _ _))M H(knows_none F s)).
+intros u U;exfalso;apply No;eauto.
Qed.
End Qda7.

Module Qda8.
Import Base.
Import words.
Import lemmas.
Import Qa0h.
Open Scope N_scope.

Import Qa6l.
Section FixedWidth.
Variable d:N.
Hypothesis positive:0<d.
Definition prefix_division a i q r:=
exists hi,q=hi*2^i/\ a/2^i=d*hi+r/\ r<d.
Lemma division_initial a:a<2^64 ->prefix_division a 64 0 0.
Proof. intro Fit;exists 0;rewrite N.div_small by exact Fit;repeat split;try ring;exact positive. Qed.
Lemma division_bit a j q r:prefix_division a(N.succ j)q r ->
let v:=Yb4j a j r in
if v<? d then prefix_division a j q v
else prefix_division a j(N.lor q(2^j)) (v-d).
Proof.
intros(hi& -> &Prefix&Small)v.
pose proof(Yb4k a j)as Split;rewrite Prefix in Split.
assert(Next:a/2^j=d*(2*hi)+v)by(unfold v,Yb4j;nia).
pose proof(N.mod_lt(a/2^j)2 ltac:(discriminate))as Bit.
rewrite N.pow_succ_r' by lia.
destruct(N.ltb_spec v d)as[Low|High].
- exists(2*hi);repeat split;auto;ring.
- assert(Or:N.lor(hi*(2*2^j)) (2^j)=(2*hi+1)*2^j).
{ replace(hi*(2*2^j))with((2*hi)*2^j)by ring.
replace(2^j)with(1*2^j)at 2 by ring.
rewrite<-!N.shiftl_mul_pow2,<-N.shiftl_lor,N.shiftl_mul_pow2.
rewrite N.shiftl_mul_pow2.
change(N.lor(2*hi)1*2^j=(2*hi+1)*2^j).
replace(2*hi)with(hi*2)by ring;change(N.lor(hi*2^1)1*2^j=(hi*2+1)*2^j).
rewrite N.lor_comm,pack_lanes by reflexivity;change(2^1)with 2;ring. }
exists(2*hi+1);repeat split;try assumption;unfold v,Yb4j in*;nia.
Qed.
Lemma division_answer a q r:prefix_division a 0 q r ->q=a/d/\r=a mod d.
Proof.
intros(hi&Q&A&R);change(2^0)with 1 in*;rewrite N.mul_1_r in Q;rewrite N.div_1_r in A.
subst q;split;[eapply N.div_unique|eapply N.mod_unique];eauto.
Qed.
End FixedWidth.
End Qda8.

Module Qda9.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.


Import Ast.
Import Qjm Qa6l QT QU Qx3 Qa1b QbL QN Qa0h QB0.
Open Scope N_scope.

Import Qa6m Qa0 QaD.
Local Opaque evaluate.
Import Qda8.
Section FixedWidth.
Variable d:N.
Hypothesis width:0<d<=384.
Definition division_state {F} (s:state 64 F)a(i:N):=exists iw q r,
Ya s(strlit "a")a/\Ya s(strlit "b") (n2w d) /\
Ya s(strlit "i")iw/\Ya s(strlit "q")q/\Ya s(strlit "r")r/\
w2n iw=i/\ prefix_division d(w2n a)i(w2n q) (w2n r).
Local Ltac slots:=unfold Ya in*;cbn[set_var set_locals locals]in*;repeat rewrite FLOOKUP_UPDATE;auto.
Lemma shift_wide {F} (s:state 64 F)a i r:Ya s(strlit "a")a ->Ya s(strlit "i")i ->
Ya s(strlit "r")r ->w2n i<64 ->w2n r<384 ->
eval s Yb4n=Some(ValWord(n2w(Yb4j(w2n a)(w2n i)(w2n r)))).
Proof.
intros A I R Small Low;pose proof(Yb4r _ _ _ A I Small)as Bit.
unfold Yb4n;cbn[eval extra.OPT_MMAP local_arg];rewrite R,Bit.
set(b:=w2n a/2^w2n i mod 2).
change(Some(ValWord(word_or(word_lsl r 1) (word_or(n2w b)(n2w 0))))=
Some(ValWord(n2w(2*w2n r+b)))).
rewrite YaLS;replace r with(n2w(w2n r):word 64)at 1 by apply n2w_w2n.
rewrite word_lsl_n2w;change(dimindex 64-1<?1)with false;unfold word_or.
rewrite !w2n_n2w;assert(B:b<2)by(unfold b;apply N.mod_lt;discriminate).
rewrite !N.mod_small by(change(dimword 64)with 18446744073709551616;change(2^1)with 2;lia).
rewrite N.lor_comm,pack_lanes by exact B;change(2^1)with 2;replace(b+w2n r*2)with(2*w2n r+b)by ring;reflexivity.
Qed.
Lemma division_iteration {F} (s t:state 64 F)a j:
j<64 ->division_state s a(N.succ j) ->evaluate(Yb4p,s)=(None,t) ->division_state t a j.
Proof.
intros Bits(iw&q&r&A&B&I&Q&R&Index&Inv)Run.
destruct(Ya4 _ _ _ _ Run)as(u&Dec&Tail).
destruct(YcX _ _ _ _ Dec)as(iv&V& ->).
cbn[eval extra.OPT_MMAP]in V;rewrite I in V;injection V as<-.
set(jw:=(iw-n2w 1)%w);set(u:=set_var(strlit "i")(ValWord jw)s)in*.
assert(J:w2n jw=j)by(unfold jw;rewrite word_sub_w2n;[change(w2n(n2w 1:word 64))with 1;lia|apply WORD_LS;change(1<=w2n iw);lia]).
destruct(Ya4 _ _ _ _ Tail)as(z&Shift&Branch).
destruct(YcX _ _ _ _ Shift)as(rv&V& ->).
assert(Low:w2n r<d)by(destruct Inv as(? &_&_&L);exact L).
change(eval u Yb4n=Some rv)in V.
rewrite(shift_wide u a jw r ltac:(unfold u;slots)ltac:(unfold u;slots)ltac:(unfold u;slots)ltac:(lia)ltac:(lia)),J in V.
injection V as<-;set(v:=Yb4j(w2n a)j(w2n r))in*.
set(z:=set_var(strlit "r")(ValWord(n2w v))u)in*.
assert(Fit:v<dimword 64)by(unfold v,Yb4j;pose proof(N.mod_lt(w2n a/2^j)2 ltac:(discriminate));change(dimword 64)with 18446744073709551616;lia).
assert(Zr:Ya z(strlit "r")(n2w v))by(unfold z;slots).
assert(Zb:Ya z(strlit "b")(n2w d))by(unfold z,u;slots).
pose proof(division_bit d(proj1 width)_ _ _ _ Inv)as Step;cbv zeta in Step;fold v in Step.
change(evaluate(Yb4o,z)=(None,t))in Branch.
rewrite evaluate_eqn in Branch;cbn[Yb4o evaluate_body eval QB0.local_arg]in Branch;rewrite Zr,Zb in Branch.
cbn[ValWord word_cmp]in Branch.
rewrite word_lo_w2n in Branch;assert(Dw:w2n(n2w d:word 64)=d)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;lia]);rewrite Dw in Branch.
rewrite w2n_n2w,N.mod_small in Branch by exact Fit.
destruct(v<?d)eqn:Less;try rewrite Less in Step.
- change(evaluate(panLang.Skip,z)=(None,t))in Branch;rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;injection Branch as<-.
exists jw,q,(n2w v);repeat split;try(unfold z,u;slots);try exact J.
rewrite w2n_n2w,N.mod_small by exact Fit;exact Step.
- destruct(Ya4 _ _ _ _ Branch)as(y&Sub&Write).
destruct(YcX _ _ _ _ Sub)as(rv&V& ->).
cbn[eval QB0.local_arg extra.OPT_MMAP]in V;rewrite Zr,Zb in V;injection V as<-.
set(rw:=(n2w v-n2w d)%w:word 64);set(y:=set_var(strlit "r")(ValWord rw)z)in*.
destruct(YcX _ _ _ _ Write)as(val&V& ->).
change(eval y Yb4I=Some val)in V.
rewrite(Yb4t y q jw ltac:(unfold y,z,u;slots)ltac:(unfold y,z,u;slots)ltac:(lia)),J in V;injection V as<-.
exists jw,(n2w(N.lor(w2n q)(2^j))),rw;repeat split;try(unfold y,z,u;slots);try exact J.
assert(High:d<=v)by(apply N.ltb_ge;exact Less).
assert(Rw:w2n rw=v-d).
{ unfold rw;rewrite word_sub_w2n;[rewrite Dw,w2n_n2w,N.mod_small by exact Fit;reflexivity|apply WORD_LS;rewrite Dw;rewrite w2n_n2w,N.mod_small by exact Fit;exact High]. }
rewrite Rw,w2n_n2w,N.mod_small;[exact Step|].
change(N.lor(w2n q)(2^j)<2^64);apply Yb4M;[lia|exact(w2n_lt q)|apply N.pow_lt_mono_r;lia].
Qed.

End FixedWidth.
End Qda9.

Module QdaA.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.


Import Ast.
Import Qjm Qa6l QT QU Qx3 Qa1b QbL QN Qa0h QB0.
Open Scope N_scope.

Import Qa6m Qa0 QaD Qa6n Qhu QaZ.
Local Opaque evaluate.
Import Qa6o Qda8 Qda9.
Section FixedWidth.
Variable d:N.
Hypothesis width:0<d<=384.
Lemma division_loop_exit {F} (s t:state 64 F)a i:
i<=64 ->division_state d s a i ->evaluate(Yb4q,s)=(None,t) ->division_state d t a 0.
Proof.
revert s;induction i using(well_founded_induction N.lt_wf_0).
intros s Small Inv E.
destruct Inv as(iw&q&r&A&B&I&Q&R&Index&D).
rewrite evaluate_eqn in E;cbn[Yb4q evaluate_body]in E;rewrite fix_clock_evaluate in E.
cbn[Ya2N eval]in E;rewrite I in E;cbn[ValWord word_cmp]in E;rewrite word_lt_Zs in E.
assert(Signed:Zs iw=Z.of_N i).
{ unfold Zs;change(INT_MIN 64)with 9223372036854775808;rewrite Index;destruct(N.leb_spec 9223372036854775808 i);[lia|reflexivity]. }
rewrite Signed in E;change(Zs(n2w 0:word 64))with 0%Z in E.
destruct(Z.ltb_spec 0(Z.of_N i))as[Pos|Zero].
- destruct(clock s=?0);[discriminate|].
destruct(evaluate(Yb4p,dec_clock s))as[res u]eqn:Body.
destruct(Yb4Q Yb4p eq_refl _ _ _ Body)as[Ok|Bad];subst res;[|discriminate].
assert(Succ:i=N.succ(i-1))by lia.
apply(H(i-1)ltac:(lia)u ltac:(lia));[|exact E].
apply(division_iteration d width(dec_clock s)u a(i-1)ltac:(lia));[|exact Body].
rewrite<-Succ;exists iw,q,r;repeat split;assumption.
- assert(Z:i=0)by lia;rewrite Z in D,Index;injection E as<-;exists iw,q,r;repeat split;assumption||reflexivity.
Qed.
Definition quotient_result(a:word 64):=panSem.RStruct[ValWord(n2w(w2n a/d):word 64);ValWord(n2w(w2n a mod d):word 64)].
Local Ltac slots:=unfold Ya in*;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;auto.
Lemma initialized_answer {F} (s t:state 64 F)a val:
Ya s(strlit "a")a ->Ya s(strlit "b")(n2w d) ->
evaluate(Yb4v,s)=(Some(panSem.Return val),t) ->val=quotient_result a.
Proof.
intros A B E;destruct(returned_decl _ _ _ _ _ _ _ E)as(q0&t1&Init&B1&_);injection Init as<-.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(r0&t2&Init&B2&_);injection Init as<-.
destruct(returned_decl _ _ _ _ _ _ _ B2)as(i0&t3&Init&B3&_);injection Init as<-.
set(entry:=set_var(strlit "i")(ValWord(n2w 64))(set_var(strlit "r")(ValWord(n2w 0))(set_var(strlit "q")(ValWord(n2w 0))s))).
change(evaluate(Seq Yb4q Yb4u,entry)=(Some(panSem.Return val),t3))in B3.
rewrite evaluate_eqn in B3;cbn[evaluate_body]in B3;rewrite fix_clock_evaluate in B3.
destruct(evaluate(Yb4q,entry))as[[res|]u]eqn:L.
{ injection B3 as -> ->;exfalso;exact(YL3(fun _=>false) (fun _=>False)ltac:(intros e X;discriminate X)Yb4q eq_refl _ _ _ L). }
assert(Init:division_state d entry a 64).
{ exists(n2w 64),(n2w 0),(n2w 0);repeat split;try(unfold entry;slots);apply division_initial;[lia|exact(w2n_lt a)]. }
destruct(division_loop_exit entry u a 64 ltac:(lia)Init L)as(iw&q&r&_&_&_&Q&R&_&D).
destruct(division_answer d _ _ _ D)as(Qu&Re).
rewrite evaluate_eqn in B3;cbn[Yb4u evaluate_body eval local_arg extra.OPT_MMAP]in B3;rewrite Q,R in B3.
cbn[option.OPTION_BIND option_map]in B3;destruct(_<=?_)in B3;[injection B3 as<- _|discriminate].
unfold quotient_result;rewrite<-Qu,<-Re,!n2w_w2n;reflexivity.
Qed.

Theorem guest_divide_fixed_width {F} (s t:state 64 F)a val:
Ya s(strlit "a")a ->Ya s(strlit "b")(n2w d) ->
evaluate(Yh guestFn_udivmod,s)=(Some(panSem.Return val),t) ->val=quotient_result a.
Proof.
intros A B E;rewrite division_shape,evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(Dw:w2n(n2w d:word 64)=d)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
assert(Ne:(n2w d:word 64)<>n2w 0)by(intro Eq;rewrite Eq in Dw;change(0=d)in Dw;lia).
assert(Guard:evaluate(Yb4w,s)=(None,s)).
{ rewrite evaluate_eqn;cbn[Yb4w Yh guestFn_udivmod body evaluate_body eval];rewrite B.
cbn[ValWord word_cmp];destruct(bool_decide((n2w d:word 64)=n2w 0))eqn:D;[apply bool_decide_spec in D;contradiction|].
change(evaluate(panLang.Skip,s)=(None,s));rewrite evaluate_eqn;reflexivity. }
rewrite Guard in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(Cond:eval s(Cmp Lower(local_arg "a") (local_arg "b"))=
Some(ValWord(if w2n a<?d then n2w 1 else n2w 0))).
{ cbn[local_arg eval];rewrite A,B;cbn[ValWord word_cmp];rewrite word_lo_w2n,Dw;reflexivity. }
rewrite(evaluate_eqn Yb4x s)in E.
change Yb4x with(If(Cmp Lower(local_arg "a")(local_arg "b"))
(panLang.Return(panLang.RStruct[panLang.Const(n2w 0);local_arg "a"]))panLang.Skip)in E.
cbn[evaluate_body]in E;rewrite Cond in E;destruct(N.ltb_spec(w2n a)d)as[Small|Large].
- change(match evaluate(panLang.Return(panLang.RStruct[panLang.Const(n2w 0);local_arg "a"]),s)with
|(None,u)=>evaluate(Yb4v,u)|(Some _ as res,u)=>(res,u)end=(Some(panSem.Return val),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval local_arg extra.OPT_MMAP]in E;rewrite A in E.
cbn[option.OPTION_BIND option_map]in E;destruct(_<=?_)in E;[injection E as<- _|discriminate].
unfold quotient_result;rewrite N.div_small,N.mod_small by exact Small;rewrite n2w_w2n;reflexivity.
- change(match evaluate(panLang.Skip,s)with
|(None,u)=>evaluate(Yb4v,u)|(Some _ as res,u)=>(res,u)end=(Some(panSem.Return val),t))in E.
rewrite(evaluate_eqn panLang.Skip s)in E;exact(initialized_answer s t a val A B E).
Qed.

End FixedWidth.
End QdaA.

Module QdaB.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbL QTP Qvk QTX QUe QTY QTZ Qvx QJ Qa2v Qa3b Qa2u QcV QkJ Qa3d Qa3W QbW QaE Qat QQ QaN QaD Qa6A.
Import extra.
Import Qa6B QaP Qi0 QO8 Qa6C Qa3a Qa2v Qa3W Qa3b Qa2i Qa2Z Qa24 Qh6 Qa2d Qa6E QfI QcD Qhm Qa2V Qa2a QeY Qa2Y Qig Qa21 Qa6 Qa2c.
Import lemmas.
Import Qa2i Qa6U Qa6 Qvk Qa0h Qa1b Qa24 QaG Qa5n Qa6V QB7 Qa6e QQt Qa6f Qa6g Qay QZ Qdt.
Import alignment.
Import QAH Qo0 Qbc Qvl Qa6D QbS QEM QdY Qdl QtG Qa0t Qa5B Qa2j.

Import QaN QJ Qa6h Qa6i Qa6k Qak QN Qa2u.

Import Qa6o Qa6l QoD QU QT QQ Qbm Qaa Qag QcD.
Import Classical.
Import Qab.
Import Base Classical.
Import QaE Qc7 Qat Qc2 QT QN QQ QbW Qnn Qav Qc9 QbS QBr QJ QoD Qa6i Qa6k Qa6B Qbr QSH Qa6j Qa6D Qa2u QaN QcV QkJ Qvl Qa5U QUJ QAQ Qa6f Qa2j Qa5q Qbm Qa5B QU Qa5p QlX.
Import Qc0 Qap QjK Qzt QY Qak MessageFields.
Import Qa6p.
Import panSem.
Import QN QT QU Qak QY Qag QQ Qay QaN Qdt Qgw QaZ QJ Qsg QlX Qc0 Qab Qa6h Qa6i QoD Qa6q Qa6r.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaN QJ Qa6h Qa6i Qa6k Qak QN QU QQ Qa2u.
Open Scope N_scope.

Import Qa6o Qa6l QoD QU QT QQ Qbm Qaa.
Import extra.
Import QdaA Qa6m QdZx QdZw QkL QhI QcD.
Definition pairing_div_args:list(exp 64):=[Var Local(strlit "n");panLang.Const(n2w 384)].
Example udivmod_declaration:FLOOKUP Yi(strlit "udivmod")=
Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_udivmod,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi evaluate.
Import Qag QcD.
Lemma division_preserves_frame {F} (s t:state 64 F)r:
code s=Yi ->Ya s(strlit "b")(n2w 384) ->
evaluate(Yh guestFn_udivmod,s)=(r,t) ->Yy t=Yy s.
Proof.
intros C B E;rewrite division_shape,evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(Guard:evaluate(Yb4w,s)=(None,s)).
{ rewrite evaluate_eqn;cbn[Yb4w Yh guestFn_udivmod body evaluate_body eval];rewrite B.
change(evaluate(panLang.Skip,s)=(None,s));rewrite evaluate_eqn;reflexivity. }
rewrite Guard in E;exact(Yf5 no_reads Yg5(Seq Yb4x Yb4v)ltac:(reflexivity)s t r C E).
Qed.
Lemma pairing_division_effect {F} (s mid:state 64 F)n pc ls rt v:
code s=Yi ->Ya s(strlit "n")n ->
entry_call s(strlit "udivmod")pairing_div_args pc ls rt ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),mid) ->
v=QdaA.quotient_result 384 n/\Yy mid=Yy s.
Proof.
intros C N(vs&Args&Look&Clock)Run.
cbn[pairing_div_args extra.OPT_MMAP eval]in Args;rewrite N in Args;injection Args as<-.
unfold lookup_code in Look;rewrite C,udivmod_declaration in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate].
lazymatch type of Run with evaluate(_,?entry)=_=>split;[exact(guest_divide_fixed_width 384 ltac:(lia)entry mid n v eq_refl eq_refl Run)|exact(division_preserves_frame entry mid _ C eq_refl Run)]end.
Qed.


Lemma YlJg {F} mark target(u s:state 64 F)e f a q:
mark(Seq(If e(Raise f a)panLang.Skip)q)=false ->
caller_path mark target u(Seq(If e(Raise f a)panLang.Skip)q)s ->caller_path mark target u q s.
Proof.
intros Off P;inversion P;subst;try congruence.
match goal with Run:evaluate(If _ _ _,_)=(None,_)|-_=>
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval s e)as[[[w]| | ]|];try discriminate Run;
destruct(negb _);rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;
[destruct(FLOOKUP(eshapes s)f), (eval s a);try discriminate Run;destruct(andb _ _);discriminate Run|injection Run as<-;assumption]end.
Qed.
End QdaB.

Module QdaC.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbL QTP Qvk QTX QUe QTY QTZ Qvx QJ Qa2v Qa3b Qa2u QcV QkJ Qa3d Qa3W QbW QaE Qat QQ QaN QaD Qa6A.
Import extra.
Import Qa6B QaP Qi0 QO8 Qa6C Qa3a Qa2v Qa3W Qa3b Qa2i Qa2Z Qa24 Qh6 Qa2d Qa6E QfI QcD Qhm Qa2V Qa2a QeY Qa2Y Qig Qa21 Qa6 Qa2c.
Import lemmas.
Import Qa2i Qa6U Qa6 Qvk Qa0h Qa1b Qa24 QaG Qa5n Qa6V QB7 Qa6e QQt Qa6f Qa6g Qay QZ Qdt.
Import alignment.
Import QAH Qo0 Qbc Qvl Qa6D QbS QEM QdY Qdl QtG Qa0t Qa5B Qa2j.

Import QaN QJ Qa6h Qa6i Qa6k Qak QN Qa2u.

Import Qa6o Qa6l QoD QU QT QQ Qbm Qaa Qag QcD.
Import Classical.
Import Qab.
Import Base Classical.
Import QaE Qc7 Qat Qc2 QT QN QQ QbW Qnn Qav Qc9 QbS QBr QJ QoD Qa6i Qa6k Qa6B Qbr QSH Qa6j Qa6D Qa2u QaN QcV QkJ Qvl Qa5U QUJ QAQ Qa6f Qa2j Qa5q Qbm Qa5B QU Qa5p QlX.
Import Qc0 Qap QjK Qzt QY Qak MessageFields.
Import Qa6p.
Import panSem.
Import QN QT QU Qak QY Qag QQ Qay QaN Qdt Qgw QaZ QJ Qsg QlX Qc0 Qab Qa6h Qa6i QoD Qa6q Qa6r.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qda7 QdZx QdaB QdZw QkL QhI QdaA.
Import ListNotations.
Definition bls_amount:exp 64:=Op asm.Add[Panop Mul[Const(n2w 32600);Var Local(strlit "k")];Const(n2w 37700)].
Lemma successful_bls {F}(s t:state 64 F)ev gas n:
code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
Yj s ev 64=panSem.Word gas ->w2n gas<=30002500 ->
Ya s(strlit "k")(n2w n) ->n<=11184810 ->evaluate(pair_debit,s)=(None,t) ->n<=919.
Proof.
intros C V G Cap K Lim Run.
change(evaluate(panLang.Call(Some(None,None))(strlit "charge_gas")[bls_amount],s)=(None,t))in Run.
destruct(YbC _ _ _ _ _ Run Logic.I)as(vs&p&ls&sh&ret&mid&Args&Look&Call&_).
assert(A:eval s bls_amount=Some(ValWord(n2w(32600*n+37700)))).
{ cbn[bls_amount eval extra.OPT_MMAP];unfold Ya in K;rewrite K.
change(Some(ValWord(((n2w 32600:word 64)*n2w n)+(n2w 37700+n2w 0))%w)=Some(ValWord(n2w(32600*n+37700)))).
rewrite(proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w;reflexivity. }
cbn[extra.OPT_MMAP]in Args;rewrite A in Args;injection Args as<-.
rewrite C,YaTF in Look;injection Look as<- <- <-.
pose proof Call as Call0.
destruct(returned_decl _ _ _ _ _ _ _ Call)as(v&u&Loaded&_).
lazymatch type of Loaded with eval ?entry _=Some _=>
pose proof(YWf entry(Yfn(strlit "ev")64)_ v(Ydx entry _ ev 64 V)Loaded)as DM;
pose proof(YeI entry ev 64 gas V DM G)as Gas;
destruct(Y2w entry mid ev gas(n2w(32600*n+37700))ret V eq_refl Gas Call0)as(after&_&Paid)
end.
rewrite w2n_n2w,N.mod_small in Paid;[lia|change(dimword 64)with 18446744073709551616;lia].
Qed.
Lemma entry_k {F}(s caller:state 64 F):mapped s->frame_values s->caller_path charge_cut charge_tail caller blue_pair s->
globals caller=globals s/\ (forall t,evaluate(pair_debit,caller)=(None,t)->knows caller at_k).
Proof.
intros Map(ev&msg&n&gas&Ev&Msg&Len&Gas&Fit&Cap)Path.
pose proof Path as P;unfold blue_pair in P;cbn[guestFn_pre_bls_pairing Yh body]in P.
destruct(Yb5G _ _ _ _ _ _ _ _ eq_refl P)as(v&Read).
assert(DM:memaddrs s(ev+n2w 112)%w)by exact(YWf s(Yfn(strlit "ev")112)_ v(Ydx s _ ev _ Ev)Read).
pose proof(YeI s ev 112 msg Ev DM Msg)as M.
pose proof(Y0q _ _ _ _ _ _ _ _ _ eq_refl M P)as NPath.
destruct(Yb5G _ _ _ _ _ _ _ _ eq_refl NPath)as(v' &ReadN).
set(st:=set_var(strlit "msg")(ValWord msg)s).
assert(DN:memaddrs s(msg+n2w 96)%w)by exact(YWf st(QU.increment(strlit "msg")(n2w 96))_ v' (Ybd st(strlit "msg")msg(n2w 96)eq_refl)ReadN).

assert(L:eval st(panLang.Load One(QU.increment(strlit "msg")(n2w 96)))=Some(ValWord n)).
{ cbn[eval];rewrite(Ybd st(strlit "msg")msg(n2w 96)eq_refl).
cbn[ValWord mem_load mem_load_f is_wf_shape];destruct(classical_dec _);[change(Some(Val(memory s(msg+n2w 96)%w))=Some(ValWord n));unfold Yj in Len;rewrite Len;reflexivity|contradiction]. }
pose proof(Y0q _ _ _ _ _ _ _ _ _ eq_refl L NPath)as T.
pose proof(YlJg _ _ _ _ _ _ _ _ eq_refl T)as D.
destruct(Yb54 _ _ _ _ _ _ _ _ _ eq_refl D)as(pc&ls&rt&val&mid&En&Run&Next).
destruct(QdaB.pairing_division_effect(set_var(strlit "n")(ValWord n)st)mid n _ _ _ _(proj1 Map)eq_refl En Run)as(-> &Keep).
pose proof(YlJg _ _ _ _ _ _ _ _ eq_refl Next)as B.
lazymatch type of B with caller_path _ _ _(Dec _ _ ?ee _) ?ss=>pose proof(Y0q _ _ _ ss _ _ ee _(n2w(w2n n/384))eq_refl eq_refl B)as Hit end.
assert(Here:forall z:state 64 F,caller_path charge_cut charge_tail caller charge_tail z->caller=z).
{ intros z R;inversion R;subst;try reflexivity;discriminate. }
rewrite(Here _ Hit);split.
- unfold Yy in Keep;injection Keep as Mem Gl;exact Gl.
- intros t Paid.
assert(C:code caller=Yi).
{ exact(proj1(path_mapped blue_pair s charge_tail caller Map(YR6 _ _ _ _ _ Path blue_pair s(reached_root _ _)))). }
rewrite(Here _ Hit)in C.
unfold Yy in Keep;injection Keep as Mem Gl.
change(globals mid=globals s)in Gl;change(memory mid=memory s)in Mem;rewrite<-Gl in Ev.
unfold Yj in Gas;rewrite<-Mem in Gas.
assert(Lim:w2n n/384<=11184810)by(change 11184810 with(2^32/384);apply N.Div0.div_le_mono;exact Fit).
pose proof(successful_bls _ t ev gas(w2n n/384)C Ev Gas Cap eq_refl Lim Paid)as Small.
intros x a u A V;unfold at_k in A;cbn[rassoc]in A;destruct(YeO x(strlit "k"))as[->|];[|discriminate A];injection A as<-.
change(Some(ValWord(n2w(w2n n/384):word 64))=Some u)in V;injection V as<-;apply inside_of;cbn[fst snd].
assert(Q:w2n n/384<=11184810)by(change 11184810 with(2^32/384);apply N.Div0.div_le_mono;exact Fit).
rewrite w2n_n2w,N.mod_small;[lia|change(dimword 64)with 18446744073709551616;lia].
Qed.
End QdaC.

Module QdaD.
Import Qab.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG QjJ QjC Qis QyL QG1 QaE Qat Qqo QN QT QQ QJ Qaj Qei Qzl QsL Qob QIA QHq QGq Qb0 Qw8 Qmx QFi QHr Quc QhA QjQ QGA QsB QG0 Qod QmV Qbi Qbe QaL Qw9 QGl QG5 QHc QaX QnU QtR Qwc Qsj Qgq QcT QHw QcV QBB Qvv QHe Qcy Qof QGm Qba Qom Qi6 QGy Qam QjN Qn0 Qqf Qja Qav Qqs Qij QeM QeO Qlh Qo8 Qoq Qfm QJm QiJ QsD QLi Qa4 QsH QjS QeA Qc9 Qc7 Qaa.

Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.

Import QLp Qgk QNb QEA QFB QMl QB5 QyV QJ Qaa.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QL5 QMr QJ0 QNz QNj QMR Qfm QkJ QFB QMZ QNn Qld QNX QL7 Qrp Qq1 QuZ QkL QaX QbS Qc2 QOp.

Import Qpb QtV QxZ QhI QQp QmM Qfp.


Import Qdh.

Import words.

Import QQW QAG QdVc Qpw QdM5 Qa6i Qa6r QdZu QdVg.
 
Import QdZv QdZx QdZy QxR Qyc QdM8 Qda3 QlX QSH QaN Qa6B Qbr Qa6a QdaC Qda7 QdZw Qc7 QaE.
Lemma path_result_globals {F} mark target(u:state 64 F)p s:caller_path mark target u p s ->
forall r t,evaluate(p,s)=(r,t) ->exists last,evaluate(target,u)=(r,last) /\globals last=globals t.
Proof.
intro Path;induction Path;intros r t E;[exists t;auto|..].
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite H0 in E.
assert(B:bool_decide(sh=shape_of v)=true)by(apply bool_decide_spec;exact H1);rewrite B in E.
destruct(evaluate(b,_))as[res z]eqn:Run;injection E as -> <-;exact(IHPath _ z eq_refl).
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,H0 in E;exact(IHPath _ _ E).
- destruct H0 as(vs&Args&Look&Clock);apply N.eqb_neq in Clock.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Args,Look,Clock,fix_clock_evaluate,H1 in E.
assert(B:bool_decide(shape_of v=sh) &&bool_decide(shape_of v=rt)=true)by(apply Bool.andb_true_iff;split;apply bool_decide_spec;assumption).
rewrite B in E;destruct(evaluate(q,_))as[res z]eqn:Run;injection E as -> <-;exact(IHPath _ z eq_refl).
Qed.

Lemma blue_paid {F}(s:state 64 F):mapped s->has_heap s->frame_values s->Yfx fee_rate s blue_pair 2454.
Proof.
intros M H V r t k E Nt W.
destruct(Yb3Q _ _ _ _ cut_ok s)as[[BE BW]|(u&Path)].
- assert(Floor:floor_ok(before_mark charge_cut blue_pair)=true)by(vm_compute;reflexivity).
refine(YIf fee_rate s _ 2454 Floor M H _ _ _ _(eq_trans BE E)Nt(eq_trans BW W)).
intros o z j R T B;pose proof(front_fine s o z j M R T B);lia.
- destruct(path_result_globals _ _ _ _ _ Path _ _ E)as(last&Run&Gl).
destruct(YaN YI charge_tail u)as(j&J).
destruct(Yao3 _ _ _ _ _ Path _ _ W J)as(z&i&PE&PW&Eq).
pose proof(front_fine s _ _ _ M PE ltac:(discriminate)PW)as Prefix.
pose proof(path_mapped blue_pair s charge_tail u M(YR6 _ _ _ _ _ Path blue_pair s(reached_root _ _)))as Mu.
destruct(entry_k s u M V Path)as[Same K].
assert(Hu:has_heap u)by(unfold has_heap;rewrite Same;exact H).
destruct(priced_tail u Mu Hu K r last j Run Nt J)as[Paid G].
split;[unfold owed,Qgk.room in*;rewrite Gl,Same in Paid;lia|].
unfold has_heap in*;rewrite<-Gl;exact G.
Qed.
End QdaD.

Module QdaE.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG QjJ QjC Qis QyL QG1 QaE Qat Qqo QN QT QQ QJ Qaj Qei Qzl QsL Qob QIA QHq QGq Qb0 Qw8 Qmx QFi QHr Quc QhA QjQ QGA QsB QG0 Qod QmV Qbi Qbe QaL Qw9 QGl QG5 QHc QaX QnU QtR Qwc Qsj Qgq QcT QHw QcV QBB Qvv QHe Qcy Qof QGm Qba Qom Qi6 QGy Qam QjN Qn0 Qqf Qja Qav Qqs Qij QeM QeO Qlh Qo8 Qoq Qfm QJm QiJ QsD QLi Qa4 QsH QjS QeA Qc9 Qc7 Qaa.

Import QLp Qgk QNb QEA QMl QB5 QyV QJ Qaa QL5 QMr QJ0 QNz QNj QMR Qfm QkJ QFB QMZ QNn Qld QNX QL7 Qrp Qq1 QuZ QkL QaX QbS Qc2 QOp Qpb QtV QxZ QhI QQp QmM Qfp Qdh.
Import words.
Import QQW QAG QdM8 Qpw QdM5 Qa6i Qa6r QdZu QdVg QdZv QdZw Qda6.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst source_work.
 
Definition few_row:Ydu:=(strlit "pre_alt_bn128_pairing_check",([],few_wrapper_price)).
Definition few_pre:N:=38104495843993.
Eval vm_compute in walk lean_rate base_rows no_loops(few_row::grown_rows)200[]run_body.
Lemma few_computed:YfN(walk lean_rate base_rows no_loops(few_row::grown_rows)200[]run_body)few_pre=true. Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque tier walk base_rows curves digits.
Section Prices.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall(YbV root start)Yie.
Definition pairs_funded:Prop:=forall s,reached root start YnT s ->mapped s ->frame_values s.
Theorem few_precompile_paid:pairs_funded ->Yb7 lean_rate root start run_body few_pre.
Proof.
intro V;refine(run_from root start Given _ _(List.Forall_cons _ _(grown_hold root start Given)) (Ygh _ _ few_computed)).
refine(row_from root start _ _ _ pair_decl _);intros s Re M H.
exact(YIf lean_rate s _ _ pair_floor M H(few_pairs_work root start s Re M(V s Re M))).
Qed.
End Prices.
End QdaE.

Module QdaF.
Import byte.
Import QjA QOL QOk Qiz Qag QoY QMb QDo QuE QvG QLy QhT QaV QpP QdP Qax Qbq Qbg QEh QeC QDX QPG QKq QgZ Qau QaT Qa9 QxE Qca Qbk QaU Qa8 Qbn Qc8 QdW QdG QzM Qs5 QN8 QaR Qaq Qaz Qby QmR Qk6 Qas QmE QOE QGf QPw QNc QMc QcA QcZ QiU Qgp QoQ QiT Qkg Qxm QjU QxW QQP QoA Qbp Qux Qdr.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QOM QPq QON QQ0 QI0 Qtz Qar Qda Qjt QbF QaC QbI QAU Qcd QPv QC1 QRz Qni QRA QRB QRw QRC QhH QaW.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QME Qhh Qya QQQ QBd QRy QPc QN7 QBY Qef QeE QY QT QU Qke QQG QIG QEF QQA QSh QyR Qb3 Qan QaJ QZ Qap Qbh QaF Qaj Qu4 Qm5 Qkb QQ Qab QA1 Qai QJ Qac QC7 Qaa QmS QN QkE QdF QG Qad Qbi Qae Quf QNa QOo Qbo QRO QRj Qah Qci QcR QxJ Qb6 QJk Qaf Qgu QAe Qmi QM6 Qa3 Qmp Qao Qjh QjV Qak QaK QaG Qa2 Qqy Qvu QB2 QFa Qav Qj3 QbT.

Import QyW QRW QSm QjF Qlk.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation YjW:=(Yh guestFn_frame_start).
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem.
Import Ast.
Import Qbg QT QU Qax Qdv QdG Qag Qaf Qao QJ QN Qam.

Import QHM Qa6i Qa6r Qa2j QaAK Qgw QacM Qbw Qbl Qbx QdZw.
Local Opaque evaluate Yi guestAst.
 
Definition blue_pair:=YNK.
Definition pair_mark(p:prog 64):bool:=match p with
|Seq(If _(Seq(panLang.Call _ f _)_)_)_=>bool_decide(f=strlit "pre_ecrecover")
|_=>false end.
Example pair_marked:pair_mark blue_pair=true.
Proof. vm_compute;reflexivity. Qed.
Definition pair_users:list funname:=Eval vm_compute in Nat.iter 24 more_users[strlit "run_precompile"].
Definition apart f:=negb(in_list pair_users f).
Example apart_closed:forallb(YaG pair_mark apart)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition pairs_ok {F}(root:prog 64)(s:state 64 F):=forall e,reached root s blue_pair e ->frame_values e.
Theorem pairs_lexical {F}(names:list funname)(root:prog 64)(s:state 64 F):code s=Yi ->
excludes_site pair_mark(fun f=>named names f||apart f)root=true ->
(forall f c x args b ls rt,named names f=true ->lreach root s c x ->YN c f args ->QJ.entry_call x f args b ls rt ->
pairs_ok b(set_locals ls(dec_clock x))) ->pairs_ok root s.
Proof.
intros C O All e At.
destruct(Yop pair_mark(named names)apart apart_closed root s _ e C O At ltac:(vm_compute;reflexivity))
as(f&c&x&args&b&ls&rt&N&L&Here&En&In).
exact(All f c x args b ls rt N L Here En e In).
Qed.
Example wrapper_inside:match blue_pair with Seq a b=>excludes_site pair_mark apart a&&excludes_site pair_mark apart b|_=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Lemma wrapper_once {F}(s e:state 64 F):code s=Yi ->reached blue_pair s blue_pair e ->e=s.
Proof.
intros C R;destruct(Ya2 _ _ _ _ R)as[(_&E)|(q&u&Edge&Tail)];[first[exact E|exact(eq_sym E)]|exfalso].
pose proof wrapper_inside as In;pose proof(Yfb _ _ _ _ C Edge)as Cu.
assert(Inside:excludes_site pair_mark apart q=true).
{ revert Edge In;generalize blue_pair;intros p Edge In;destruct p;try discriminate In.
apply andb_true_iff in In as[A B];inversion Edge;subst;assumption. }
pose proof(YaT pair_mark apart apart_closed _ _ _ _ Cu Inside Tail)as Bad.
rewrite pair_marked in Bad;discriminate Bad.
Qed.
Theorem route_pairs {F}(s:state 64 F):code s=Yi ->frame_values s ->pairs_ok YNK s.
Proof. intros C V e At;rewrite(wrapper_once _ _ C At);exact V. Qed.
End QdaF.

Module QdaG.
Import byte.
Import QjA QOL QOk Qiz Qag QoY QMb QDo QuE QvG QLy QhT QaV QpP QdP Qax Qbq Qbg QEh QeC QDX QPG QKq QgZ Qau QaT Qa9 QxE Qca Qbk QaU Qa8 Qbn Qc8 QdW QdG QzM Qs5 QN8 QaR Qaq Qaz Qby QmR Qk6 Qas QmE QOE QGf QPw QNc QMc QcA QcZ QiU Qgp QoQ QiT Qkg Qxm QjU QxW QQP QoA Qbp Qux Qdr.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QOM QPq QON QQ0 QI0 Qtz Qar Qda Qjt QbF QaC QbI QAU Qcd QPv QC1 QRz Qni QRA QRB QRw QRC QhH QaW.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QME Qhh Qya QQQ QBd QRy QPc QN7 QBY Qef QeE QY QT QU Qke QQG QIG QEF QQA QSh QyR Qb3 Qan QaJ QZ Qap Qbh QaF Qaj Qu4 Qm5 Qkb QQ Qab QA1 Qai QJ Qac QC7 Qaa QmS QN QkE QdF QG Qad Qbi Qae Quf QNa QOo Qbo QRO QRj Qah Qci QcR QxJ Qb6 QJk Qaf Qgu QAe Qmi QM6 Qa3 Qmp Qao Qjh QjV Qak QaK QaG Qa2 Qqy Qvu QB2 QFa Qav Qj3 QbT.

Import QyW QRW QSm QjF Qlk.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation YjW:=(Yh guestFn_frame_start).
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem.
Import Ast.
Import Qbg QT QU Qax Qdv QdG Qag Qaf Qao QJ QN Qam.

Import QHM Qa6i Qa6r Qa2j QaAK Qgw QacM Qbw Qbl Qbx.
Local Opaque evaluate Yi guestAst.
Import QdaF QkT Qj4 QaU QacM Qbw Qbg Qag QdZw.
Local Opaque evaluate Yi guestAst.
 
Definition transfer_name f:=(f=strlit "move_ether" \/f=strlit "emit_transfer_log").
Definition transfer_keeps {F}(en:state 64 F)(a:word 64):=forall site f caller args b ls rt o t,transfer_name f ->
reached prologue en site caller ->YN site f args ->QJ.entry_call caller f args b ls rt ->
evaluate(b,set_locals ls(dec_clock caller))=(o,t) ->Yaf o ->memory t a=memory caller a.
Definition run_site(p:prog 64):bool:=match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "run_precompile")|_=>false end.
Definition entry_callee f:=arithmetic_reader 3 f||bool_decide(f=strlit "move_ether") ||bool_decide(f=strlit "emit_transfer_log").
Definition below f:=apart f||bool_decide(f=strlit "run_precompile").
Example Yksx:forallb(YaG run_site below)(functions guestAst)=true/\
reached_prefix_check run_site below(arithmetic_read_only(arithmetic_reader 3))entry_callee prologue=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem prologue_cells {F}(en x:state 64 F)site args(K:word 64->Prop):code en=Yi ->(forall a,K a ->transfer_keeps en a) ->
reached prologue en site x ->YN site(strlit "run_precompile")args ->forall a,K a ->memory x a=memory en a.
Proof.
intros C Keep At Here.
assert(Mark:run_site site=true)by(destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity).
destruct Yksx as(Closed&Prefix).
refine(reached_prefix_sound run_site below(arithmetic_read_only(arithmetic_reader 3))entry_callee prologue en
(fun s=>forall a,K a ->memory s a=memory en a)_ _ _ Closed prologue Prefix en site x C(reached_root _ _)(fun _ _=>eq_refl)At Mark).
- intros s t Same Prior a Ka;rewrite<-(Prior a Ka);exact(f_equal(fun d=>fst d a)Same).
- intros p Pure u r t Now Prior Run _ a Ka;rewrite<-(Prior a Ka).
exact(f_equal(fun d=>fst d a)(Ydk _(@YbQ F 3)p Pure u t r(YP _ _ C _ _ Now)Run)).
- intros p f args0 Ok Called u b ls rt r t Now Prior Enter Run Flow a Ka;rewrite<-(Prior a Ka).
unfold entry_callee in Ok;rewrite !orb_true_iff in Ok;destruct Ok as[[Pure|M]|M].
+destruct Enter as(vs&Args&Look&Tick);pose proof(YP _ _ C _ _ Now)as Cu;rewrite Cu in Look.
exact(f_equal(fun d=>fst d a)(YbQ 3 f Pure vs b ls rt Look(set_locals ls(dec_clock u))t r Cu Run)).
+apply bool_decide_spec in M;exact(Keep a Ka p f u args0 b ls rt r t(or_introl M)Now Called Enter Run Flow).
+apply bool_decide_spec in M;exact(Keep a Ka p f u args0 b ls rt r t(or_intror M)Now Called Enter Run Flow).
Qed.
Definition frame_cells(ev msg a:word 64):=a=(ev+n2w 112)%w \/a=(ev+n2w 64)%w \/a=(msg+n2w 96)%w.
Theorem prologue_pairs {F}(en:state 64 F)ev msg n gas:code en=Yi ->
FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->Yj en ev 112=panSem.Word msg ->Yj en msg 96=panSem.Word n ->
Yj en ev 64=panSem.Word gas ->w2n n<=2^32 ->w2n gas<=30002500 ->(forall a,frame_cells ev msg a ->transfer_keeps en a) ->pairs_ok prologue en.
Proof.
intros C Ev Msg N G Size Cap Keep.
refine(pairs_lexical[strlit "run_precompile"]prologue en C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt Na L Here En.
unfold named in Na;cbn[existsb]in Na;apply orb_true_iff in Na as[Na|Na];[|discriminate Na];apply bool_decide_spec in Na;subst f.
pose proof(Yac _ _ _ _ L)as At;pose proof(YP _ _ C _ _ At)as Cx.
assert(b=YNK)as ->by(rewrite(Qci.entry_body x _ _ _ _ _ Cx En);reflexivity).
pose proof(prologue_cells en x c args(frame_cells ev msg)C Keep At Here)as Same.
apply route_pairs;[exact Cx|apply(frame_values_preserved x _ eq_refl)].
exists ev,msg,n,gas;unfold Yj in*;rewrite !Same by(unfold frame_cells;auto).
rewrite(proj2(Yak _ _(proj1 closed_active_frame)_ _ _ _ C(proj1 prologue_keeps_active)At));auto 8.
Qed.
Theorem start_pairs(entry:S):code entry=Yi ->
(forall p,reached YjW entry prologue p ->Yl p=Yl entry ->pairs_ok prologue p) ->pairs_ok YjW entry.
Proof.
intros C All.
refine(pairs_lexical[strlit "frame_prologue"]YjW entry C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(prologue_walk entry x c args L Here)as(E& ->).
pose proof(Yac _ _ _ _ L)as Rx.
pose proof(YbK _ _ _ _ _ _ _ _ _ Rx Here En)as Ry.
assert(B:b=prologue)by(rewrite(Qci.entry_body x _ _ _ _ _(YP _ _ C _ _ Rx)En);reflexivity).
subst b;exact(All _ Ry E).
Qed.
End QdaG.

Module QdaH.
Import byte.
Import QjA QOL QOk Qiz Qag QoY QMb QDo QuE QvG QLy QhT QaV QpP QdP Qax Qbq Qbg QEh QeC QDX QPG QKq QgZ Qau QaT Qa9 QxE Qca Qbk QaU Qa8 Qbn Qc8 QdW QdG QzM Qs5 QN8 QaR Qaq Qaz Qby QmR Qk6 Qas QmE QOE QGf QPw QNc QMc QcA QcZ QiU Qgp QoQ QiT Qkg Qxm QjU QxW QQP QoA Qbp Qux Qdr.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QOM QPq QON QQ0 QI0 Qtz Qar Qda Qjt QbF QaC QbI QAU Qcd QPv QC1 QRz Qni QRA QRB QRw QRC QhH QaW.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QME Qhh Qya QQQ QBd QRy QPc QN7 QBY Qef QeE QY QT QU Qke QQG QIG QEF QQA QSh QyR Qb3 Qan QaJ QZ Qap Qbh QaF Qaj Qu4 Qm5 Qkb QQ Qab QA1 Qai QJ Qac QC7 Qaa QmS QN QkE QdF QG Qad Qbi Qae Quf QNa QOo Qbo QRO QRj Qah Qci QcR QxJ Qb6 QJk Qaf Qgu QAe Qmi QM6 Qa3 Qmp Qao Qjh QjV Qak QaK QaG Qa2 Qqy Qvu QB2 QFa Qav Qj3 QbT.

Import QyW QRW QSm QjF Qlk.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation YjW:=(Yh guestFn_frame_start).
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem.
Import Ast.
Import Qbg QT QU Qax Qdv QdG Qag Qaf Qao QJ QN Qam.

Import QHM Qa6i Qa6r Qa2j QaAK Qgw QacM Qbw Qbl Qbx.
Local Opaque evaluate Yi guestAst.
Import QdaF QkT Qj4 QaU QacM Qbw Qbg Qag.
Local Opaque evaluate Yi guestAst.
Import QdaG QR1 QbfM QbfN Qvq Q1g QX7 Qef QdZw.
Local Opaque evaluate Yi guestAst.
 
Theorem transfer_cells input ctxt s0 k lower(entry en:S)cr child msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YjW entry ->late_run lower YjW entry ->
YF entry child ->YH child ->Yj entry child 112=panSem.Word msg ->
scratchStart<=w2n cr ->w2n cr+104<=w2n child ->Yyq entry child cr msg ->
reached YjW entry prologue en ->Yl en=Yl entry ->
forall a,w2n child<=w2n a ->transfer_keeps en a.
Proof.
intros D start U P At Late Ev Fr Ptr Lo Gap Mode R F a High.
assert(Time:lower<=clock(snd(evaluate(YjW,entry)))).
{ destruct(evaluate(YjW,entry))as[r0 t0]eqn:E0;exact(Late _ _ E0). }
pose proof(YZM input ctxt s0 k lower entry en cr child msg D U P At Time Ev Fr Ptr Lo Mode R F)as Move.
pose proof(Yn _ _ _ _ _ _ At R)as Pro.
assert(C0:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Ev1:YF en child)by(change(YF(Yl en)child);now rewrite F).
assert(Room:w2n child+280<=2965299200)by exact(proj1(proj2 Fr)).
assert(Tag:w2n(cr+n2w 103)%w=w2n cr+103)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Fresh:YgM en child(cr+n2w 103)%w).
{ apply(Ytv entry en _ _ Fr(proj2(proj2 Mode)));intros cell _;exact(f_equal(fun st=>memory st cell)F). }
pose proof(late_reached _ _ _ _ _ Late R)as Late1.
assert(Emit:forall site x args,reached prologue en site x ->YN site(strlit "emit_transfer_log")args ->YgM x child(cr+n2w 103)%w).
{ intros site x args Ax Call;apply(Ytv en x _ _ Fr Fresh);intros w Later;rewrite Tag in Later.
refine(YWB input ctxt s0 k en x site w lower D Pro _ _ Ax(ex_intro _ args Call)).
- destruct(evaluate(prologue,en))as[r0 t0]eqn:E0;exact(Late1 _ _ E0).
- intros p u args0 b ls rt r z Au Cu Eu Ru Fu _;exact(Move w ltac:(lia)p u args0 b ls rt Au Cu Eu r z Ru Fu). }
intros site f caller args b ls rt o t Name Ac Call Enter Run Flow;destruct Name as[->| ->].
- exact(Move a ltac:(lia)site caller args b ls rt Ac Call Enter o t Run Flow).
- exact(YfTH input ctxt s0 k en site caller args b ls rt child(cr+n2w 103)%w a D C0 Pro Ev1 Fr ltac:(lia)High
Emit Ac Call Enter o t Run Flow).
Qed.
 
Definition open_more(z p:S)m child:=exists entry cr,reached YfE z YjW entry/\reached YjW entry prologue p/\Yl p=Yl entry/\
scratchStart<=w2n cr/\w2n cr+104<=w2n child/\w2n child+280<=w2n m/\Yd7(w2n cr)(globals entry) /\YgM entry child(cr+n2w 103)%w/\
Yj p child 64=Yj z m 40.
Theorem open_pairs(z:S)m kd ev rec:mapped z ->Ya z(strlit "cm")m ->Ya z(strlit "kind")kd ->YiP z(strlit "csnap"::YfD) ->
FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->
Y8 z ->Ybh z ->YH ev ->FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->w2n m<=w2n ev ->
(forall p child,reached YfE z prologue p ->open_facts z p m child ->open_more z p m child ->pairs_ok prologue p) ->pairs_ok YfE z.
Proof.
intros M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Before All.
refine(pairs_lexical[strlit "frame_start"]YfE z(proj1 M)ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(open_walk z x m kd ev rec c args M Cm Kind Sc Ev Cur L Here)
as(op&opened&child&cr&Path&E&Msg&Tag&Open&Mx&G& -> &Act&C&_&_&Keep).
assert(Mop:mapped op)by(change(mapped(Yl op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(open_geometry op opened x m kd ev rec child cr Mop
ltac:(change(Y8(Yl op));now rewrite E)
ltac:(unfold Ybh;rewrite Ge;exact Em)Fr
ltac:(rewrite Ge;exact Ev)ltac:(rewrite Ge;exact Cur)ltac:(rewrite Ge;exact Ptr)
Room Before Msg Tag Open G C Keep)
as(Fc&Lo&Gap&Cut&Link&Upper&Lower&Hp&Order&Fresh).
rewrite Me in Upper,Lower;unfold Yo in Hp;rewrite Ge in Hp.
pose proof(Yac _ _ _ _ L)as Rx.
pose proof(YbK _ _ _ _ _ _ _ _ _ Rx Here En)as Ry.
assert(B:b=YjW)by(rewrite(Qci.entry_body x _ _ _ _ _(proj1 Mx)En);reflexivity).
subst b;apply start_pairs;[exact(proj1 Mx)|].
intros p Rp Ep.
change(Yl p=Yl x)in Ep.
 
assert(Gas:Yj x child 64=Yj z m 40).
{ pose proof Ar as(hp0&fp&sp& (_&Fp&Sp) &Ord);change(FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord sp))in Sp;rewrite Ptr in Sp;injection Sp as<-.
pose proof Ord as(_&_&_&Low0&_).
assert(Evo:FLOOKUP(globals op)(strlit "ev")=Some(ValWord ev))by(rewrite Ge;exact Ev).
assert(Fpo:FLOOKUP(globals op)(strlit "frame_mem_ptr")=Some(ValWord fp))by(rewrite Ge;exact Fp).
assert(Spo:FLOOKUP(globals op)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Ge;exact Ptr).
assert(Cont:Yqb op)by(exists rec;rewrite Ge;exact Cur).
pose proof(YGi op opened ev m fp m _ _ Mop Evo Msg Fpo Spo Low0(or_intror(N.le_refl _))Room(Ybp op m 120)Open)as Length.
destruct(Yawj op opened ev kd m fp m _ _ _ _ Mop Evo Cont Tag Msg Fpo Spo Low0(N.le_refl _)Room
(Ybp op m 120)Length(Ybp op m 40)(Ybp op m 48)Open)as(c1&_&Same&_&_&_&G64&_).
injection Same as<-.
assert(W:w2n(child+n2w 64)%w=w2n child+64).
{ pose proof(proj1(proj2 Fc))as Top;change(w2n child+280<=2965299200)in Top.
apply Yq;change(dimword 64)with 18446744073709551616;lia. }
unfold Yj at 1;rewrite Keep.
- change(Yj opened child 64=Yj z m 40);rewrite G64,<-(Ybp op m 40);unfold Yj;now rewrite Me.
- intros(i&I&Bad);apply(f_equal w2n)in Bad;rewrite W in Bad;rewrite Yq in Bad by(pose proof(w2n_lt child);lia);lia. }
refine(All p child(Yn _ _ _ _ _ _ Ry Rp)_ _).
- pose proof(f_equal globals Ep:globals p=globals x)as Gp.
pose proof(f_equal memory Ep:memory p=memory x)as Mp.
split;[change(mapped(Yl p));rewrite Ep;exact Mx|].
split;[unfold YF;rewrite Gp;exact Act|split;[exact Fc|]].
split;[unfold Yj;rewrite Mp;exact Link|].
split;[rewrite Mp;exact Upper|split;[rewrite Mp;exact Lower|]].
split;[unfold Yo;rewrite Gp;exact Hp|].
exists op,opened;repeat split;try assumption;try exact(proj1 Mop);try exact(proj2 Mop);now rewrite Gp.
- exists(set_locals ls(dec_clock x)),cr;split;[exact Ry|split;[exact Rp|split;[exact Ep|]]].
split;[exact Lo|split;[exact Gap|split;[exact Cut|split;[exact Order|split;[|]]]]].
+apply(Ytv x _ _ _ Fc Fresh);intros cell _;reflexivity.
+unfold Yj at 1;rewrite(f_equal memory Ep:memory p=memory x);exact Gas.
Qed.
Section Pins.
Context(cacheTag:Ygu).
Theorem open_site_pairs ws kb X input ctxt s0 k lower(z:S)m kd ev rec bs pl rows n bo arr tx log buf msg fence first sender recipient size gas:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YfE z ->late_run lower YfE z ->
Ya9 start ws ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Ya z(strlit "cm")m ->Ya z(strlit "kind")kd ->YiP z(strlit "csnap"::YfD) ->
FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->
Y8 z ->Ybh z ->YH ev ->FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->w2n m<=w2n ev ->
Ydp cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb X ->
Ybu z bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals z)(strlit "journal")=Some(ValWord log) ->
Yj z m 16=panSem.Word sender ->Yj z m 32=panSem.Word recipient ->
Ycv bs tx msg fence first z sender ->Ycv bs tx msg fence first z recipient ->
Yj z m 96=panSem.Word size ->Yj z m 40=panSem.Word gas ->w2n size<=2^32 ->w2n gas<=30002500 ->
pairs_ok YfE z.
Proof.
intros D start builder U P Site Late Work Before After Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Low Bundle Tbl Journal From To Sender Recipient Size Gas Fit Cap.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Site)as M.
refine(open_pairs z m kd ev rec M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Low _).
intros p child R(Mp&Act&Fc&Link&Upper&Lower&Hp&op&opened&E&Mop&Open&G) (entry&cr&Re&Rp&Ep&Lo&Gap&Cut&Order&Fresh&G64).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
assert(De:memaddrs p=memaddrs z)by exact(YbD _ _ _ _ R).
assert(Be:be p=be z)by exact(reached_byte_order _ _ _ _ R).
assert(Dop:memaddrs op=memaddrs z)by exact(f_equal memaddrs E).
assert(Bop:be op=be z)by exact(f_equal be E).
assert(Top:Ybu op bs pl rows n bo arr tx log builder msg fence first).
{ refine(Yel z op _ _ _ _ _ _ _ _ _ _ _ _ _ Dop Bop Tbl);unfold Yy;now rewrite Ge,Me. }
destruct(entry_tables op opened p child bs pl rows n bo arr tx log builder msg fence first Mop
(eq_trans De(eq_sym Dop))(eq_trans Be(eq_sym Bop))Open G ltac:(rewrite Me;exact Lower)Top)as(Switch&Te&J).
assert(Pass:Yb6 z p bs tx msg fence first).
{ exact(YeL z op p _ _ _ _ _(Ya1 z op _ _ _ _ _ E)(proj1 Switch)). }
pose proof(proj1 Tbl)as(hp&old&fresh&warm&H&Al&Lim&_).
change(w2n hp<=scratchStart)in Lim.
assert(Placed:Ydp cacheTag p bs pl rows n bo arr tx log buf msg fence first ws kb X).
{ refine(YKo cacheTag z p hp hp bs pl rows n bo arr tx log buf msg fence first ws kb X H(Hp hp H)Al
(conj(N.le_refl _)Lim)De Be _ Before After _ Bundle).
- intros key I0.
pose proof(proj1(forallb_forall _ _)Y4U key I0)as Pq;apply andb_true_iff in Pq as[Cl B].
rewrite G,(Yap _ _ Cl(Yh guestFn_frame_open,op) (proj1 Mop)B _ _ Open).
cbn[snd];now rewrite Ge.
- intros q _ Bound0;apply Lower;lia. }
assert(Cells:forall i,i<176 ->Yj p m i=Yj z m i).
{ intros i I;unfold Yj;apply Upper;rewrite Yq by lia;lia. }
refine(prologue_pairs p child m size gas(proj1 Mp)Act Link(eq_trans(Cells 96 ltac:(lia))Size)(eq_trans G64 Gas)Fit Cap _).
assert(Eg:globals p=globals entry)by exact(f_equal globals Ep).
assert(Eme:memory p=memory entry)by exact(f_equal memory Ep).
pose proof(Yn _ _ _ _ _ _ Site Re)as Top0.
assert(Mode:Yyq entry child cr m).
{ split;[|exact(conj Order Fresh)].
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,recipient.
split;[exact(Yel p entry _ _ _ _ _ _ _ _ _ _ _ _(eq_sym(f_equal(@Yy _)Ep))(eq_sym(f_equal memaddrs Ep))(eq_sym(f_equal be Ep))Te)|].
split;[rewrite<-Eg,J,Ge;exact Journal|].
split;[unfold Yj;rewrite<-Eme;exact(eq_trans(Cells 16 ltac:(lia))From)|].
split;[unfold Yj;rewrite<-Eme;exact(eq_trans(Cells 32 ltac:(lia))To)|].
assert(Back:forall key,Ycv bs tx msg fence first z key ->Ycv bs tx msg fence first entry key).
{ intros key K0;apply(YgK p entry);[intros Ow;apply Yg7;exact(eq_sym Ep)|exact(YgK z p _ _ _ _ _ key Pass K0)]. }
exact(conj(Back _ Sender)(Back _ Recipient)). }
pose proof(transfer_cells input ctxt s0 k lower entry p cr child m D U P Top0(late_reached _ _ _ _ _ Late Re)
ltac:(unfold YF;rewrite<-Eg;exact Act)Fc ltac:(unfold Yj;rewrite<-Eme;exact Link)Lo Gap Mode Rp Ep)as Keep.
pose proof(proj1(proj2 Fc))as Roof;change(w2n child+280<=2965299200)in Roof.
intros a[->|[->| ->]];apply Keep;rewrite Yq by(change(dimword 64)with 18446744073709551616 in*;lia);lia.
Qed.
End Pins.
End QdaH.

Module QdaI.
Import byte.
Import QjA QOL QOk Qiz Qag QoY QMb QDo QuE QvG QLy QhT QaV QpP QdP Qax Qbq Qbg QEh QeC QDX QPG QKq QgZ Qau QaT Qa9 QxE Qca Qbk QaU Qa8 Qc8 QdW QdG QzM Qs5 QN8 QaR Qaq Qaz Qby QmR Qk6 Qas QmE QOE QGf QPw QNc QMc QcA QcZ QiU Qgp QoQ QiT Qkg Qxm QjU QxW QQP Qbp Qux Qdr QOM QPq QON QQ0 QI0 Qtz Qar Qda Qjt QbF QaC QbI QAU Qcd QPv QC1 QRz Qni QRA QRB QRw QRC QhH QaW Quf QNa QOo Qbo QRO QRj Qah Qci QcR QxJ QJk Qaf Qmi Qa3 Qmp Qao QaK QaG Qa2 Qqy Qvu QB2 QFa Qav QyW QSm QjF Qlk Q2q Qqa Qk4 QO1 Q2R.
Import Qs3 QaN QcI MessageFields Qaw Qbn Qa7 QeJ Qa6 Qat QaE QpC Qgl.
Import Qak Qa1.
Import asm.
Import Classical.
Import HostMemory.
Import QME Qhh Qya QQQ QBd QRy QPc QN7 QBY Qef Qb6 QeE QY Qke QQG QIG QEF QQA QSh QyR Qb3 Qan QaJ Qbh QaF Qaj Qu4 Qm5 Qkb QbT Qab QA1 Qai QJ Qac QC7 Qaa QmS QkE QdF QG Qad Qbi Qae.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panProps.
Import Ast.
Import QT QN QU QaD QbL QTP Qvk QTX QUe QTY QTZ.
Import Base.
Import words alignment.
Import lemmas.
Import panSem.
Import SourceSemantics Parameters.
Import Qap QQ QZ QRW Qog Ql5 Qkl QaP QkQ Qup QnE QjV Qjh QtD QqM QMT Qq7 QFn QxI QAe Qgu QkY QoA QPp QM6 QoU Qj3 QHM.

Import QtD QqM QMT Qq7 QFn QxI QAe Qgu QkY QoA QPp QM6 QoU Qj3 Q37 QdVm Qbsb Qbsa Qa59 QHM QD7 QdaF QdaG QdaH QdZw.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Definition call_keys:list mlstring:=[strlit "gas";strlit "in_size"].
Local Abbreviation child_body:=(Yh guestFn_start_child).
Local Abbreviation message_site:=Qs3.child_msg_site.
Theorem generic_slots(s x:S)c a ev empty:code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
lreach Ybn s c x ->YN c(strlit "start_child")a ->
exists v,reached Ybn s message_site v/\lreach message_site v c x/\YAS call_keys s v/\globals v=globals s/\
(forall q,(forall off,List.In off[144;152;216] ->q<>(ev+n2w off)%w) ->memory v q=memory s q).
Proof.
intros Code Ev Empty L Here.
destruct message_shape as(S1&S2&N1&N2).
pose proof(reached_root Ybn s)as Root;rewrite begin_generic_shape in L;change(reached Ybn s(Dec(strlit "empty")One(Var Global(strlit "evm_empty")) (Seq YEG(Dec(strlit "msg")One(Yba(strlit "ev")112)YaoX)))s)in Root.
destruct(YlP _ _ _ _ _ _ _ L)as[(-> &_)|(e&Read&_&L1)];[contradiction Here|].
change(FLOOKUP(globals s)(strlit "evm_empty")=Some e)in Read;rewrite Empty in Read;injection Read as<-.
set(y0:=set_var(strlit "empty")(ValWord empty)s)in*.
assert(At:=reached_child _ _ _ _ _ _ Root(dec_run(strlit "empty")One(Var Global(strlit "evm_empty"))_ s(ValWord empty)Empty eq_refl)).
destruct(YeD _ _ _ _ _ L1)as[(-> &_)|[Bad|(y&Clear&L2)]];[contradiction Here|exfalso;exact(YgA _ _ _ _ _ _ Bad Here N2)|].
assert(Local:Ya y0(strlit "empty")empty)by(unfold y0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YcMp y0 y ev empty Code Local Ev Empty Clear)as(G&Foot).
assert(AtY:=reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Clear)).
destruct(YlP _ _ _ _ _ _ _ L2)as[(-> &_)|(vm&V&_&L3)];[contradiction Here|].
destruct(QiG.YQU _ _ _ V)as([msg] & ->).
set(u:=set_var(strlit "msg")(ValWord msg)y)in*.
pose proof(reached_child _ _ _ _ _ _ AtY(dec_run(strlit "msg")One(Yba(strlit "ev")112)_ y(ValWord msg)V eq_refl))as Du.
change(lreach(Seq YUt(snd YxF))u c x)in L3.
destruct(YeD _ _ _ _ _ L3)as[(-> &_)|[Bad|(mid&Guard&L4)]];[contradiction Here|exfalso;exact(YgA _ _ _ _ _ _ Bad Here N1)|].
destruct(Yaoz _ _ Guard)as(-> &_).
pose proof(reached_child _ _ _ _ _ _ Du(seq_right_run _ _ _ _ Guard))as Dr.
change(reached Ybn s(snd YxF)u)in Dr;rewrite S1 in L4,Dr.
destruct(YlP _ _ _ _ _ _ _ L4)as[(-> &_)|(cd&Vc&Sc&L5)];[contradiction Here|].
pose proof(reached_child _ _ _ _ _ _ Dr(dec_run _ _ _ _ _ _ Vc Sc))as Dt.
rewrite S2 in L5,Dt.
set(w0:=set_var(strlit "call_data")cd u)in*.
assert(C0:code w0=Yi)by exact(YP _ _ Code _ _ Dt).
destruct(lexical_marker w0 x(strlit "child_mark")(strlit "scratch_mark")(strlit "scratch_ptr")_ c a(strlit "start_child")C0 ltac:(vm_compute;reflexivity)ltac:(intro Bad;discriminate Bad)L5 Here)as(v1&w1&_&E1&L6&R6).
assert(C1:code w1=Yi)by(rewrite E1;exact C0).
destruct(lexical_marker w1 x(strlit "child_mem_mark")(strlit "frame_mem_mark")(strlit "frame_mem_ptr")_ c a(strlit "start_child")C1 ltac:(vm_compute;reflexivity)ltac:(intro Bad;discriminate Bad)L6 Here)as(v2&w2&_&E2&L7&R7).
exists w2;split;[exact(Yn _ _ _ _ _ _ Dt(Yn _ _ _ _ _ _ R6 R7))|split;[exact L7|]].
split;[|split].
- intros key Member.
assert(Other:framed key YEG=true/\key<>strlit "msg" /\key<>strlit "empty" /\key<>strlit "call_data" /\key<>strlit "child_mark" /\key<>strlit "child_mem_mark").
{ destruct Member as[<-|[<-|[]]];repeat split;discriminate||reflexivity. }
destruct Other as(Fk&K1&K2&K3&K4&K5).
rewrite E2,E1;unfold w0,u;cbn[set_var set_locals locals dec_clock set_clock];rewrite !FLOOKUP_UPDATE.
do 4(destruct(decide _)as[Bad|];[congruence|]).
rewrite(Ybk key YEG Fk y0 y None Clear Logic.I).
unfold y0;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- rewrite E2,E1;exact G.
- intros q Away;rewrite E2,E1;exact(Foot q Away).
Qed.
Theorem message_sizes(v x:S)c a ev sp fp:
mapped v ->FLOOKUP(globals v)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals v)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals v)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
w2n fp<=w2n sp ->w2n sp<=w2n ev ->YH ev ->
lreach message_site v c x ->YN c(strlit "start_child")a ->
forall g0 n0,Ya v(strlit "gas")g0 ->Ya v(strlit "in_size")n0 ->
exists m,Ya x(strlit "cm")m/\Yj x m 40=panSem.Word g0/\Yj x m 96=panSem.Word n0.
Proof.
intros M E Sp Fp Ord Side Fr L Here g0 n0 G0 N0.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
pose proof(Yac _ _ _ _ L)as Visit.
unfold Qs3.child_msg_site,Ybn in L;rewrite Yaox in L.
destruct(YgU _ _ _ _ _ _ _ _ L)as[(-> &_)|(b&ls&rt&val&t&Entry&Body&Shape&Ty&Tail)].
{ cbn in Here;destruct Here as[E0 _];discriminate E0. }
pose proof Entry as(vs&Args&Fn&_);rewrite(proj1 M)in Fn.
destruct(YJa(dec_clock v)vs b ls rt Fn)as(-> &gas&bank&Typed).
set(en:=set_locals ls(dec_clock v))in*.
destruct(YP7 en t fp sp val(proj1 M)Sp Fp Ord Body)as(m& -> &Low&High&Globals).
unfold launch_tail in Tail.
destruct(YeD _ _ _ _ _ Tail)as[(-> &_)|[In|(z&_&In)]].
{ contradiction Here. }
2:{ exfalso;refine(YgA(strlit "start_child")_ _ _ _ _ In Here _);reflexivity. }
destruct(plain_call(Some(None,None)) (strlit "start_child")_ _ _ _ Logic.I In)as(-> & ->).
exists m;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
pose proof(YhAW v vs ls rt g0 G0 Args Fn)as G1.
pose proof(YlCA v vs ls rt n0 N0 Args Fn)as N1.
pose proof(proj1(proj2 Typed))as Value;unfold Ya in G1,Value;fold en in G1;rewrite G1 in Value;injection Value as<-.
destruct(YhAV en t fp sp g0 bank(ValWord m)(proj1 M)Sp Fp Ord Typed Body)as(m1& [= <-] &C40&_).
pose proof Typed as(_&_&_&_&tr&st&ds&Tr&_).
destruct(Yaou en t fp sp g0 bank n0 tr(ValWord m)(proj1 M)Sp Fp Ord Typed N1 Tr Body)as(m2& [= <-] &C96&_).
exact(conj C40 C96).
Qed.
Lemma start_one_pairs(e:S):code e=Yi ->Ya e(strlit "kind")(n2w 1) ->
(reached child_body e YfE(Yju e) ->pairs_ok YfE(Yju e)) ->pairs_ok child_body e.
Proof.
intros C K All.
refine(pairs_lexical[strlit "frame_start"]child_body e C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
assert(St:start_calls c=true).
{ refine(Yw4 _ _ _ _ Here _);unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f;vm_compute;reflexivity. }
destruct(start_walk e x c L St)as[(In&_)|(z&Run&_&Rz&In)].
{ contradiction(prelude_no_call e x c f args K In Here). }
rewrite(proj1(Yap2 e K))in Run;injection Run as<-.
pose proof(YbK _ _ _ _ _ _ _ _ _(Yac _ _ _ _ In)Here En)as Rb.
intros d Rd;exact(All Rz d(Yn _ _ _ _ _ _ Rb Rd)).
Qed.
Theorem generic_pairs(g:S)ev rec sp size gas:mapped g ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->
Ybh g ->Y8 g ->YH ev ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->
Ya g(strlit "gas")gas ->Ya g(strlit "in_size")size ->
(forall z m,reached Ybn g YfE z ->generic_open g z m ev rec ->Yj z m 40=panSem.Word gas ->Yj z m 96=panSem.Word size ->pairs_ok YfE z) ->
pairs_ok Ybn g.
Proof.
intros M Ev Cur Em Ar Fr Sp Side Gas Size All.
pose proof Em as(empty&Empty).
pose proof Ar as(hp&fp&sp0& (Hp&Fp&Sp0) &Ord).
rewrite Sp in Sp0;injection Sp0 as<-.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
pose proof(proj1 Fr)as Floor.
refine(pairs_lexical[strlit "start_child"]Ybn g(proj1 M)ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(generic_walk g x c args ev empty(proj1 M)Ev Empty L Here)as(v&Rv&Lv&Slots&Gv&Foot).
pose proof(path_mapped _ _ _ _ M Rv)as Mv.
 
destruct(generic_slots g x c args ev empty(proj1 M)Ev Empty L Here)as(v2&Rv2&Lv2&Slots2&Gv2&_).
destruct(message_sizes v2 x c args ev sp fp(path_mapped _ _ _ _ M Rv2)ltac:(rewrite Gv2;exact Ev)ltac:(rewrite Gv2;exact Sp)ltac:(rewrite Gv2;exact Fp)ltac:(exact(proj1(proj2(proj2(proj2 Ord)))))Side Fr Lv2 Here gas size
ltac:(unfold Ya;rewrite Slots2 by(left;reflexivity);exact Gas)ltac:(unfold Ya;rewrite Slots2 by(right;left;reflexivity);exact Size))as(m' &Cm' &C40&C96).
pose proof Ord as(_&Fl&Lo&Hi&_).
destruct(message_walk v x c args ev sp fp Mv ltac:(rewrite Gv;exact Ev)ltac:(rewrite Gv;exact Sp)ltac:(rewrite Gv;exact Fp)Hi Side Fr Lv Here)
as(m&Rx&_&Ea&Cm&Low&High&Gx&Addr&Quiet& (Dm0&Dm) &Keep).
unfold Ya in Cm',Cm;rewrite Cm in Cm';injection Cm' as<-.
pose proof(path_mapped _ _ _ _ Mv Rx)as Mx.
destruct(child_binding_call x args b ls rt m Mx Cm Ea En)as(-> &Ce&Ke&Se).
set(e:=set_locals ls(dec_clock x))in*.
pose proof(Yn _ _ _ _ _ _ Rv(YbK _ _ _ _ _ _ _ _ _ Rx Here En))as Re.
apply start_one_pairs;[exact(proj1 Mx)|exact Ke|intro Rz].
refine(All _ m(Yn _ _ _ _ _ _ Re Rz)_ C40 C96).
assert(Loc:forall key,key<>strlit "csnap" ->FLOOKUP(locals(Yju e))key=FLOOKUP(locals e)key).
{ intros key Ne;unfold Yju;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[congruence|reflexivity]. }
assert(Glob:globals(Yju e)=globals g|+ (strlit "scratch_ptr",ValWord m))by(change(globals x=globals g|+ (strlit "scratch_ptr",ValWord m));rewrite Gx,Gv;reflexivity).
assert(Gother:forall key,key<>strlit "scratch_ptr" ->FLOOKUP(globals(Yju e))key=FLOOKUP(globals g)key).
{ intros key Ne;rewrite Glob,FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[congruence|reflexivity]. }
split;[exact Mx|].
split;[unfold Ya;rewrite Loc by discriminate;exact Ce|].
split;[unfold Ya;rewrite Loc by discriminate;exact Ke|].
split.
{ intros key I;destruct(classic(key=strlit "csnap"))as[->|Ne].
- exists(n2w 0);unfold Ya,Yju;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- destruct I as[<-|I];[congruence|destruct(Se key I)as(w&W);exists w;unfold Ya;rewrite(Loc key Ne);exact W]. }
split;[rewrite Gother by discriminate;exact Ev|].
split;[rewrite Gother by discriminate;exact Cur|].
split.
{ exists hp,fp,m;split.
- split;[rewrite Gother by discriminate;exact Hp|split;[rewrite Gother by discriminate;exact Fp|rewrite Glob,FLOOKUP_UPDATE;reflexivity]].
- destruct Ord as(B1&B2&B3&B4&B5&H&F&_).
assert(Align:aligned 3 m=true).
{ apply YLF;rewrite<-(proj2 Mx);exact Dm0. }
unfold YbI;repeat split;assumption||lia. }
split;[exists empty;rewrite Gother by discriminate;exact Empty|].
split;[rewrite Glob,FLOOKUP_UPDATE;reflexivity|].
split;[change(dimword 64)with 18446744073709551616;lia|split;[lia|]].
split;[exact Dm|].
split.
{ intro Q;exact(Quiet(YdF0 g v Q(fun k I=>Slots k(or_intror(or_intror I))))). }
split.
{ intros a0 b0 A B;apply Addr;unfold Ya;rewrite Slots by(unfold YgNN;cbn;auto);assumption. }
split;[exact Gother|].
intros q Small;change(memory x q=memory g q);rewrite Keep by(left;lia);apply Foot.
intros off I E;apply(f_equal w2n)in E;rewrite Yq in E by(change(dimword 64)with 18446744073709551616;cbn in I;intuition lia);lia.
Qed.
Section Pins.
Context(cacheTag:Ygu).
Theorem generic_paid_pairs ws kb X input ctxt s0 k lower(g:S)ev rec sp bs pl rows n bo arr tx log buf msg fence first sender recipient size gas:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start Ybn g ->late_run lower Ybn g ->
Ya9 start ws ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->
Ybh g ->Y8 g ->YH ev ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->
Ydp cacheTag g bs pl rows n bo arr tx log buf msg fence first ws kb X ->
Ybu g bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals g)(strlit "journal")=Some(ValWord log) ->
Ya g(strlit "caller")sender ->Ya g(strlit "to")recipient ->
Ycv bs tx msg fence first g sender ->Ycv bs tx msg fence first g recipient ->
Ya g(strlit "gas")gas ->Ya g(strlit "in_size")size ->w2n size<=2^32 ->w2n gas<=30002500 ->
pairs_ok Ybn g.
Proof.
intros D start builder U P Site Late Work Before After Ev Cur Em Ar Fr Sp Side Bundle Tbl Journal Caller To Sender Recipient Gas Size Fit Cap.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Site)as M.
refine(generic_pairs g ev rec sp size gas M Ev Cur Em Ar Fr Sp Side Gas Size _).
intros z m R(Mz&Cm&Kd&Sc&Ez&Cz&Az&Emz&Pz&Room&Low&Dm&_&Addr&Gother&Keep)C40 C96.
assert(Dz:memaddrs z=memaddrs g)by exact(YbD _ _ _ _ R).
assert(Bz:be z=be g)by exact(reached_byte_order _ _ _ _ R).
destruct(low_frame cacheTag g z bs pl rows n bo arr tx log buf msg fence first ws kb X Dz Bz Gother Keep Before After Tbl Bundle)as(Tz&Bdz&Pass).
destruct(Addr sender recipient Caller To)as(Cs&Cr).
exact(open_site_pairs cacheTag ws kb X input ctxt s0 k lower z m(n2w 1)ev rec bs pl rows n bo arr tx log buf msg fence first sender recipient size gas
D U P(Yn _ _ _ _ _ _ Site R)(late_reached _ _ _ _ _ Late R)Work Before After Cm Kd Sc Ez Cz Az Emz Fr Pz Room Low Bdz Tz
ltac:(rewrite Gother by discriminate;exact Journal)Cs Cr
(YgK g z _ _ _ _ _ sender Pass Sender)(YgK g z _ _ _ _ _ recipient Pass Recipient)C96 C40 Fit Cap).
Qed.
End Pins.
End QdaI.

Module QdaJ.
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
Import alignment.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import Parameters SourceSemantics.
Import HostMemory.

Import Qxg QNP Qb8 QPN QOO QmS Qbi QiE QcXt QdTV.

Import Qmw QCx Q0T QSF Qa6.

Import QOu Qux Q5h QPx QxQ Qh7 QbU Qbh Qf5 QjE Qcu QcXo QDv Qvu Qi8 Qkl Qad Qae QdZ QC2 Q2y QaD QlW Qsk QzX QjP QkQ Qqa Qkd Qau QCd QfW QcRP QRT QnE QcV3 QQ2 QaA QUv Qbbf QcLh QcLf QcLg Qnk QgL QcRI QcRA QcV5 QcV6 QRU QkE.

Import QcXb QbJ QYG Qya QeE QEF QcMh Qsz QbT Qe8 QcRN QcV8 QcOa QhT Qas QcXc QdT0 QdSz QdSv QdSw QdSt QdSo QdSy QdSx QcOK Q8J QcLQ Qk6 QcV7 QcOL QcOO QcOb QcNR QcMY QBY QdT1 QdT2 QZ1 Qhh QBd QH6 QNC QY QU QcMT QVy QDW QaU QgF QQ1 Qbq Qsu Quo Qrk Qcd QcOg QcR5 QcXd Q7G QcXg Qni QcQx QuE Qe7 QpV Qto QfY Qkv Qfb Qb3 Qan QnZ Qbe Qap QaF QaC QbB Qa4 QaL Qab QjZ QqG QvG QoY Qxh Qwq Qwp Qv4 Qwv QBi Qjf Qiv Qe4 QlZ Qaa Qpu QjT Qj1 QkC Qmh QT QaI Qzx Qwi Qct Qgd QeI.

Import QdX QBH QzY Qid Quq QfJ Qef Qb6 Qar Qet QaJ QaX Qb4 QbY Qaj QQ QbP Qkz Qai QJ Qac Qfy QAL QwE Qie Qia QhH Qs6 QxL QeN Qmc QaR QN QG Qd8 QnI QtX Qee Qaf Qao QKx QC1 Qdr QlF QaW Qly Qus QpW QcOH Qkb Qke QyR QC7 Q6A Qaz Quf Qax Qa2 QcR QdSW QdSZ QdSh QdT4 Qo6 QXb Q21 QjF Qlk QbF QdT3 QdTC QdTZ QdTa QdF Q4c QmR Q7r QM1 QJd QD5 Qjh Qel Qwn QyO QEu QU4 QHM QZ Qbz QhY Qkw Qam QhP Qd4 QkT QacM Qbw Qbg Qag QCY Qcg QqH QeF QbsC QyK Qe2 Qbr Qff QcA QeY QnL QoS Qadt QAh QOr Qbs6 QjV Qbs9 Qch QMa Qxf QbsD QbdY QbdX QbdJ Qa53 QaN QbM Qav Qba Qgn Qka QyW QId QdVq QdVr.
Open Scope N_scope.
Import ListNotations.
Import QbsD Qxg Qrm QcId QcXT Qk5 QNd QcaB Qca9 QcaD QcaI Qbs6 QbsP Q2k QdVs QdVt.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Definition bounded_inputs(g:S):=exists size gas,Ya g(strlit "gas")gas/\Ya g(strlit "in_size")size/\w2n size<=2^32/\w2n gas<=30002500.
Lemma start_view(s h:S)ev rec:Yl h=Yl s ->Yay s ev rec ->Yad s ev ->Y8 s ->Ydy s ev ->YlT s ev rec h.
Proof.
intros Eq Ex Buf Ar Al.
refine(YHv s s h ev rec(f_equal(@Yy _)Eq)_).
exact(conj(conj(conj Ex(fun _ _=>eq_refl))(conj Buf Ar))Al).
Qed.
Lemma same_spendable(s h:S)ev:Yl h=Yl s ->spendable h ev=spendable s ev.
Proof. intro Eq;unfold spendable,Ybi,Yj;now rewrite(f_equal(@memory 64 _)Eq:memory h=memory s). Qed.
Theorem paid_inputs op(start s h:S)ev rec c x args b ls rt:(op=241 \/op=242) ->mapped start ->reached QG.entry_call start(Yh(Yaz op))h ->
Yl h=Yl s ->YH ev ->w2n rec+104<=w2n ev ->Yay s ev rec ->Yad s ev ->Y8 s ->Ydy s ev ->
spendable s ev<=30000002 ->YifO h(Yaz op)ev rec ->
(forall o node a0,YN node(strlit "get_account")a0 ->Y6w(YeA op)h o ev rec node(strlit "get_account")a0) ->
lreach(Yh(Yaz op))h c x ->YN c(strlit "generic_call")args ->QJ.entry_call x(strlit "generic_call")args b ls rt ->
bounded_inputs(set_locals ls(dec_clock x)).
Proof.
intros Op M At Eq Fr Gap Ex Buf Ar Al Cap Writes Getter L Here Enter.
pose proof(path_mapped _ _ _ _ M At)as Mh.
assert(Op4:call_op op)by(unfold call_op;tauto).
destruct(YlCX op h c x args Op4 L Here)as(pay&v&tgt&Path&Lv&Shape).
pose proof(start_view s h ev rec Eq Ex Buf Ar Al)as View.
destruct(YlCZ op s h v tgt ev rec Op4 Mh Fr Gap View ltac:(rewrite(same_spendable s h ev Eq);exact Cap)Path)as(i&j&m&n&Size&Fit).
destruct(YlCV pay v c x args b ls rt i j m n Shape(YP _ _(proj1 Mh)_ _(cut_path_reaches _ _ _ _ _ Path))Size Lv Here Enter)as(gas&Fv&_&Gas&Len).
assert(Path':caller_path YbX tgt v(Yh(Yaz op))h).
{ replace YbX with(YlCL op)by(destruct Op as[->| ->];reflexivity);exact Path. }
destruct(YifX s h start op ev rec v tgt Op Eq Buf Ar M At Fr Gap Ex Writes Getter Al Path')as(_&a0&b0&c0&d0&gas' &_&Fv' &Paid).
rewrite Fv in Fv';injection Fv' as<-.
exists(Yhy i j m n),gas;split;[exact Gas|split;[exact Len|split;[exact Fit|lia]]].
Qed.
Theorem quiet_inputs op(start s h:S)ev rec c x args b ls rt:(op=244 \/op=250) ->mapped start ->reached QG.entry_call start(Yh(Yaz op))h ->
mapped s ->Yl h=Yl s ->YH ev ->w2n rec+104<=w2n ev ->Yay s ev rec ->Yad s ev ->Y8 s ->Ydy s ev ->
spendable s ev<=30000002 ->YifF h(Yaz op)ev rec ->
lreach(Yh(Yaz op))h c x ->YN c(strlit "generic_call")args ->QJ.entry_call x(strlit "generic_call")args b ls rt ->
bounded_inputs(set_locals ls(dec_clock x)).
Proof.
intros Op M At Ms Eq Fr Gap Ex Buf Ar Al Cap Writes L Here Enter.
pose proof(path_mapped _ _ _ _ M At)as Mh.
assert(Op4:call_op op)by(unfold call_op;tauto).
destruct(YlCX op h c x args Op4 L Here)as(pay&v&tgt&Path&Lv&Shape).
pose proof(start_view s h ev rec Eq Ex Buf Ar Al)as View.
destruct(YlCZ op s h v tgt ev rec Op4 Mh Fr Gap View ltac:(rewrite(same_spendable s h ev Eq);exact Cap)Path)as(i&j&m&n&Size&Fit).
destruct(YlCV pay v c x args b ls rt i j m n Shape(YP _ _(proj1 Mh)_ _(cut_path_reaches _ _ _ _ _ Path))Size Lv Here Enter)as(gas&_&Fx&Gas&Len).
assert(Start:caller_path Yg6(Y38(Yh(Yaz op)))x(Yh(Yaz op))h).
{ assert(Which:exists d,op=quiet_op d)by(destruct Op as[->| ->];[exists true|exists false];reflexivity).
destruct Which as(d& ->).
destruct(Yl5F d)as(Cut&N1&Free&_).
destruct(cut_state(YnZ[strlit "generic_call"])Yg6 ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)(Yh(Yaz(quiet_op d)))_ h c x Cut Free
(Yw4[strlit "generic_call"]_ _ _ Here eq_refl)L)as(w&pre&In&Cp&_).
destruct(YgU _ _ _ _ _ _ _ _ In)as[(-> & ->)|(b0&l0&r0&val&t&_&_&_&_&Tail)].
- destruct d;exact Cp.
- exfalso;exact(YgA _ _ _ _ _ _ Tail Here N1). }
assert(Before:forall y,caller_path Ytk(request_site(YNQ(Yh(Yaz op))))y(Yh(Yaz op))h ->YlT s ev rec y/\spendable y ev+2<=spendable s ev).
{ intros y Py;destruct(YifJ s h op ev rec y Op Eq Buf Ar Ms Fr Gap Ex Writes Al Py)as(V&P);split;[exact V|lia]. }
pose proof(YlCH start s h x op ev rec gas Op M At Fr Gap
Before Start Fx)as Paid.
exists(Yhy i j m n),gas;split;[exact Gas|split;[exact Len|split;[exact Fit|lia]]].
Qed.
End QdaJ.

Module QdaK.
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
Import alignment.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import Parameters SourceSemantics.
Import HostMemory.

Import Qxg QNP Qb8 QPN QOO QmS Qbi QiE QcXt QdTV.

Import Qmw QCx Q0T QSF Qa6.

Import QOu Qux Q5h QPx QxQ Qh7 QbU Qbh Qf5 QjE Qcu Qbw QcXo QDv Qvu Qi8 Qkl Qad Qae QdZ QC2 Q2y QOr QaD QlW Qch Qsk QzX QjP Qka QkQ Qqa Qkd Qau QCd QaN QfW QcRP QRT QnE QcV3 QQ2 QaA QUv Qbbf QcLh QcLf QcLg Qnk QgL QcRI QcRA QcV5 QcV6 QRU QkE.

Import QcXb QbJ QYG Qya QeE QEF QcMh Qsz QbT Qe8 QcRN QcV8 QcOa QhT Qas QcXc QdT0 QdSz QdSv QdSw QdSt QdSo QdSy QdSx QyK QcOK Q8J QcLQ Qk6 Qbr QcV7 QcOL QcOO QcOb QcNR QcMY QBY QdT1 QdT2 QZ1 Qhh QBd QH6 QNC QY QU QcMT QVy QDW QaU QgF QQ1 Qbq Qsu Quo Qrk Qcg Qcd QcOg QcR5 QcXd Q7G QcXg Qni QcQx QuE Qe7 QpV Qto QfY Qkv Qfb Qb3 Qan QnZ Qbe Qap QaF QaC QbB Qa4 QaL Qab QjZ QqG Qag QvG QoY Qxh Qwq Qwp Qv4 Qwv QBi Qjf Qiv Qe4 QlZ Qaa Qpu QjT Qj1 QkC Qmh QT QaI Qzx Qwi Qct Qgd QeI.

Import QdX QBH QzY Qid Quq QfJ Qef Qb6 Qar Qet QcA QaJ QaX Qb4 QbY QbM Qaj QQ QbP Qkz Qai QJ Qac Qfy QAL QwE Qie Qia QhH Qs6 QxL QeN Qmc QaR QN QG Qd8 QnI QtX Qav Qee Qaf Qao QKx QC1 Qdr QlF QaW Qly Qus QpW QcOH Qkb Qke QyR QC7 Q6A Qaz Quf Qax Qa2 QcR QdSW QdSZ QdSh QdT4 Qo6 QXb Q21 QjF Qlk QbF QdT3 QdTC QdTZ QdTa QdF Q4c QmR Q7r QM1 QJd QD5 QjV Qjh Qel Qbg Qwn QyW QyO QEu QU4.
Open Scope N_scope.
Import ListNotations.
Import Q5w QcaL QcaD QbsD Qxg Qff Qgn QId QdaF QdaJ QdZw.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Section TrackCache.
Context(cacheTag:Ygu).
Theorem paid_pairs input ctxt s0 k lower(s u h:S)op ev rec tail root stack l bs pl rows n bo arr tx log buf msg fence first ws kb X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->reached YA s(Yh(Yaz op))h ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(YA,s)=(None,u) ->lower<=clock u ->(op=241 \/op=242) ->Yl h=Yl s ->
Ya9 start ws ->w2n(YE bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
mapped s ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->
let Layout:=fun x=>Ydp cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in
Layout s ->Yad s ev ->Y8 s ->
let builder:=BuilderKeyBuffer buf in
YfY s bs pl rows n bo arr tx log builder msg fence first ->Ybg s ev msg ->
YbT s msg 152 ->YbT s msg 160 ->
YcB bs tx msg fence first s ev ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->YDS s tx ->
Ydy s ev ->spendable s ev<=30000002 ->
(forall g sp sender recipient size gas,
reached QG.entry_call start Ybn g ->(forall r t,evaluate(Ybn,g)=(r,t) ->lower<=clock t) ->
FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->
Ybh g ->Y8 g ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->
Layout g ->Ybu g bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals g)(strlit "journal")=Some(ValWord log) ->
Ya g(strlit "caller")sender ->Ya g(strlit "to")recipient ->
Ycv bs tx msg fence first g sender ->Ycv bs tx msg fence first g recipient ->
Ya g(strlit "gas")gas ->Ya g(strlit "in_size")size ->w2n size<=2^32 ->w2n gas<=30002500 ->
pairs_ok Ybn g) ->
pairs_ok(Yh(Yaz op))h.
Proof.
intros D start Site Hit U P Body Low Op Eq Work KeyGap Before After Ms N Inv Layout Seed Buf Arena builder Lay Links W1 W2 Targ Journal Lk Al Cap Leaf.
pose proof(proj1 Inv)as Ex.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
pose proof(f_equal(@Yy HostMemory.HostMemory)Eq:Yy h=Yy s)as MG.
pose proof(YUT cacheTag s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Seed)as RM.
set(f0:=Yaz op)in*.
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)
by(unfold f0;destruct Op as[->| ->];[left|right];reflexivity).
refine(pairs_lexical[strlit "generic_call"](Yh f0)h(proj1 Mh)_ _).
{ destruct Kind as[->| ->];vm_compute;reflexivity. }
intros f c caller args b ls rt Nm L Here Enter.
unfold named in Nm;cbn[existsb]in Nm;apply orb_true_iff in Nm as[Nm|Nm];[|discriminate Nm];apply bool_decide_spec in Nm;subst f.
destruct(paid_inputs op start s h ev rec c caller args b ls rt Op(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D))(Yn _ _ _ _ _ _ Site Hit)Eq Fr Gap Ex Buf Arena Al Cap
(Yifa input ctxt s0 k lower s u h op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Hit Body Low Op Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ)
(fun o node a0 Here0=>YiYg o input ctxt s0 k lower s u h op ev rec bs pl rows n bo arr tx log builder msg fence first node(strlit "get_account")a0
D U P Site Hit Body Low Op Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ(or_intror(or_introl eq_refl))ltac:(discriminate 1)Here0)
L Here Enter)as(size&gas&Gas&Size&Fit&Few).
destruct(paid_site op h c caller args b ls rt Op Mh L Here Enter)as(-> &tgt&v&pre&Path&Prefix&Data&Same0&Args).
set(en:=set_locals ls(dec_clock caller))in*.
assert(Reach:reached(Yh f0)h Ybn en)by exact(YbK _ _ _ _ _ _ _ _ _(Yac _ _ _ _ L)Here Enter).
pose proof(Yn _ _ _ _ _ _ Hit Reach)as At.
assert(Pfx:forall h1 pre1,reached YA s(Yh f0)h1 ->Yl h1=Yl s ->evaluate(before_mark YbX(Yh f0),h1)=(None,pre1) ->
rjbL h1 ev rec pre1/\Layout pre1/\Ybu pre1 bs pl rows n bo arr tx log builder msg fence first).
{ intros h1 pre1 Hit1 Eq1 Run1.
pose proof(f_equal(@Yy HostMemory.HostMemory)Eq1:Yy h1=Yy s)as MG1.
assert(Ah:Y8 h1)by(unfold Y8,YaL;rewrite(f_equal snd MG1:globals h1=globals s);exact Arena).
pose proof(prefix_call cacheTag input ctxt s0 k lower s u h1 op ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X
D Site Hit1 U P Body Low Op Eq1 Work KeyGap Before After Ms Fr Gap Ex Seed Buf Arena RM Lay Links W1 W2 Targ)as Wr.
destruct(paid_links_prefix cacheTag h1 ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X f0 pre1 None Kind
(path_mapped _ _ _ _ Ms Hit1)Fr Gap(Yer s h1 ev rec MG1 Ex)Before After
(Yen s h1 ev MG1 Buf)Ah
(pinned_frame cacheTag s h1 bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Eq1 Seed)
Wr(Yl4f s h1 tx Lk MG1(f_equal(@memaddrs 64 _)Eq1)(f_equal(@be 64 _)Eq1))Run1 Logic.I)as(Live&Q&_&_&LkP).
destruct(Yl5A input ctxt s0 k lower s u h1 op ev rec bs pl rows n bo arr tx log builder msg fence first pre1
D U P Site Hit1 Body Low Op(path_mapped _ _ _ _ Ms Hit1)Eq1 Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ Journal Run1)as(_&Ix1&_).
exact(conj Live(conj Q(Yl4i cacheTag pre1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q Ix1 LkP))). }
destruct(Pfx h pre Hit Eq Prefix)as(Live&Q&_).
assert(Time:lower<=clock pre).
{ destruct(evaluate(tgt,v))as[flag last]eqn:E.
pose proof(Ya6 _ _ _ _ _ _ _ _(Yn _ _ _ _ _ _ Hit(cut_path_reaches _ _ _ _ _ Path))Body E)as T.
pose proof(evaluate_clock _ _ _ _ E)as Final.
destruct(YAY _ _ _ _ _ Path)as(w&RunW&Lw).
rewrite Prefix in RunW;injection RunW as<-;lia. }
destruct(Yl5B input ctxt s0 k lower s u op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Op Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ Journal
(fun h1 Hit1 Eq1 pre1 Run1 _=>ex_intro _ bs(ex_intro _ pl(ex_intro _ rows(ex_intro _ n(ex_intro _ bo(ex_intro _ arr(ex_intro _ tx(ex_intro _ log
(ex_intro _ builder(ex_intro _ msg(ex_intro _ fence(ex_intro _ first(proj2(proj2(Pfx h1 pre1 Hit1 Eq1 Run1)))))))))))))))
h Hit Eq pre Prefix Time)as(Tables&Log&Key).
pose proof(eq_trans Same0(eq_sym Data):Yy en=Yy pre)as Same.

assert(Ev:YF h ev)by(unfold YF;rewrite(f_equal(@globals _ _)Eq:globals h=globals s);exact(proj1(proj1 Ex))).
destruct(YXM h pre v en ev f0 tgt bs tx msg fence first Kind Mh Fr Ev Path Data Args Key)
as(sender&recipient&From&Toward&Sender&Recipient).
destruct(evaluate_invariants _ _ _ _ Prefix)as(D0&_&B&_).
assert(Dom:memaddrs en=memaddrs pre)by(rewrite D0;exact(YbD _ _ _ _ Reach)).
assert(Byte:be en=be pre)by(rewrite B;exact(reached_byte_order _ _ _ _ Reach)).
assert(Pass:forall addr,Ycv bs tx msg fence first pre addr ->Ycv bs tx msg fence first en addr).
{ intros addr[K|K];[now left|right].
refine(Yb9 pre en bs tx msg fence first addr _ K).
intros owns R.
refine(YiS pre en bs tx msg fence first owns R _ _ _ _).
- exact Dom.
- exact Byte.
- intros key _;now rewrite(f_equal snd Same:globals en=globals pre).
- intros q _;now rewrite(f_equal fst Same:memory en=memory pre). }
pose proof Live as((Exp&_) &_&Ga).
pose proof(Yer pre en ev rec Same Exp)as St.
pose proof St as((Aev&Cur&Em&Pl) &_).
destruct Pl as(b0&sp0&cap&fp&top&_&_&_&_&_&_&_&Sp&_&_&_&Top).
refine(Leaf en top sender recipient size gas(Yn _ _ _ _ _ _ Site At)_ Aev Cur Em _ Sp Top _
(Yel pre en _ _ _ _ _ _ _ _ _ _ _ _ Same Dom Byte Tables)_ From Toward(Pass _ Sender)(Pass _ Recipient)Gas Size Fit Few).
- intros r z Rn;exact(N.le_trans _ _ _ Low(Ya6 _ _ _ _ _ _ _ _ At Body Rn)).
- unfold Y8,YaL;rewrite(f_equal snd Same:globals en=globals pre);exact Ga.
- refine(Yyp cacheTag pre en bs pl rows n bo arr tx log buf msg fence first ws kb X Before After _ Q).
refine(conj(f_equal snd Same)(conj Dom(conj Byte _)));intros;now rewrite(f_equal fst Same:memory en=memory pre).
- now rewrite(f_equal snd Same:globals en=globals pre).
Qed.
End TrackCache.
End QdaK.

Module QdaL.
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
Import SourceSemantics.
Import ffi.
Import Base.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import pan_commonProps.


Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QuE Qdr QpV Qto Qef Qb6 Qkv Qfb Qb3 Qet QnZ Qap QbY QbM QbP QjZ Qkz QqG Qfy QvG QoY Qxh Qwq Qwp Qv4 Qwv QBi QlZ QhH QnI Qpu QjT Qmh.


Import Qzx Qwi.

Import Qgd QeI QdF QdX Qlk QjF Qo6 QBH Qv8 QlD QrG QfT Qm7 Qia QrH.
Import BBCopy QaM.
Import Qaa Qac Qe7 Qvd Qr3 QuN QrT Qfn QaA QeC QfY QiF Qdg Qar Qb8 QhB Qd1 QU QdC Qh0 Qan QaJ QaX Qbe QaF QoH Qa4 QQ QaL Qcm Qai Qcu Qer Qew QdK QJ Qag QtQ QuG Qra Qov Qmq Qp7 Qjf Qiv Qso Qlg QqW QuQ Qu8 Qtx Qj1 QkC QkK QcJ Qcf Qcy QaR QN QhQ QG Qba Qaz Qct QtO Qe4 Qsv QfA Qq6 QdD Qie QrS Qlq QuV QrB Qae Qaj QjL Qga Qhl QbB Qab QT QaI Qrz QqX Qvj QuK Qvi QpS QuH QrU QaC Qr9 Qvm QcO Qkt QkO.




Import Qae Qap QiP QfN Qu6 Qma Qj6 Qji.


Import Qa2 QgC QeC Qa0 Qeg Qcx Qd1 QaD QkG QbH QaY QkB QbC Qk8 Qix Qnm QlQ Qh0 Qct QmT Qpk QmO QcJ Qkq Qqc QuU QdD Qwu Qwx Qq9 Qy1 QyT QoM QlB Qpj Qw6 QyF QAj QwA Qlg Qv0 Qlq QsR QkO QuI Quv Qur Qut QxM QaM Qaz Qrf Qtq QsA Qtg QaC Qtp Qtu QsY Qsf Qtk QoP Qtj.

Import Qtt.

Import QU.



Import Qbm.

Import Qbe Qnt Qcz QcO QlT Qo3 Qlc QkM Qi7 QiR Qnz Qlx QdL QgF Qcg QdB Qng QpA Qad Qme Qrn Qbj QoC Qpz Qan QrK Qi4 QiF QfY Qba Qqj Qfv Qse Qcu Qok QbB Qc4 Qa4 Qak Qi5 Qju Qne QcL Qcd QcE Qbk Qa9 QaB Qmz QcQ Qdm QaT Qkv QfV Qtd QjL Qga.

Import QrL QY QT Qah QbZ Qda Qci QdO Qd9 Qd3 Qce Qjt QZ QlN QjU QaF QmU QqQ Qiy QoB Qq5 QbI QaU QbT QaL Qns Qdk Qk1 Qab QaE Qbn QgI Qpo Qer Qj4 QdG QpQ Qew QqT Qeh Qj3 Qaf QdK Ql9 Qiu Qb7 QmD Qcy Qaa Qat QkT Qp3 QlL Qgy Qjy Qq0 Qam Qay QjH Qe7 Qk0 Qjj QtI Qdg Qau Qb3 Qs2 Qua QjM QvK Qu7 QpI Qil Qjk Quk Qvh Qvc QtU QvM QvO QvR Qrt.
Import QrQ Qe4 QtJ QoF QnX QhA QoI BBPc QrY BBJump BBSwap Qr8 Qsa Qsb Qrv Qqk BBCopy QqV QfA Qff Qcf Qh9 QkA QvY QvZ.
Import Qxc Qzp Qv5 Qwa Qv1 Qm8 QkR Qny Qt5 Qnp Qn2 Qhl Qyt Qcn Qmh QwU Qik Qln QnW Qax QcR Qo6 QeM QeO Qfm QiJ Qij Qde Qh3 Qdh QpG Qcm QAc Qzy QBq QAl QAg QBm Qyv QjF Qlk QzY Qdr Qid QfJ Qef Qb6 Qar Qet QcA QaJ QaX Qb4 QbY QbM Qaj QQ QbP Qkz Qai QJ Qac Qfy QAL QwE Qie Qia QhH Qs6 QxL QeN Qmc QaR QN QG Qd8 QnI QtX Qav QmR Qas QyB Qee QlF Qly Qus QdX QdH Qk6 QaV Qzq QyO Qf5 Quq Qb8 QiE QbF QdF QEu QId QD7.
Open Scope N_scope.
Import Qff Qgn QZx QdaF QdaI QdaK QdZw.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem paid_round_pairs op input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
YqU start x bs pl rows n bo arr tx log buf msg fence first floor ->
(forall ev rec tail,YaK x ev rec tail ->YkZ bs tx msg fence first x ev) ->
reached QG.entry_call start YA s ->Yl s=Yl x ->
late_run lower YA s ->fst(evaluate(YA,s))=None ->
(forall ev,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Ydy s ev/\spendable s ev<=30000002) ->(op=241 \/op=242) ->
reached YA s(Yh(Yaz op))h ->Yl h=Yl s ->pairs_ok(Yh(Yaz op))h.
Proof.
intros D start U Prior(Geo&Bank&Keys& (Full&Stack&Owned&Order) &Journal0&Store)Target Site Begin Late Done Meter Op Hit Eq.
pose proof Bank as(ev&rec&tail&root&stack&Exec&Nest&Spill&_&_&Bf&_).
pose proof Journal0 as(Runtime0&_&Before&After& (e&rr&aa&ak&_&_&_&L0) &Core0&Links0&Names0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
assert(Eg:globals s=globals x)by exact(f_equal(@globals 64 _)Begin).
assert(Em:memory s=memory x)by exact(f_equal(@memory 64 _)Begin).
pose proof L0 as(Start0&Runtime1& (hq&Rows0) &Child0).
pose proof(proj1 Exec)as(Ev&Cur&_).
assert(e=ev)as ->by(pose proof(proj1 Start0)as E0;unfold YF in E0,Ev;rewrite E0 in Ev;now injection Ev).
assert(rr=rec)as ->by(pose proof(proj1(proj2 Start0))as E0;rewrite E0 in Cur;now injection Cur).
assert(Chain:YaK x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(Yhg x s root stack ev rec tail l Nest(f_equal(@Yy _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:Yad s ev)by(change(Yad(Yl s)ev);rewrite Begin;exact Bf).
pose proof(Yh2 bs pl rows n bo arr tx log buf msg fence first x s _ Begin(Store ev rec tail Chain))as Old.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YfT bs tx msg fence first x s ev Begin(Target ev rec tail Chain))as Ta.
pose proof(Yia start x bs tx msg fence first Full Stack Owned)as(AllRes&Logs).
pose proof(Yko x s bs tx msg fence first _ Em Eg(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.
 
assert(Runtime:Yam s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(YpJ s bs pl rows n bo arr tx log buf msg fence first _ Old). }
assert(Core:YoK s)by exact(Yqz x s Begin Core0).
assert(Links:Yaw s)by exact(Yce x s Begin Links0).
pose proof Runtime as(hp&old&fresh&warm&Ptr&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(Yk5 input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D Site(Yh7 s _ _ _ _ _ _ _ _ _ _ _ _ Runtime Core))as Layout.
assert(Ca:YaK s ev rec tail).
{ unfold YaK;rewrite Eg;exact(conj Ev(conj Cur(Yip x s ev rec _ Em Spill))). }
assert(Reads:YbW s bs tx).
{ destruct Core as(b1&t1&B1&T1&_&Rd);rewrite Bs in B1;injection B1 as<-;rewrite Ts in T1;injection T1 as<-;exact Rd. }
destruct(Links bs tx Bs Ts)as(Tf&Tl&_).
assert(Indexed:Ybu s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(conj Runtime(conj Reads(conj Tf Tl))).
assert(Jn:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite Eg;exact(proj1 Names0)).
assert(Ls:YgT s ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak).
{ exact(Yil x s ev rec _ _ _ _ _ _ _ _ _ _ _ _ _ _ Begin L0). }
 
destruct(Yjt input ctxt s0 k s D Site)as(block&kb&_&_&_&Key&_).
destruct(YmF input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)
as(_&ws&prior&_&Work&_&_&_&Cache&_).
assert(OwnerS:exists own,Y7 s bs tx msg fence first own/\
forall p r,List.In(p,r)(cons(ev,rec)tail) ->forall b len,YcI s p b len ->own b len/\w2n msg+176<=w2n b).
{ destruct Owned as(regions&Owner&All).
exists regions;split;[exact(Ya1 x s bs tx msg fence first Begin regions Owner)|].
intros p r I b len Item.
change(YcI(Yl s)p b len)in Item;rewrite Begin in Item.
exact(conj(All ev rec tail Chain p r I b len Item)(Stack ev rec tail Chain p r I b len Item)). }
destruct(YIT s bs pl rows n bo arr tx log buf msg fence first _ ws prior kb Old OwnerS Res ltac:(lia)Cache)
as(Reg0&item&address&inner&Place&Gaps&Loc&High&Rows&Sep).
destruct(evaluate(YA,s))as[ow u]eqn:Run;cbn[fst]in Done;subst ow.
destruct(Meter ev(eq_trans(f_equal(fun m=>FLOOKUP m(strlit "ev"))Eg)Ev))as(Al&Cap).
pose proof(Late _ _ Run)as Low.
pose proof(evaluate_clock _ _ _ _ Run)as Less.
assert(Base:base_addr start=n2w sourceBase)by(unfold start;cbn[base_addr set_clock];rewrite(Yae _ _ _ D);reflexivity).
pose proof(YyG start s lower M Base U Prior Site ltac:(lia))as Arena.
pose proof Runtime as(_&_&_&_&_&_&_&Fit0&_).
pose proof(Yy4 input ctxt s0 k s bs tx log D M Site Bs Ts Jn Fit0)as KeyGap.
pose proof Ls as(_&_&Child&Wl).
pose proof(Ybp s ev 168)as C1;pose proof(Ybp s msg 152)as C2.
destruct(Child)as(floor0&Access).
destruct(YCf s floor0 ev aa ak msg Access Wl)as(W1&W2).
refine(paid_pairs(item,(0,address))input ctxt s0 k lower s u h op ev rec tail root stack l bs pl rows n bo arr tx log buf msg fence first ws kb(YnQ s((ev,rec)::tail))
D Site Hit U Prior Run Low Op Eq Work KeyGap Before After(path_mapped _ _ _ _ M Site)Nest X _ Buf Arena Layout Wl W1 W2 Ta Jn
(Yl4g s _ _ _ _ _ _ _ _ _ _ _ _ Indexed)Al Cap _).
2:{ intros g sp sender recipient size gas Rg Tg Ge Gc Gm Ga Gs Gt Gp Gi Gj Gf Gto K1 K2 Y1 Y2 Y3 Y4.
exact(generic_paid_pairs(item,(0,address))ws kb(YnQ s((ev,rec)::tail))input ctxt s0 k lower g ev rec sp bs pl rows n bo arr tx log buf msg fence first sender recipient size gas
D U Prior Rg Tg Work Before After Ge Gc Gm Ga(proj1(proj1(YaM _ _ _ Nest)))Gs Gt Gp Gi Gj Gf Gto K1 K2 Y1 Y2 Y3 Y4). }
split;[exact Reg0|].
exists item,address,inner.
refine(conj Place(conj Gaps(conj Loc(conj High(conj _(conj Sep(conj eq_refl eq_refl))))))).
unfold Yse;cbn[fst snd];rewrite N.max_0_r;exact Rows.
Qed.
End QdaL.

Module QdaM.
Import byte.
Import QjA QOL QOk Qiz Qag QoY QMb QDo QuE QvG QLy QhT QaV QpP QdP Qax Qbq Qbg QEh QeC QDX QPG QKq QgZ Qau QaT Qa9 QxE Qca Qbk QaU Qa8 Qc8 QdW QdG QzM Qs5 QN8 QaR Qaq Qaz Qby QmR Qk6 Qas QmE QOE QGf QPw QNc QMc QcA QcZ QiU Qgp QoQ QiT Qkg Qxm QjU QxW QQP Qbp Qux Qdr QOM QPq QON QQ0 QI0 Qtz Qar Qda Qjt QbF QaC QbI QAU Qcd QPv QC1 QRz Qni QRA QRB QRw QRC QhH QaW Quf QNa QOo Qbo QRO QRj Qah Qci QcR QxJ QJk Qaf Qmi Qa3 Qmp Qao QaK QaG Qa2 Qqy Qvu QB2 QFa Qav QyW QSm QjF Qlk Q2q Qqa Qk4 QO1 Q2R.
Import Qs3 QaN QcI MessageFields Qaw Qbn Qa7 QeJ Qa6 Qat QaE QpC Qgl.
Import Qak Qa1.
Import asm.
Import Classical.
Import HostMemory.
Import QME Qhh Qya QQQ QBd QRy QPc QN7 QBY Qef Qb6 QeE QY Qke QQG QIG QEF QQA QSh QyR Qb3 Qan QaJ Qbh QaF Qaj Qu4 Qm5 Qkb QbT Qab QA1 Qai QJ Qac QC7 Qaa QmS QkE QdF QG Qad Qbi Qae.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panProps.
Import Ast.
Import QT QN QU QaD QbL QTP Qvk QTX QUe QTY QTZ.
Import Base.
Import words alignment.
Import lemmas.
Import panSem.
Import SourceSemantics Parameters.
Import Qap QQ QZ QRW Qog Ql5 Qkl QaP QkQ Qup QnE QjV Qjh QtD QqM QMT Qq7 QFn QxI QAe Qgu QkY QoA QPp QM6 QoU Qj3 QHM.

Import QtD QqM QMT Qq7 QFn QxI QAe Qgu QkY QoA QPp QM6 QoU Qj3 Q37 QdVx QdaI QdVm Qbsb Qbsa Qa59 QHM QD7 QdaF QdaG QdaH QdZw.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Theorem quiet_prologue_pairs(en:S)ev msg n gas:code en=Yi ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->
memaddrs en(ev+n2w 112)%w ->Yj en ev 112=panSem.Word msg ->memaddrs en(msg+n2w 136)%w ->Yiw en msg ->
Yj en msg 96=panSem.Word n ->Yj en ev 64=panSem.Word gas ->w2n n<=2^32 ->w2n gas<=30002500 ->pairs_ok prologue en.
Proof.
intros C Ev D Cell Dm Quiet N G Fit Cap.
refine(prologue_pairs en ev msg n gas C Ev Cell N G Fit Cap _).
intros a _ site f caller args b ls rt o t Name At Here _ _ _;exfalso;destruct Name as[->| ->].
- exact(Yhsu en caller site args ev msg C Ev D Cell Dm Quiet At Here).
- exact(YlCc en caller site args ev msg C Ev D Cell Dm Quiet At Here).
Qed.
Theorem open_quiet_pairs(z:S)m kd ev rec size gas:mapped z ->Ya z(strlit "cm")m ->Ya z(strlit "kind")kd ->YiP z(strlit "csnap"::YfD) ->
FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->
Y8 z ->Ybh z ->YH ev ->FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->w2n m<=w2n ev ->
memaddrs z(m+n2w 136)%w ->Yiw z m ->
Yj z m 96=panSem.Word size ->Yj z m 40=panSem.Word gas ->w2n size<=2^32 ->w2n gas<=30002500 ->pairs_ok YfE z.
Proof.
intros M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Before Dm(flag&Flag&Q)Size Gas Fit Cap.
refine(open_pairs z m kd ev rec M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Before _).
intros p child R(Mp&Act&Fc&Link&Upper&_) (entry&cr&_&_&_&_&_&_&_&_&G64).
assert(D:memaddrs p=memaddrs z)by exact(YbD _ _ _ _ R).
assert(Cells:forall i,i<176 ->Yj p m i=Yj z m i).
{ intros i I;unfold Yj;apply Upper;rewrite Yq by lia;lia. }
refine(quiet_prologue_pairs p child m size gas(proj1 Mp)Act _ Link ltac:(rewrite D;exact Dm)_(eq_trans(Cells 96 ltac:(lia))Size)(eq_trans G64 Gas)Fit Cap).
{ exact(Yg1P p child Mp Fc 112 ltac:(lia)ltac:(reflexivity)). }
exists flag;split;[exact(eq_trans(Cells 136 ltac:(lia))Flag)|].
destruct Q as[->|Q];[now left|right].
rewrite D;refine(eq_trans(quad_same _ _ _ _ _ _ _)Q).
intros j J;rewrite<-WORD_ADD_ASSOC,word_add_n2w;apply Upper;rewrite Yq by lia;lia.
Qed.
Theorem generic_quiet_pairs(g:S)ev rec sp size gas:mapped g ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->
Ybh g ->Y8 g ->YH ev ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->Yl7 g ->
Ya g(strlit "gas")gas ->Ya g(strlit "in_size")size ->w2n size<=2^32 ->w2n gas<=30002500 ->pairs_ok Ybn g.
Proof.
intros M Ev Cur Em Ar Fr Sp Side Q Gas Size Fit Cap.
refine(generic_pairs g ev rec sp size gas M Ev Cur Em Ar Fr Sp Side Gas Size _).
intros z m _(Mz&Cm&Kd&Sc&Ez&Cz&Az&Emz&Pz&Room&Low&Dm&Qz&_)C40 C96.
exact(open_quiet_pairs z m(n2w 1)ev rec size gas Mz Cm Kd Sc Ez Cz Az Emz Fr Pz Room Low Dm(Qz Q)C96 C40 Fit Cap).
Qed.
End QdaM.

Module QdaN.
Import byte.
Import QjA QOL QOk Qiz QMb QDo QLy QhT QpP QdP Qbq Qbg QEh QDX QPG QKq QgZ QxE Qca Qa8 Qc8 QdW QzM Qs5 QN8 Qaq Qby QmE QOE QGf QPw QNc QMc QcZ QiU Qgp QoQ QiT Qkg Qxm QxW QQP Qbp QOM QPq QON QQ0 QI0 Qtz QbF QAU QPv QC1 QRz Qni QRA QRB QRw QRC QaW Quf QNa QOo Qbo QRO QRj QxJ QJk Qmi Qa3 Qmp Qao QaK QaG Qqy Qvu QB2.
Import QFa QSm Q2q Qqa Qk4 QO1 Q2R Qs3 QcI MessageFields.
Import Qaw Qa7 QeJ Qa6 QpC Qgl Qa1 QME Qya QQQ QBd QRy QPc QN7 QBY QeE Qke QQG QIG QEF QQA QSh QyR Qu4 Qm5 Qkb QA1 QC7 QbL QTP Qvk QTX QUe QTY QTZ QRW Qog Ql5 QaP QkQ Qup Qjh QtD QqM Qq7 QFn QxI QAe Qgu QkY QoA QPp QM6 QoU Q37 QbK Qiq QQ4 Qdo QfM QJ8 QQH QaN Qbr QbU QfI Qbu Qgs QaZ QuA Qbz QeY QNd QGw QhL QMT QnE Qux Qhh Qxg QNP QM1 Qka Qbh Qf5 Qrk QPN Qwn QDv QOO QmS Qkl Qbi QiE.
Import string.
Import mlstring.
Import panLang.
Import ffi.
Import Base.
Import extra.
Import GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import finite_map alist.
Import panProps.
Import words alignment.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SubmissionModel.
Import pan_commonProps.
Import Classical_Prop.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QuE QpV Qto Qfb QnZ QjZ QqG QvG QoY Qxh Qwq Qwp Qv4 Qwv QBi QlZ Qpu QjT Qzx Qwi Qgd QeI QdF QBH Qv8 QlD QrG QfT Qm7 QrH Qvd Qr3 QuN QrT Qfn QaA Qb8 QhB QdC QoH Qag QtQ QuG Qra Qov Qmq Qp7 Qjf Qiv Qso QqW QuQ Qu8 Qtx Qj1 QkC QkK QhQ QtO Qsv Qq6 QrS QuV QrB QaI Qrz QqX Qvj QuK Qvi QpS QuH QrU Qr9 Qvm Qkt Qae Qap QiP QfN Qu6 Qma Qj6 Qji Qa2 QgC QeC Qa0 Qeg Qcx Qd1 QaD QkG QbH QaY QkB QbC Qk8 Qix Qnm QlQ Qh0 Qct QmT Qpk QmO QcJ Qkq Qqc QuU QdD Qwu Qwx Qq9 Qy1 QyT QoM QlB Qpj Qw6 QyF QAj QwA Qlg Qv0 Qlq QsR QkO QuI Quv Qur Qut QxM QaM Qaz Qrf Qtq QsA Qtg QaC Qtp Qtu QsY Qsf Qtk QoP Qtj Qtt QU Qbm Qbe Qnt Qcz QcO QlT Qo3 Qlc QkM Qi7 QiR Qnz Qlx QdL QgF Qcg QdB Qng QpA Qad Qme Qrn Qbj QoC Qpz Qan QrK Qi4 QiF QfY Qba Qqj Qfv Qse Qcu Qok QbB Qc4 Qa4 Qak Qi5 Qju Qne QcL Qcd QcE Qbk Qa9 QaB Qmz QcQ Qdm QaT Qkv QfV Qtd QjL Qga QrL QY QT Qah QbZ Qda Qci QdO Qd9 Qd3 Qjt QZ QlN QjU QaF QmU QqQ Qiy QoB Qq5 QbI QaU QbT QaL Qns Qdk Qk1 Qab QaE Qbn QgI Qpo Qer Qj4 QdG QpQ Qew QqT Qeh Qj3 Qaf QdK Ql9 Qiu Qb7 QmD Qcy Qaa Qat QkT Qp3 QlL Qgy Qjy Qq0 Qam Qay QjH Qe7 Qk0 Qjj QtI Qdg Qau Qs2 Qua QjM QvK Qu7 QpI Qil Qjk Quk Qvh Qvc QtU QvM QvO QvR Qrt QrQ Qe4 QtJ QoF QnX.
Import QhA QoI BBPc QrY BBJump BBSwap Qr8 Qsa Qsb Qrv Qqk BBCopy QqV QfA Qff Qcf Qh9 QkA.
Import QvY QvZ Qxc Qzp Qv5 Qwa Qv1 Qm8 QkR Qny Qt5 Qnp Qn2 Qhl Qyt Qcn Qmh QwU Qik Qln QnW Qax QcR Qo6 QeM QeO Qfm QiJ Qij Qde Qh3 Qdh QpG Qcm QAc Qzy QBq QAg QBm Qyv QjF Qlk QzY Qdr Qid Quq QfJ Qef Qb6 Qar Qet QcA QaJ QaX Qb4 QbY QbM Qaj QQ QbP Qkz Qai QJ Qac Qfy QAL QwE Qie Qia QhH Qs6 QxL QeN Qmc QaR QN QG Qd8 QnI QtX Qav QmR Qas QyB Qee QlF Qly Qus QdX QdH Qk6 QaV QyO QTH QOr Qk5 QjE Qce QC2 QkE Qb3 QyW QjV QAl Qzq.

Import QHM QD7.
Open Scope N_scope.
Import ListNotations.
Import Q2k QdaF QdaM QdaJ QdZw.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation quiet_body b:=(Yh(Yaz(quiet_op b))).
 
Theorem quiet_round_inputs b input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
YqU start x bs pl rows n bo arr tx log buf msg fence first floor ->
reached QG.entry_call start YA s ->Yl s=Yl x ->
late_run lower YA s ->
reached YA s(quiet_body b)h ->Yl h=Yl s ->
(forall c y args p ls rt,lreach(quiet_body b)h c y ->YN c(strlit "generic_call")args ->QJ.entry_call y(strlit "generic_call")args p ls rt ->bounded_inputs(set_locals ls(dec_clock y))) ->
pairs_ok(quiet_body b)h.
Proof.
intros D start U Prior(_&Bank&_)Site Begin Late Hit Eq Inputs.
pose proof Bank as(ev&rec&tail&root&stack&Exec&Nest&_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Eh:Yl h=Yl x)by(rewrite Eq;exact Begin).
assert(Dh:Yy h=Yy x)by exact(f_equal(@Yy _)Eh).
pose proof(Yer x h ev rec Dh Exec)as Ex.
pose proof(Yn _ _ _ _ _ _ Site Hit)as Rh.
pose proof(path_mapped _ _ _ _ M Rh)as Mh.
destruct(YeV h ev rec Ex)as(sp&Sp&_&Side).
pose proof(proj1(proj1 Ex))as Ev.
pose proof(proj1(proj2(proj1 Ex)))as Cur.
destruct(Yl5F b)as(_&_&_&Ok&Kc).
refine(pairs_lexical[strlit "generic_call"](quiet_body b)h(proj1 Mh)_ _).
{ destruct b;vm_compute;reflexivity. }
intros f c y args p ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(Inputs c y args p ls rt L Here En)as(size0&gas0&Gas0&Size0&Fit0&Few0).
destruct(quiet_site b h y c args L Here)as(Ea&pre&Run&Same).
pose proof(Yac _ _ _ _ L)as Ry.
pose proof(YbK _ _ _ _ _ _ _ _ _ Ry Here En)as Rg.
pose proof(path_mapped _ _ _ _ Mh Ry)as My.
assert(p=Ybn)as ->.
{ rewrite(Qci.entry_body y _ _ _ _ _(proj1 My)En);reflexivity. }
set(g:=set_locals ls(dec_clock y))in*.
pose proof(Yn _ _ _ _ _ _ Rh Rg)as Rsg.
assert(Lg:late_run lower Ybn g)by exact(late_reached _ _ _ _ _ Late(Yn _ _ _ _ _ _ Hit Rg)).
assert(Time:lower<=clock g).
{ destruct(evaluate(Ybn,g))as[o u]eqn:E;exact(N.le_trans _ _ _(Lg _ _ E)(evaluate_clock _ _ _ _ E)). }
pose proof(Yv4 input ctxt s0 k lower g D U Prior Rsg Time)as Ar.
assert(Kind:Yaz(quiet_op b)=guestFn_op_staticcall \/Yaz(quiet_op b)=guestFn_op_delegatecall)by(destruct b;[right|left];reflexivity).
destruct(prefix_room(Yaz(quiet_op b))h pre g ev rec Kind Mh Ev(ex_intro _ sp(conj Sp Side))Run Same Ar)
as(fp&sp1&Eg&_&Sg&_&Sr).
assert(Cg:FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec)).
{ rewrite<-(f_equal snd Same:globals pre=globals g),(Yap _ _(proj2 active_writer_table)(YdK(quiet_body b),h)(proj1 Mh)Kc _ _ Run);exact Cur. }
assert(Q:Yl7 g).
{ pose proof En as(vs&Args&Look&_);rewrite Ea in Args;rewrite(proj1 My)in Look.
destruct(YdFS(quiet_op b)y vs Ybn ls rt ltac:(destruct b;auto)Args Look)as(tr&addr&a0&c0&d&e&size&Tr&Ca&V&_&Z);exists tr,addr,a0,c0,d,e;auto 6. }
refine(generic_quiet_pairs g ev rec sp1 size0 gas0(path_mapped _ _ _ _ Mh Rg)Eg Cg _ Ar Fr Sg ltac:(lia)Q Gas0 Size0 Fit0 Few0).
exact(YeE input ctxt s0 k _ _ g(strlit "evm_empty")D Rsg(or_introl eq_refl)).
Qed.
End QdaN.

Module QdaO.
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
Import SourceSemantics.
Import ffi.
Import Base.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import pan_commonProps.


Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QuE Qdr QpV Qto Qef Qb6 Qkv Qfb Qb3 Qet QnZ Qap QbY QbM QbP QjZ Qkz QqG Qfy QvG QoY Qxh Qwq Qwp Qv4 Qwv QBi QlZ QhH QnI Qpu QjT Qmh.


Import Qzx Qwi.

Import Qgd QeI QdF QdX Qlk QjF Qo6 QBH Qv8 QlD QrG QfT Qm7 Qia QrH.
Import BBCopy QaM.
Import Qaa Qac Qe7 Qvd Qr3 QuN QrT Qfn QaA QeC QfY QiF Qdg Qar Qb8 QhB Qd1 QU QdC Qh0 Qan QaJ QaX Qbe QaF QoH Qa4 QQ QaL Qcm Qai Qcu Qer Qew QdK QJ Qag QtQ QuG Qra Qov Qmq Qp7 Qjf Qiv Qso Qlg QqW QuQ Qu8 Qtx Qj1 QkC QkK QcJ Qcf Qcy QaR QN QhQ QG Qba Qaz Qct QtO Qe4 Qsv QfA Qq6 QdD Qie QrS Qlq QuV QrB Qae Qaj QjL Qga Qhl QbB Qab QT QaI Qrz QqX Qvj QuK Qvi QpS QuH QrU QaC Qr9 Qvm QcO Qkt QkO.




Import Qae Qap QiP QfN Qu6 Qma Qj6 Qji.


Import Qa2 QgC QeC Qa0 Qeg Qcx Qd1 QaD QkG QbH QaY QkB QbC Qk8 Qix Qnm QlQ Qh0 Qct QmT Qpk QmO QcJ Qkq Qqc QuU QdD Qwu Qwx Qq9 Qy1 QyT QoM QlB Qpj Qw6 QyF QAj QwA Qlg Qv0 Qlq QsR QkO QuI Quv Qur Qut QxM QaM Qaz Qrf Qtq QsA Qtg QaC Qtp Qtu QsY Qsf Qtk QoP Qtj.

Import Qtt.

Import QU.



Import Qbm.

Import Qbe Qnt Qcz QcO QlT Qo3 Qlc QkM Qi7 QiR Qnz Qlx QdL QgF Qcg QdB Qng QpA Qad Qme Qrn Qbj QoC Qpz Qan QrK Qi4 QiF QfY Qba Qqj Qfv Qse Qcu Qok QbB Qc4 Qa4 Qak Qi5 Qju Qne QcL Qcd QcE Qbk Qa9 QaB Qmz QcQ Qdm QaT Qkv QfV Qtd QjL Qga.

Import QrL QY QT Qah QbZ Qda Qci QdO Qd9 Qd3 Qce Qjt QZ QlN QjU QaF QmU QqQ Qiy QoB Qq5 QbI QaU QbT QaL Qns Qdk Qk1 Qab QaE Qbn QgI Qpo Qer Qj4 QdG QpQ Qew QqT Qeh Qj3 Qaf QdK Ql9 Qiu Qb7 QmD Qcy Qaa Qat QkT Qp3 QlL Qgy Qjy Qq0 Qam Qay QjH Qe7 Qk0 Qjj QtI Qdg Qau Qb3 Qs2 Qua QjM QvK Qu7 QpI Qil Qjk Quk Qvh Qvc QtU QvM QvO QvR Qrt.
Import QrQ Qe4 QtJ QoF QnX QhA QoI BBPc QrY BBJump BBSwap Qr8 Qsa Qsb Qrv Qqk BBCopy QqV QfA Qff Qcf Qh9 QkA QvY QvZ.
Import Qxc Qzp Qv5 Qwa Qv1 Qm8 QkR Qny Qt5 Qnp Qn2 Qhl Qyt Qcn Qmh QwU Qik Qln QnW Qax QcR Qo6 QeM QeO Qfm QiJ Qij Qde Qh3 Qdh QpG Qcm QAc Qzy QBq QAl QAg QBm Qyv QjF Qlk QzY Qdr Qid QfJ Qef Qb6 Qar Qet QcA QaJ QaX Qb4 QbY QbM Qaj QQ QbP Qkz Qai QJ Qac Qfy QAL QwE Qie Qia QhH Qs6 QxL QeN Qmc QaR QN QG Qd8 QnI QtX Qav QmR Qas QyB Qee QlF Qly Qus QdX QdH Qk6 QaV Qzq QyO Qf5 Quq Qb8 QiE QbF QdF QEu QId QD7.
Open Scope N_scope.
Import Qff Qgn QZx QdaF QdaI QdaK QaJ QcaA Q2k QdaJ QdaN QdZw.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem quiet_round_pairs b input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
YqU start x bs pl rows n bo arr tx log buf msg fence first floor ->
(forall ev rec tail,YaK x ev rec tail ->YkZ bs tx msg fence first x ev) ->
reached QG.entry_call start YA s ->Yl s=Yl x ->
late_run lower YA s ->fst(evaluate(YA,s))=None ->
(forall ev,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Ydy s ev/\spendable s ev<=30000002) ->eval s Yaq=Some(ValWord(n2w(quiet_op b))) ->
reached YA s(Yh(Yaz(quiet_op b)))h ->Yl h=Yl s ->pairs_ok(Yh(Yaz(quiet_op b)))h.
Proof.
intros D start U Prior Open;pose proof Open as(Geo&Bank&Keys& (Full&Stack&Owned&Order) &Journal0&Store);intros Target Site Begin Late Done Meter Fetch Hit Eq.
pose proof Bank as(ev&rec&tail&root&stack&Exec&Nest&Spill&_&_&Bf&_).
pose proof Journal0 as(Runtime0&_&Before&After& (e&rr&aa&ak&_&_&_&L0) &Core0&Links0&Names0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
assert(Eg:globals s=globals x)by exact(f_equal(@globals 64 _)Begin).
assert(Em:memory s=memory x)by exact(f_equal(@memory 64 _)Begin).
pose proof L0 as(Start0&Runtime1& (hq&Rows0) &Child0).
pose proof(proj1 Exec)as(Ev&Cur&_).
assert(e=ev)as ->by(pose proof(proj1 Start0)as E0;unfold YF in E0,Ev;rewrite E0 in Ev;now injection Ev).
assert(rr=rec)as ->by(pose proof(proj1(proj2 Start0))as E0;rewrite E0 in Cur;now injection Cur).
assert(Chain:YaK x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(Yhg x s root stack ev rec tail l Nest(f_equal(@Yy _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:Yad s ev)by(change(Yad(Yl s)ev);rewrite Begin;exact Bf).
pose proof(Yh2 bs pl rows n bo arr tx log buf msg fence first x s _ Begin(Store ev rec tail Chain))as Old.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YfT bs tx msg fence first x s ev Begin(Target ev rec tail Chain))as Ta.
pose proof(Yia start x bs tx msg fence first Full Stack Owned)as(AllRes&Logs).
pose proof(Yko x s bs tx msg fence first _ Em Eg(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.
 
assert(Runtime:Yam s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(YpJ s bs pl rows n bo arr tx log buf msg fence first _ Old). }
assert(Core:YoK s)by exact(Yqz x s Begin Core0).
assert(Links:Yaw s)by exact(Yce x s Begin Links0).
pose proof Runtime as(hp&old&fresh&warm&Ptr&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(Yk5 input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D Site(Yh7 s _ _ _ _ _ _ _ _ _ _ _ _ Runtime Core))as Layout.
assert(Ca:YaK s ev rec tail).
{ unfold YaK;rewrite Eg;exact(conj Ev(conj Cur(Yip x s ev rec _ Em Spill))). }
assert(Reads:YbW s bs tx).
{ destruct Core as(b1&t1&B1&T1&_&Rd);rewrite Bs in B1;injection B1 as<-;rewrite Ts in T1;injection T1 as<-;exact Rd. }
destruct(Links bs tx Bs Ts)as(Tf&Tl&_).
assert(Indexed:Ybu s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(conj Runtime(conj Reads(conj Tf Tl))).
assert(Jn:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite Eg;exact(proj1 Names0)).
assert(Ls:YgT s ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak).
{ exact(Yil x s ev rec _ _ _ _ _ _ _ _ _ _ _ _ _ _ Begin L0). }
 
destruct(Yjt input ctxt s0 k s D Site)as(block&kb&_&_&_&Key&_).
destruct(YmF input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)
as(_&ws&prior&_&Work&_&_&_&Cache&_).
destruct(evaluate(YA,s))as[ow u]eqn:Run;cbn[fst]in Done;subst ow.
destruct(Meter ev(eq_trans(f_equal(fun m=>FLOOKUP m(strlit "ev"))Eg)Ev))as(Al&Cap).
pose proof(Late _ _ Run)as Low.
pose proof(evaluate_clock _ _ _ _ Run)as Less.
assert(Base:base_addr start=n2w sourceBase)by(unfold start;cbn[base_addr set_clock];rewrite(Yae _ _ _ D);reflexivity).
pose proof(YyG start s lower M Base U Prior Site ltac:(lia))as Arena.
pose proof Runtime as(_&_&_&_&_&_&_&Fit0&_).
pose proof(Yy4 input ctxt s0 k s bs tx log D M Site Bs Ts Jn Fit0)as KeyGap.
pose proof Ls as(_&_&Child&Wl).
pose proof(Ybp s ev 168)as C1;pose proof(Ybp s msg 152)as C2.
destruct(Child)as(floor0&Access).
destruct(YCf s floor0 ev aa ak msg Access Wl)as(W1&W2).
refine(quiet_round_inputs b input ctxt s0 k lower x s h bs pl rows n bo arr tx log buf msg fence first floor D U Prior Open Site Begin Late Hit Eq _).
intros c y args p ls rt L Here En.
assert(Kind:quiet_op b=244 \/quiet_op b=250)by(destruct b;[left|right];reflexivity).
pose proof(Yer x s ev rec(f_equal(@Yy _)Begin)Exec)as Ex.
exact(quiet_inputs(quiet_op b)start s h ev rec c y args p ls rt Kind M(Yn _ _ _ _ _ _ Site Hit)(path_mapped _ _ _ _ M Site)Eq Fr Gap Ex Buf Arena Al Cap
(YifI input ctxt s0 k lower s u(quiet_op b)ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D U Prior Site Run Low Kind Fetch Fr Gap Ex Buf Arena Runtime Layout Wl W1 W2 h Hit Eq)L Here En).
Qed.
End QdaO.

Module QdaP.
Import byte.
Import QjA QOL QOk Qiz Qag QoY QMb QDo QuE QvG QLy QhT QaV QpP QdP Qax Qbq Qbg QEh QeC QDX QPG QKq QgZ Qau QaT Qa9 QxE Qca Qbk QaU Qa8 Qc8 QdW QdG QzM Qs5 QN8 QaR Qaq Qaz Qby QmR Qk6 Qas QmE QOE QGf QPw QNc QMc QcA QcZ QiU Qgp QoQ QiT Qkg Qxm QjU QxW QQP Qbp Qux Qdr QOM QPq QON QQ0 QI0 Qtz Qar Qda Qjt QbF QaC QbI QAU Qcd QPv QC1 QRz Qni QRA QRB QRw QRC QhH QaW Quf QNa QOo Qbo QRO QRj Qah Qci QcR QxJ QJk Qaf Qmi Qa3 Qmp Qao QaK QaG Qa2 Qqy Qvu QB2 QFa Qav QyW QSm QjF Qlk Q2q Qqa Qk4 QO1 Q2R.
Import Qs3 QaN QcI MessageFields Qaw Qbn Qa7 QeJ Qa6 Qat QaE QpC Qgl.
Import Qak Qa1.
Import asm.
Import Classical.
Import HostMemory.
Import QME Qhh Qya QQQ QBd QRy QPc QN7 QBY Qef Qb6 QeE QY Qke QQG QIG QEF QQA QSh QyR Qb3 Qan QaJ Qbh QaF Qaj Qu4 Qm5 Qkb QbT Qab QA1 Qai QJ Qac QC7 Qaa QmS QkE QdF QG Qad Qbi Qae.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panProps.
Import Ast.
Import QT QN QU QaD QbL QTP Qvk QTX QUe QTY QTZ.
Import Base.
Import words alignment.
Import lemmas.
Import panSem.
Import SourceSemantics Parameters.
Import Qap QQ QZ QRW Qog Ql5 Qkl QaP QkQ Qup QnE QjV Qjh QtD QqM QMT Qq7 QFn QxI QAe Qgu QkY QoA QPp QM6 QoU Qj3 QHM.

Import QtD QqM QMT Qq7 QFn QxI QAe Qgu QkY QoA QPp QM6 QoU Qj3 Q37 QdVm Qbsb Qbsa Qa59 QHM QD7 QdaF QdaG QdaH.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QaM Qiq Qau QfM QjX Qbr Qax Qcz QTH QGC Qke QyR QBd QRy QyW QdT3 QdaI QdW1 QdZw.
 
Local Abbreviation creation_calls:=(YnZ[strlit "increment_nonce";strlit "start_child"]).
Definition message_mark(p:prog 64):bool:=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "child_message")|_=>false end.
Example message_cut:prefix_target message_mark[]YcR=Some Y4T/\
excludes_site(YnZ[strlit "start_child"])(fun _=>true)(before_mark message_mark YcR)=true.
Proof. vm_compute;split;reflexivity. Qed.
Example message_arenas:forallb(YaG message_mark YlV)(functions guestAst)=true/\
forallb(YaG message_mark Yje)(functions guestAst)=true/\excludes_site message_mark Yje YfX=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma second_rest(g x:S)c args:lreach YbB g c x ->YN c(strlit "start_child")args ->
exists m,reached YbB g YcR m/\lreach YcR m c x.
Proof.
intros L Here.
pose proof(Yw4[strlit "increment_nonce";strlit "start_child"]_ _ _ Here eq_refl)as Want.
pose proof(Yw4[strlit "start_child"]_ _ _ Here eq_refl)as Child.
destruct generic_shape as(F1&Rej&F2&Fc&_&_&_&_&End1&End2&_).
destruct gc_cut1 as(C1&S1);destruct gc_cut2 as(C2&S2).
destruct(cut_state creation_calls gc_m1 ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)YbB gc_t1 g c x C1 F1 Want L)as(v&pre&In&_&Rv&_).
rewrite S1 in In,Rv.
destruct(YeD _ _ _ _ _ In)as[(-> &_)|[Bad|(m&Test&Tail)]].
{ discriminate Want. }
{ exfalso;destruct(YXi _ _ _ _ Bad)as[(-> &_)|(b&w&Down&Later)];[discriminate Want|].
inversion Down;subst;destruct(negb _)in Later;[exact(free_site _ _ _ _ _ Rej Later Want)|].
exact(free_site creation_calls panLang.Skip _ _ _ eq_refl Later Want). }
pose proof(passed_skip _ _ _ _ End1 Test)as ->.
pose proof(reached_child _ _ _ _ _ _ Rv(seq_right_run _ _ _ _ Test))as R1.
destruct(cut_state creation_calls gc_m2 ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)YgH gc_t2 v c x C2 F2 Want Tail)as(w&pre2&In2&_&Rw&_).
rewrite S2 in In2,Rw.
pose proof(Yn _ _ _ _ _ _ R1 Rw)as R2.
destruct(YeD _ _ _ _ _ In2)as[(-> &_)|[Bad|(z&Test2&Tail2)]].
{ discriminate Want. }
{ exfalso;destruct(YXi _ _ _ _ Bad)as[(-> &_)|(b&y&Down&Later)];[discriminate Want|].
inversion Down;subst;destruct(negb _)in Later;[exact(free_site _ _ _ _ _ Fc Later Child)|].
exact(free_site creation_calls panLang.Skip _ _ _ eq_refl Later Want). }
pose proof(passed_skip _ _ _ _ End2 Test2)as ->.
exists w;exact(conj(reached_child _ _ _ _ _ _ R2(seq_right_run _ _ _ _ Test2))Tail2).
Qed.
Lemma zero_code_formal(x:S)vs ls rt:extra.OPT_MMAP(eval x)Yghi=Some vs ->
lookup_code Yi(strlit "child_message")vs=Some(Yh guestFn_child_message,(ls,rt)) ->
Ya(set_locals ls(dec_clock x))(strlit "code_address")(n2w 0).
Proof.
intros Args Look;cbn[Yghi extra.OPT_MMAP eval]in Args.
repeat match type of Args with context[FLOOKUP ?loc ?k]=>destruct(FLOOKUP loc k)in Args;[|cbn in Args;discriminate Args]end.
injection Args as<-;unfold lookup_code in Look;rewrite child_message_lookup in Look;destruct(_&&_)%bool in Look;[injection Look as<- _|discriminate Look].
reflexivity.
Qed.
Theorem creation_code_zero lower(start g0 x:S)c args:mapped start ->base_addr start=n2w sourceBase ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YbB g0 ->lower<=clock x ->
lreach YbB g0 c x ->YN c(strlit "start_child")args ->
exists m,Ya x(strlit "cm")m/\Yj x m 104=panSem.Word(n2w 0).
Proof.
intros M0 B U P At0 Time L0 Here.
destruct(second_rest g0 x c args L0 Here)as(g&Rg&L).
pose proof(Yn _ _ _ _ _ _ At0 Rg)as At.
pose proof(path_mapped _ _ _ _ M0 At)as M.
destruct message_cut as(Cut&Free).
destruct(cut_state(YnZ[strlit "start_child"])message_mark ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)YcR _ g c x Cut Free
(Yw4[strlit "start_child"]_ _ _ Here eq_refl)L)as(v&pre&Lv&Path&Rv&_).
pose proof(path_mapped _ _ _ _ M Rv)as Mv.
unfold Y4T in Lv.
destruct(YgU _ _ _ _ _ _ _ _ Lv)as[(-> &_)|(b&ls&rt&val&t&Entry&Body&Shape&Ty&Tail)].
{ cbn in Here;destruct Here as[E0 _];discriminate E0. }
pose proof Entry as(vs&Args&Fn&_);rewrite(proj1 Mv)in Fn.
destruct(YJa(dec_clock v)vs b ls rt Fn)as(-> &gas&bank&Typed).
pose proof(zero_code_formal v vs ls rt Args Fn)as Zero.
set(en:=set_locals ls(dec_clock v))in*.
assert(Lt:lower<=clock v).
{ pose proof(evaluate_clock _ _ _ _ Body)as C1;change(clock en)with(clock v-1)in C1.
pose proof(YaE _ _ _ _(Yac _ _ _ _ Tail))as C2;cbn[clock set_var set_locals]in C2;lia. }
destruct message_arenas as(T1&T2&T3).
assert(Ar:Y8 v).
{ refine(YkR message_mark start v Y4T lower T1 T2 eq_refl eq_refl T3 _ _ M0 B U P eq_refl(Yn _ _ _ _ _ _ At Rv)Lt).
- intro tag;destruct tag;reflexivity.
- intros tag tail;destruct tag;vm_compute;reflexivity. }
destruct Ar as(hp&fp&sp& (_&Fp&Sp) & (_&_&_&Ord&_)).
pose proof Typed as(_&_&_&_&tr&st&ds&Tr&_).
destruct(YlCf en t fp sp gas bank(n2w 0)tr val(proj1 Mv)Sp Fp Ord Typed Zero Tr Body)as(m& -> &C104&_).
assert(Eq:x=set_var(strlit "cm")(ValWord m)(set_locals(locals v)t)).
{ unfold YUp in Tail.
destruct(YeD _ _ _ _ _ Tail)as[(-> &_)|[In|(z&_&In)]].
- contradiction Here.
- destruct(plain_call(Some(None,None)) (strlit "start_child")_ _ _ _ Logic.I In)as(_&E);first[exact E|exact(eq_sym E)].
- exfalso;refine(YgA(strlit "start_child")_ _ _ _ _ In Here _);reflexivity. }
exists m;rewrite Eq;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact C104].
Qed.
End QdaP.

Module QdaQ.
Import byte.
Import QjA QOL QOk Qiz Qag QoY QMb QDo QuE QvG QLy QhT QaV QpP QdP Qax Qbq Qbg QEh QeC QDX QPG QKq QgZ Qau QaT Qa9 QxE Qca Qbk QaU Qa8 Qbn Qc8 QdW QdG QzM Qs5 QN8 QaR Qaq Qaz Qby QmR Qk6 Qas QmE QOE QGf QPw QNc QMc QcA QcZ QiU Qgp QoQ QiT Qkg Qxm QjU QxW QQP QoA Qbp Qux Qdr.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QOM QPq QON QQ0 QI0 Qtz Qar Qda Qjt QbF QaC QbI QAU Qcd QPv QC1 QRz Qni QRA QRB QRw QRC QhH QaW.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QME Qhh Qya QQQ QBd QRy QPc QN7 QBY Qef QeE QY QT QU Qke QQG QIG QEF QQA QSh QyR Qb3 Qan QaJ QZ Qap Qbh QaF Qaj Qu4 Qm5 Qkb QQ Qab QA1 Qai QJ Qac QC7 Qaa QmS QN QkE QdF QG Qad Qbi Qae Quf QNa QOo Qbo QRO QRj Qah Qci QcR QxJ Qb6 QJk Qaf Qgu QAe Qmi QM6 Qa3 Qmp Qao Qjh QjV Qak QaK QaG Qa2 Qqy Qvu QB2 QFa Qav Qj3 QbT.

Import QyW QRW QSm QjF Qlk.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation YjW:=(Yh guestFn_frame_start).
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem.
Import Ast.
Import Qbg QT QU Qax Qdv QdG Qag Qaf Qao QJ QN Qam.

Import QHM Qa6i Qa6r Qa2j QaAK Qgw QacM Qbw Qbl Qbx.
Local Opaque evaluate Yi guestAst.
Import QdaF QkT Qj4 QaU QacM Qbw Qbg Qag.
Local Opaque evaluate Yi guestAst.
Import QdaG QU Qak QyW QjF QdVr QaN Qbr Q9U Qq7 QaP Qaw QdZw.
Local Opaque evaluate Yi guestAst.
 
Definition dispatch_site(p:prog 64):bool:=match p with Dec k _ _ _=>bool_decide(k=strlit "ca") &&hasc(strlit "run_precompile")p|_=>false end.
Definition after_msg:prog 64:=Seq YuK Ykh.
Definition ca_body:=match Ykh with Dec _ _ _ b=>b|_=>panLang.Skip end.
Definition ca_arm:=match ca_body with Seq(If _ a _)_=>a|_=>panLang.Skip end.
Definition ca_rest:=match ca_body with Seq _ r=>r|_=>panLang.Skip end.
Local Abbreviation run_only:=(YnZ[strlit "run_precompile"]).
Example zero_shapes:prologue=Seq panLang.Skip(Dec(strlit "msg")One(Yba(strlit "ev")112)after_msg) /\
Ykh=Dec(strlit "ca")One(panLang.Load One(increment(strlit "msg")(n2w 104)))ca_body/\
ca_body=Seq(If(Cmp asm.NotEqual(Var Local(strlit "ca"))(panLang.Const(n2w 0)))ca_arm panLang.Skip)ca_rest/\hasc(strlit "run_precompile")ca_rest=false/\
prefix_target dispatch_site[strlit "msg"]after_msg=Some Ykh/\excludes_site run_only(fun _=>true)(before_mark dispatch_site after_msg)=true/\
forallb(YaG dispatch_site below)(functions guestAst)=true/\
reached_prefix_check dispatch_site below(arithmetic_read_only(arithmetic_reader 3))entry_callee prologue=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem dispatch_cells {F}(en x:state 64 F)site(K:word 64->Prop):code en=Yi ->(forall a,K a ->transfer_keeps en a) ->
reached prologue en site x ->dispatch_site site=true ->forall a,K a ->memory x a=memory en a.
Proof.
intros C Keep At Mark.
destruct zero_shapes as(_&_&_&_&_&_&Closed&Prefix).
refine(reached_prefix_sound dispatch_site below(arithmetic_read_only(arithmetic_reader 3))entry_callee prologue en
(fun s=>forall a,K a ->memory s a=memory en a)_ _ _ Closed prologue Prefix en site x C(reached_root _ _)(fun _ _=>eq_refl)At Mark).
- intros s t Same Prior a Ka;rewrite<-(Prior a Ka);exact(f_equal(fun d=>fst d a)Same).
- intros p Pure u r t Now Prior Run _ a Ka;rewrite<-(Prior a Ka).
exact(f_equal(fun d=>fst d a)(Ydk _(@YbQ F 3)p Pure u t r(YP _ _ C _ _ Now)Run)).
- intros p f args0 Ok Called u b ls rt r t Now Prior Enter Run Flow a Ka;rewrite<-(Prior a Ka).
unfold entry_callee in Ok;rewrite !orb_true_iff in Ok;destruct Ok as[[Pure|M]|M].
+destruct Enter as(vs&Args&Look&Tick);pose proof(YP _ _ C _ _ Now)as Cu;rewrite Cu in Look.
exact(f_equal(fun d=>fst d a)(YbQ 3 f Pure vs b ls rt Look(set_locals ls(dec_clock u))t r Cu Run)).
+apply bool_decide_spec in M;exact(Keep a Ka p f u args0 b ls rt r t(or_introl M)Now Called Enter Run Flow).
+apply bool_decide_spec in M;exact(Keep a Ka p f u args0 b ls rt r t(or_intror M)Now Called Enter Run Flow).
Qed.

Lemma loaded_word {F}(s:state 64 F)e a w v:eval s(panLang.Load One e)=Some v ->eval s e=Some(ValWord a) ->memory s a=panSem.Word w ->v=ValWord w.
Proof.
intros E A W;cbn[eval]in E;rewrite A in E;cbn in E.
match type of E with context[if ?c then _ else _]=>destruct c;[|discriminate E]end.
rewrite W in E;injection E as<-;reflexivity.
Qed.
Theorem zero_prologue {F}(en:state 64 F)ev msg:code en=Yi ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->Yj en ev 112=panSem.Word msg ->
Yj en msg 104=panSem.Word(n2w 0) ->transfer_keeps en(msg+n2w 104)%w ->pairs_ok prologue en.
Proof.
intros C Ev Msg Zero Keep.
refine(pairs_lexical[strlit "run_precompile"]prologue en C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt Na L Here En e _;exfalso.
unfold named in Na;cbn[existsb]in Na;apply orb_true_iff in Na as[Na|Na];[|discriminate Na];apply bool_decide_spec in Na;subst f.
destruct zero_shapes as(S1&S2&S3&No&Cut&Free&_&_).
rewrite S1 in L.
destruct(YeD _ _ _ _ _ L)as[(-> &_)|[In|(y&Skip&L1)]].
{ contradiction Here. }
{ exact(YgA _ _ _ _ _ _ In Here eq_refl). }
pose proof(reached_child _ _ _ _ _ _(reached_root prologue en)(seq_right_run _ _ _ _ Skip:child_run prologue en _ y))as R1.
rewrite evaluate_eqn in Skip;injection Skip as<-.
destruct(YlP _ _ _ _ _ _ _ L1)as[(-> &_)|(v0&Got&Sh&L2)];[contradiction Here|].
pose proof(Ydx en(strlit "ev")ev 112 Ev)as Eq0.
pose proof(loaded_word _ _ _ _ _ Got Eq0 Msg)as ->.
pose proof(reached_child _ _ _ _ _ _ R1(dec_run _ _ _ _ _ _ Got Sh))as R2.
set(s:=set_var(strlit "msg")(ValWord msg)en)in*.
pose proof(Yw4[strlit "run_precompile"]_ _ _ Here eq_refl)as Q.
destruct(cut_state run_only dispatch_site ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)after_msg Ykh s c x
ltac:(vm_compute;reflexivity)Free Q L2)as(v&pre&Lv&Path&Rv&_).
destruct(YlCG _ _ _ _ _ _ Path _ Cut)as(_&Slots).
assert(Mv:Ya v(strlit "msg")msg).
{ unfold Ya;rewrite(Slots(strlit "msg")(or_introl eq_refl));unfold s;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Cell:memory v(msg+n2w 104)%w=panSem.Word(n2w 0)).
{ rewrite<-Zero;refine(dispatch_cells en v Ykh(eq(msg+n2w 104)%w)C _(Yn _ _ _ _ _ _ R2 Rv)ltac:(vm_compute;reflexivity)_ eq_refl);intros a<-;exact Keep. }
change(lreach(Dec(strlit "ca")One(panLang.Load One(increment(strlit "msg")(n2w 104)))ca_body)v c x)in Lv.
destruct(YlP _ _ _ _ _ _ _ Lv)as[(-> &_)|(ca&Lca&_&L3)];[contradiction Here|].
pose proof(Ybd v(strlit "msg")msg(n2w 104)Mv)as Eq1.
pose proof(loaded_word _ _ _ _ _ Lca Eq1 Cell)as ->.
rewrite S3 in L3.
destruct(YeD _ _ _ _ _ L3)as[(-> &_)|[In|(z&_&In)]].
- contradiction Here.
- destruct(YFo _ _ _ _ _ _ In)as[(-> &_)|(w&Guard&In')];[contradiction Here|].
cbn[eval set_var set_locals locals]in Guard;rewrite FLOOKUP_UPDATE in Guard;cbn in Guard;injection Guard as<-.
exact(YgA _ _ _ _ _ _ In' Here ltac:(vm_compute;reflexivity)).
- exact(YgA _ _ _ _ _ _ In Here No).
Qed.
End QdaQ.

Module QdaR.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import lemmas.
Import Ast.
Import alignment.
Import SourceSemantics Parameters.
Import Qak QaZ Qbeg QkY Qb3 QcOS QFn QxI Qag Qbo QcN1.

Import QFa QOM QPq QON QQ0 QI0 Qef Qb6 Qtz QT Qah Qda Qci Qjt Qan QbF Qbh QaF QbI QbT QAU Qaf QRz Qni QRA QRB QRw QRC QhH Qvu QdF Qad Qbi QaW.

Import Qdr Qux Qhh Qya Qbew QKx QeE Qar QY Qgu QU QcLE QIG QcLW QyR QaJ QZ Qap Qaj QaC Qsu Quo QQ QcOT Qab Qai QAe QJ Qcd Qac QPv QcR8 QcR9 QC1 Q7G QcXk QcOU QC7 Qaa QN QkE QG QM6 Qaz Qav QmR Qk6 Qas QcXl QbeS QbeT Qa2 Qjh QjV Qax Qao QdG Qsz QyW QdT3 QRW QdT5 QdT6 QSm QdT7 QdT8 QdT9 QdTA QdTB QXb Q21 QjF Qlk Quf QJk QcR QB2 Qqy QRj.
Open Scope N_scope.
Import ListNotations.
Import QbfM QdTC QdaF QdaG QdaH QdaQ QdZw.
Local Opaque evaluate Yi guestAst.
Local Abbreviation root:=(Yh guestFn_start_child).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Section TrackCache.
Context(cacheTag:Ygu).
Theorem start_child_pairs {ow} sel ws kb input ctxt s0 k lower(a u w e:S)ev rec bs pl rows n bo arr tx log buf msg fence first p ls rt:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Ya9 start ws ->w2n(YE bs)+64<=w2n log ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a YhO w ->
evaluate(YA,a)=(ow,u) ->lower<=clock u ->
YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
Yq9 cacheTag a e e ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel w ->
Yvu w msg ->QJ.entry_call w(strlit "start_child")YfzJ p ls rt ->
(exists m,Ya w(strlit "cm")m/\Yj w m 104=panSem.Word(n2w 0)) ->
pairs_ok p(set_locals ls(dec_clock w)).
Proof.
intros D start builder Work HighLog Before After U P Root Rd Body Cut Fr Gap Journal((Bank&Quiet&Words&Ix&Pack) &SeedB&Previous)Launch Entry(mz&Cmz0&Zero0).
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Root Rd))as Mw.
set(en0:=set_locals ls(dec_clock w)).
assert(At0:reached YhO w p en0).
{ eapply reached_child;[apply reached_root|exact(called_run _ _ _ _ _ _ _ Entry)]. }
pose proof Launch as(b0&q0&rows0&n0&bo0&arr0&t0&log0&bu0&f0&i0&m0&ca0&sender0&sp0&fp0&_&_&_&Cm0&_&_&_&_&Ms0&Fs0&_&_&_).
destruct Entry as(vs&A&L&_).
pose proof(Yb6H w vs p ls rt(proj1 Mw)L)as Sc.
change(extra.OPT_MMAP(eval w)Qbeg.create_args=Some vs)in A.
cbn[Qbeg.create_args extra.OPT_MMAP eval]in A;rewrite Cm0,Ms0,Fs0 in A.
destruct(FLOOKUP(locals w)(strlit "new_account_charged"))in A;[|discriminate A].
destruct(FLOOKUP(locals w)(strlit "contract_address"))in A;[|discriminate A].
injection A as<-.
unfold lookup_code in L;rewrite(proj1 Mw)in L.
assert(Fn:FLOOKUP Yi(strlit "start_child")=Some(List.map(fun key=>(strlit key,One))
["cm";"kind";"child_mark";"child_mem_mark";"new_account_charged";"out_start";"out_size";"contract_address"],(Yh guestFn_start_child,One)))by(vm_compute;reflexivity).
rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- Hls _|discriminate L].
assert(Cme:Ya en0(strlit "cm")m0)by(unfold en0;rewrite<-Hls;reflexivity).
assert(Kie:Ya en0(strlit "kind")(n2w 2))by(unfold en0;rewrite<-Hls;reflexivity).
assert(Mse:Ya en0(strlit "child_mark")sp0)by(unfold en0;rewrite<-Hls;reflexivity).
assert(Fse:Ya en0(strlit "child_mem_mark")fp0)by(unfold en0;rewrite<-Hls;reflexivity).
clear Hls.
set(s:=Yju en0).
assert(Frame:Yl s=Yl w)by reflexivity.
assert(Seed:Yi9K s).
{ destruct Launch as(b1&q1&rows1&n1&bo1&arr1&t1&log1&bu1&f1&i1&m1&ca1&sender1&sp1&fp1&T1&J1&Floor1&Cm1&Cell1&K1&From1&Read1&Ms1&Fs1&Room1&Sp1&Fp1).
assert(m1=m0)as ->by(pose proof(eq_trans(eq_sym Cm0)Cm1)as Q0;injection Q0 as Q0;exact(eq_sym Q0)).
assert(sp1=sp0)as ->by(pose proof(eq_trans(eq_sym Ms0)Ms1)as Q0;injection Q0 as Q0;exact(eq_sym Q0)).
assert(fp1=fp0)as ->by(pose proof(eq_trans(eq_sym Fs0)Fs1)as Q0;injection Q0 as Q0;exact(eq_sym Q0)).
exists b1,q1,rows1,n1,bo1,arr1,t1,log1,bu1,msg,f1,i1,m0,ca1,sender1,sp0,fp0.
destruct(Ynz w s b1 q1 rows1 n1 bo1 arr1 t1 log1 bu1 msg f1 i1 ca1 Frame T1 K1)as(Ts&Ks).
assert(Loc:forall key,key<>strlit "csnap" ->FLOOKUP(locals s)key=FLOOKUP(locals en0)key).
{ intros key Ne;unfold s,Yju;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[congruence|reflexivity]. }
refine(conj Ts(conj J1(conj Floor1(conj _(conj Cell1(conj Ks(conj From1(conj _(conj _(conj _(conj Room1(conj Sp1 Fp1)))))))))))).
- unfold Ya;rewrite Loc by discriminate;exact Cme.
- destruct Read1 as[Sep|R];[now left|right;exact(Yb9 w s _ _ _ _ _ _(Ya1 w s b1 t1 msg f1 i1 Frame)R)].
- unfold Ya;rewrite Loc by discriminate;exact Mse.
- unfold Ya;rewrite Loc by discriminate;exact Fse. }
assert(Kind:Ya s(strlit "kind")(n2w 2)).
{ unfold s,Yju,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Kie. }
pose proof(Yn _ _ _ _ _ _ Rd At0)as Rb.
pose proof(path_mapped _ _ _ _ Mw At0)as Men.
pose proof(YiDL w s msg Frame Seed Launch)as Start.
destruct(YUH s bs pl rows n bo arr tx log builder msg fence first Start
(Yfo w s _ _ _ _ _ _ _ _ _ _ _ _ Frame Ix))
as(T&Floor&m&ca&sender&sp&fp&Cm&Cell&K&From&Read&MarkS&Fs&Room&Sp&Fp).
pose proof(pinned_frame cacheTag w s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame SeedB)as Bs.
refine(pairs_lexical[strlit "frame_start"](Yh guestFn_start_child)en0(proj1 Men)ltac:(vm_compute;reflexivity)_).
intros f c x args b ls1 rt1 N Lx Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
assert(Want:start_calls c=true)by(refine(Yw4 _ c _ args Here _);vm_compute;reflexivity).
destruct(start_walk en0 x c Lx Want)as[(Lp&Rp)|(z&Pre&Rp&Rz&Lz)].
- exfalso;exact(YgA _ _ _ _ _ _ Lp Here ltac:(vm_compute;reflexivity)).
-  
clear Want Lx.
pose proof(Yn _ _ _ _ _ _ Rb Rp)as Path.
change(reached YA a Yge s)in Path.
pose proof(path_mapped _ _ _ _ Men Rp)as Ms.
pose proof(Yn _ _ _ _ _ _ Rb Rz)as Visit.
pose proof(path_mapped _ _ _ _ Men Rz)as Mz.
assert(J:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by
exact(eq_trans(dispatch_journal input ctxt s0 k a _ s _ D Root Path(proj1 journal_globals_fixed))Journal).
assert(Names:Y6Q en0 z).
{ apply Ygho;[exact Kie|].
pose proof Pre as Step1;change(evaluate(Yge,set_var(strlit "csnap")(ValWord(n2w 0))en0)=(None,z))in Step1.
rewrite evaluate_eqn in Step1;cbn[Yge Yh guestFn_start_child body evaluate_body eval set_var set_locals locals]in Step1.
rewrite FLOOKUP_UPDATE,Kie in Step1;exact Step1. }
destruct Names as(Snap0&Names).
assert(Keys:YiP z(strlit "csnap"::YfD)).
{ intros key[<-|I0];[exact Snap0|].
destruct(Sc key I0)as(v9&H);exists v9;unfold Ya;rewrite Names by auto;exact H. }
assert(NamesS:forall key,key=strlit "cm" \/List.In key YfD ->FLOOKUP(locals z)key=FLOOKUP(locals s)key).
{ intros key I0;rewrite Names by tauto;unfold s,Yju;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide _)as[E|_];[exfalso;subst key;destruct I0 as[E0|[E0|[E0|[E0|[E0|[E0|[E0|[]]]]]]]];discriminate E0|reflexivity]. }
assert(Base:Yi4Q s).
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,m,ca.
exact(conj T(conj J(conj Floor(conj Cm(conj Kind(conj Cell K)))))). }
pose proof(proj1(Yl4a input ctxt s0 k lower a u s z e ev rec D U P Root Path Body Cut Fr Gap Ms
Base(YgV e w s ev rec Frame Bank)Pre))as Iz.
pose proof(Yl4b bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z
D U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre)as Step.
destruct(Yl4d bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z
D U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre)as(_&Tz&Kz&All&Close&Above).
destruct(YeV s ev rec(proj1(proj1(YgV e w s ev rec Frame Bank))))as(top&H&Bound0&Cap).
rewrite Sp in H;injection H as<-.
destruct(Yl4c cacheTag sel ws kb bs pl rows n bo arr tx log buf msg fence first m ca input ctxt s0 k lower a u s z
D Work HighLog U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre Bs)as(Pin&Snap).
assert(Time:lower<=clock(snd(evaluate(YA,a))))by(now rewrite Body).
pose proof(YXb input ctxt s0 k lower _ a z D U P Root Visit Time)as Arena.
assert(Cells:forall i,i<176 ->Yj z m i=Yj s m i).
{ intros i L0;pose proof(w2n_lt sp)as Limit.
assert(Off:w2n(m+n2w i)%w=w2n m+i)by(rewrite Yq by lia;reflexivity).
unfold Yj;apply Above;lia. }
pose proof(proj1(proj1 Iz))as Exec.
pose proof Exec as((Ez&Cz&_) &_).
change(FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev))in Ez.
pose proof(proj1(proj2(proj2(proj1(proj1(proj1 Iz))))))as Empty.
assert(Cmz:Ya z(strlit "cm")m)by(unfold Ya;rewrite NamesS by auto;exact Cm).
assert(Kz0:Ya z(strlit "kind")(n2w 2))by(unfold Ya;rewrite Names by auto;exact Kie).
assert(Ptr:FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Close by(cbn;tauto);exact Sp).
destruct(open_walk z x m(n2w 2)ev rec c args Mz Cmz Kz0 Keys Ez Cz Lz Here)
as(op&opened&child&cr&PathO&E&Msg&Tag&Open&Mx&G&Ar&Act&C&_&Link0&Other).
pose proof(Yn _ _ _ _ _ _ Visit(Yac _ _ _ _ Lz))as At.
pose proof(YbK _ _ _ _ _ _ _ _ _(Yac _ _ _ _ Lz)Here En)as AtB.
assert(b=Yh guestFn_frame_start)as ->.
{ rewrite(Qci.entry_body x _ _ _ _ _(proj1 Mx)En);reflexivity. }
set(entry:=set_locals ls1(dec_clock x))in*.
assert(Bound:w2n m+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
assert(BeforeEv:w2n m<=w2n ev)by lia.
assert(Mop:mapped op)by(change(mapped(Yl op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(YUr op opened entry m ca ev rec child cr Mop
ltac:(change(Y8(Yl op));now rewrite E)
ltac:(unfold Ybh;rewrite Ge;exact Empty)Fr
ltac:(rewrite Ge;exact Ez)ltac:(rewrite Ge;exact Cz)ltac:(rewrite Ge;exact Ptr)
Bound BeforeEv ltac:(unfold Yj;rewrite Me;exact(eq_trans(Cells 32 ltac:(lia))Cell))Msg Tag Open G C Other)
as(Fc&Bottom&GapC&CutC&Link&To2&Upper&Lower&Hp&Order&Fresh).
rewrite Me in Upper,Lower;unfold Yo in Hp;rewrite Ge in Hp.
destruct(Ynz z op bs pl rows n bo arr tx log builder msg fence first ca E Tz Kz)as(Tp&Kp).
assert(De:memaddrs entry=memaddrs z)by exact(eq_trans(proj2 Mx)(eq_sym(proj2 Mz))).
assert(Be0:be entry=be z)by exact(reached_byte_order _ _ _ _(Yac _ _ _ _ Lz)).
pose proof(YUq op opened entry child bs pl rows n bo arr tx log builder msg fence first ca Mop
(eq_trans De(f_equal(@memaddrs 64 _)(eq_sym E))) (eq_trans Be0(f_equal(@be 64 _)(eq_sym E)))Open G
ltac:(rewrite Me;exact Lower)Tp Kp)as(Switch&Te&Ke&J2).
rewrite Ge in J2.
assert(JournalE:FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log)).
{ rewrite J2,(dispatch_journal input ctxt s0 k a _ z _ D Root Visit(proj1 journal_globals_fixed));exact Journal. }
assert(Sent:Yj entry m 16=panSem.Word sender).
{ unfold Yj;rewrite Upper;[exact(eq_trans(Cells 16 ltac:(lia))From)|rewrite Yq by lia;lia]. }
assert(ReadZ:Ycv bs tx msg fence first z sender).
{ destruct Read as[Sep|Cr];[now left|right;exact(Yb9 s z _ _ _ _ _ _ All Cr)]. }
assert(SenderEntry:Ycv bs tx msg fence first entry sender).
{ exact(YgK z entry _ _ _ _ _ sender
(YeL z op entry _ _ _ _ _(Ya1 z op _ _ _ _ _ E)(proj1 Switch))ReadZ). }
pose proof(proj1 Tz)as(hp&old&fresh&warm&H&Al&Lim&_).
assert(Placed:Ydp cacheTag entry bs pl rows n bo arr tx log buf msg fence first ws kb sel).
{ refine(YKo cacheTag z entry hp hp bs pl rows n bo arr tx log buf msg fence first ws kb sel H(Hp hp H)Al
(conj(N.le_refl _)Lim)De Be0 _ Before After _ Pin).
- intros key I0.
pose proof(proj1(forallb_forall _ _)Y4U key I0)as Pass;apply andb_true_iff in Pass as[Cl B0].
change(globals entry)with(globals x);rewrite G,(Yap _ _ Cl(Yh guestFn_frame_open,op) (proj1 Mop)B0 _ _ Open).
cbn[snd];now rewrite Ge.
- intros q _ Bound1;change(w2n hp<=scratchStart)in Lim;apply Lower;lia. }
assert(Mm:mz=m).
{ pose proof(eq_trans(eq_sym Cmz0)Cm0)as Q1;injection Q1 as ->.
assert(Cs:Ya s(strlit "cm")m0)by(unfold s,Yju,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Cme).
pose proof(eq_trans(eq_sym Cs)Cm)as Q2;injection Q2 as Q2;exact Q2. }
subst mz.
assert(Zero:Yj entry m 104=panSem.Word(n2w 0)).
{ unfold Yj;rewrite Upper by(rewrite Yq by lia;lia).
refine(eq_trans(Cells 104 ltac:(lia))_);unfold Yj;rewrite(f_equal(@memory 64 _)Frame:memory s=memory w);exact Zero0. }
refine(start_pairs entry(proj1 Mx)_).
intros en1 Pro Eq1.
assert(Cells1:forall q i,Yj en1 q i=Yj entry q i)by(intros;unfold Yj;now rewrite(f_equal memory Eq1:memory en1=memory entry)).
assert(G1:globals en1=globals entry)by exact(f_equal globals Eq1).
pose proof(Yn _ _ _ _ _ _ Visit AtB)as Ventry.
assert(LateE:late_run lower(Yh guestFn_frame_start)entry).
{ intros r8 t8 Run8;pose proof(Ya6 _ _ _ _ _ _ _ _ Ventry Body Run8)as Low1;lia. }
assert(Mode:Yyq entry child cr m).
{ split;[|exact(conj Order Fresh)].
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,ca.
exact(conj Te(conj JournalE(conj Sent(conj To2(conj SenderEntry(or_intror Ke)))))). }
refine(zero_prologue en1 child m(eq_trans(f_equal(@code 64 _)Eq1)(proj1 Mx))ltac:(rewrite G1;exact Act)(eq_trans(Cells1 _ _)Link)(eq_trans(Cells1 _ _)Zero)_).
pose proof(proj1(proj2 Fc))as Roof;change(w2n child+280<=2965299200)in Roof.
refine(transfer_cells input ctxt s0 k lower entry en1 cr child m D U P(Yn _ _ _ _ _ _ Root Ventry)LateE Act Fc Link Bottom GapC Mode Pro Eq1 _ _).
rewrite Yq by lia;lia.
Qed.
End TrackCache.
End QdaR.

Module QdaS.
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
Import HostMemory.
Import extra.
Import SourceSemantics.
Import SourceSemantics Parameters.
Import Qux QZ1 Qhh QBd QH6 QNC QY QU QcMT QVy QDW QaU QgF QQ1 Qbq Qsu Quo Qrk Qcg Qcd QcOg QcR5 QcXd Q7G QcXg Qni QcQx Qk6 Qas QuE Qe7 QpV Qto QfY Qkv Qfb Qb3 Qan QnZ Qbe Qap QaF QaC QbB Qa4 QaL Qab QjZ QqG Qag QvG QoY Qxh Qwq Qwp Qv4 Qwv QBi Qjf Qiv Qe4 QlZ Qaa Qpu QjT Qj1 QkC Qmh QT QaI Qzx Qwi Qct Qgd QeI QdF QdX QBH QzY Qid Quq QfJ Qef Qb6 Qar Qet QcA QaJ QaX Qb4 QbY QbM Qaj QQ QbP Qkz Qai QJ Qac Qfy QAL QwE Qie Qia QhH Qs6 QxL QeN Qmc QaR QN QG Qd8 QnI QtX Qav Qee Qaf Qao QKx QC1 Qdr QmR QlF QaW Qly Qus QpW QcOH Qkb Qke QyR QC7 Q6A Qaz Quf Qax Qa2 QcR QdSW QdSZ QdSh QyW QdT4 QdTC Qo6 QXb Q21 QjF Qlk.
Open Scope N_scope.
Import ListNotations.
Import QbT QyO QdaF QdaP QdaR Qau QdZw.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Section TrackCache.
Context(cacheTag:Ygu).
Theorem creation_pairs {ow} sel ws kb root stack tail l input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first buf d:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Ya9 start ws ->w2n(YE bs)+64<=w2n log ->
w2n YG<=w2n ws ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->
reached YA a(Yff d)e ->Yl e=Yl a ->
evaluate(YA,a)=(ow,u) ->lower<=clock u ->
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Y8 a ->Yad a ev ->
YfY a bs pl rows n bo arr tx log builder msg fence first ->
YcB bs tx msg fence first a ev ->
Ycp a bs tx msg fence first((ev,rec)::tail) ->
Yj a ev 168=Yj a msg 152 ->YjK a msg 152 ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
YbY a tx ->
(forall spec,List.In spec tx_rows ->YfW a tx spec) ->
Ydp cacheTag a bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
pairs_ok(Yff d)e.
Proof.
intros D start builder Work High Front Before After U P Site Handler Ea Body Low Nest X Arena Pb Layout Target Chain Link Init Journal Fields Links Bundle.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site Handler))as Me.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
refine(pairs_lexical[strlit "generic_create"](Yff d)e(proj1 Me)ltac:(destruct d;vm_compute;reflexivity)_).
intros f c caller args b ls rt N L Here Enter.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
pose proof(Yac _ _ _ _ L)as Rc.
assert(b=YbB)as ->.
{ rewrite(Qci.entry_body caller _ _ _ _ _(YP _ _(proj1 Me)_ _ Rc)Enter);reflexivity. }
pose proof(YbK _ _ _ _ _ _ _ _ _ Rc Here Enter)as At.
set(en:=set_locals ls(dec_clock caller))in*.
destruct(YXl d e en(proj1 Me)At)as(pre&Pre&Eq).
pose proof(Yl43 root stack tail l input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d
D U P Site Handler Body Low Ea Nest X Arena Pb Layout Target Chain pre None Pre Logic.I)as(Flds&Cells&Words&Ix&Pass).
destruct(Yl4C input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low(proj1 X)Fr Gap Pb Arena(proj1(proj2(proj2 Layout)))Target Link Init Journal Fields Links d e Handler Ea)as(Keep&Sender).
destruct(Keep pre None Pre Logic.I)as((Banks&Buffer&_) &_).
destruct(Yl3z cacheTag sel ws kb root stack tail l input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first buf d
D Work Front Before After Bundle U P Site Handler Body Low Ea Nest X Arena Pb Layout Target pre None Pre Logic.I)as(Bpre&Spre).
assert(Reg:Yq9 cacheTag a e e ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel en).
{ split;[|exact(conj(pinned_frame cacheTag pre en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Bpre)(YdZ a pre en bs tx Eq Spre))].
refine(conj(YgV e pre en ev rec Eq(conj Banks Buffer))(conj _(conj _(conj(Yfo pre en _ _ _ _ _ _ _ _ _ _ _ _ Eq Ix)
(Yib a pre en _ _ _ _ _ _ Pass(Yof pre en _ _ _ _ _ _ Eq)))))).
- intros c0 q Fr0 Gap0 Cl Hand _ Cell.
exact(cellP_data pre en _ _ _ _(f_equal(@Yy HostMemory.HostMemory)Eq)(Cells c0 q Fr0 Gap0 Cl Hand Cell)).
- intros i Hi;unfold Yj;rewrite(f_equal memory Eq:memory en=memory pre);exact(Words i Hi). }
destruct(Sender en At)as(Seed&ca&Arg&Key&Slot).
pose proof(path_mapped _ _ _ _ Me At)as Men.
pose proof(Yn _ _ _ _ _ _ Handler At)as Rh.
refine(pairs_lexical[strlit "start_child"]YbB en(proj1 Men)ltac:(vm_compute;reflexivity)_).
intros f c1 x args1 b ls1 rt1 N1 L1 Here1 Enter1.
unfold named in N1;cbn[existsb]in N1;apply orb_true_iff in N1 as[N1|N1];[|discriminate N1];apply bool_decide_spec in N1;subst f.
assert(Time:lower<=clock x).
{ destruct(evaluate(c1,x))as[r9 t9]eqn:E9.
pose proof(Ya6 _ _ _ _ _ _ _ _(Yn _ _ _ _ _ _ Rh(Yac _ _ _ _ L1))Body E9)as T1.
pose proof(evaluate_clock _ _ _ _ E9)as T2;lia. }
pose proof(creation_code_zero lower start en x c1 args1 M(Qau.Yae _ _ _ D)U P(Yn _ _ _ _ _ _ Site Rh)Time L1 Here1)as Zero.
destruct(creation_child_site cacheTag sel ws kb ow input ctxt s0 k lower a u en e e ev rec bs pl rows n bo arr tx log buf msg fence first ca
D Work High Before After U P Site Rh Body Low Men Gap Seed Arg Key Slot Journal Reg c1 x args1 L1 Here1)as(-> &Qx&Launch&Sc).
assert(args1=YfzJ)as ->by exact(eq_sym(proj2 Here1)).
exact(start_child_pairs cacheTag sel ws kb input ctxt s0 k lower a u x e ev rec bs pl rows n bo arr tx log buf msg fence first b ls1 rt1
D Work High Before After U P Site(Yn _ _ _ _ _ _ Rh Sc)Body Low Fr Gap Journal Qx Launch Enter1 Zero).
Qed.
End TrackCache.
End QdaS.

Module QdaT.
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
Import SourceSemantics.
Import ffi.
Import Base.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import pan_commonProps.


Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QuE Qdr QpV Qto Qef Qb6 Qkv Qfb Qb3 Qet QnZ Qap QbY QbM QbP QjZ Qkz QqG Qfy QvG QoY Qxh Qwq Qwp Qv4 Qwv QBi QlZ QhH QnI Qpu QjT Qmh.


Import Qzx Qwi.

Import Qgd QeI QdF QdX Qlk QjF Qo6 QBH Qv8 QlD QrG QfT Qm7 Qia QrH.
Import BBCopy QaM.
Import Qaa Qac Qe7 Qvd Qr3 QuN QrT Qfn QaA QeC QfY QiF Qdg Qar Qb8 QhB Qd1 QU QdC Qh0 Qan QaJ QaX Qbe QaF QoH Qa4 QQ QaL Qcm Qai Qcu Qer Qew QdK QJ Qag QtQ QuG Qra Qov Qmq Qp7 Qjf Qiv Qso Qlg QqW QuQ Qu8 Qtx Qj1 QkC QkK QcJ Qcf Qcy QaR QN QhQ QG Qba Qaz Qct QtO Qe4 Qsv QfA Qq6 QdD Qie QrS Qlq QuV QrB Qae Qaj QjL Qga Qhl QbB Qab QT QaI Qrz QqX Qvj QuK Qvi QpS QuH QrU QaC Qr9 Qvm QcO Qkt QkO.




Import Qae Qap QiP QfN Qu6 Qma Qj6 Qji.


Import Qa2 QgC QeC Qa0 Qeg Qcx Qd1 QaD QkG QbH QaY QkB QbC Qk8 Qix Qnm QlQ Qh0 Qct QmT Qpk QmO QcJ Qkq Qqc QuU QdD Qwu Qwx Qq9 Qy1 QyT QoM QlB Qpj Qw6 QyF QAj QwA Qlg Qv0 Qlq QsR QkO QuI Quv Qur Qut QxM QaM Qaz Qrf Qtq QsA Qtg QaC Qtp Qtu QsY Qsf Qtk QoP Qtj.

Import Qtt.

Import QU.



Import Qbm.

Import Qbe Qnt Qcz QcO QlT Qo3 Qlc QkM Qi7 QiR Qnz Qlx QdL QgF Qcg QdB Qng QpA Qad Qme Qrn Qbj QoC Qpz Qan QrK Qi4 QiF QfY Qba Qqj Qfv Qse Qcu Qok QbB Qc4 Qa4 Qak Qi5 Qju Qne QcL Qcd QcE Qbk Qa9 QaB Qmz QcQ Qdm QaT Qkv QfV Qtd QjL Qga.

Import QrL QY QT Qah QbZ Qda Qci QdO Qd9 Qd3 Qce Qjt QZ QlN QjU QaF QmU QqQ Qiy QoB Qq5 QbI QaU QbT QaL Qns Qdk Qk1 Qab QaE Qbn QgI Qpo Qer Qj4 QdG QpQ Qew QqT Qeh Qj3 Qaf QdK Ql9 Qiu Qb7 QmD Qcy Qaa Qat QkT Qp3 QlL Qgy Qjy Qq0 Qam Qay QjH Qe7 Qk0 Qjj QtI Qdg Qau Qb3 Qs2 Qua QjM QvK Qu7 QpI Qil Qjk Quk Qvh Qvc QtU QvM QvO QvR Qrt.
Import QrQ Qe4 QtJ QoF QnX QhA QoI BBPc QrY BBJump BBSwap Qr8 Qsa Qsb Qrv Qqk BBCopy QqV QfA Qff Qcf Qh9 QkA QvY QvZ.
Import Qxc Qzp Qv5 Qwa Qv1 Qm8 QkR Qny Qt5 Qnp Qn2 Qhl Qyt Qcn Qmh QwU Qik Qln QnW Qax QcR Qo6 QeM QeO Qfm QiJ Qij Qde Qh3 Qdh QpG Qcm QAc Qzy QBq QAl QAg QBm Qyv QjF Qlk QzY Qdr Qid Quq QfJ Qef Qb6 Qar Qet QcA QaJ QaX Qb4 QbY QbM Qaj QQ QbP Qkz Qai QJ Qac Qfy QAL QwE Qie Qia QhH Qs6 QxL QeN Qmc QaR QN QG Qd8 QnI QtX Qav QmR Qas QyB Qee QlF Qly Qus QdX QdH Qk6 QaV Qzq QyO.
Open Scope N_scope.
Import QdaF QdaS QdZw.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem creation_round_pairs d input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
YqU start x bs pl rows n bo arr tx log buf msg fence first floor ->
(forall ev rec tail,YaK x ev rec tail ->YkZ bs tx msg fence first x ev) ->
reached QG.entry_call start YA s ->Yl s=Yl x ->
late_run lower YA s ->
reached YA s(Yff d)h ->Yl h=Yl s ->pairs_ok(Yff d)h.
Proof.
intros D start U Prior(Geo&Bank&Keys& (Full&Stack&Owned&Order) &Journal0&Store)Target Site Begin Late Hit Eq.
pose proof Bank as(ev&rec&tail&root&stack&Exec&Nest&Spill&_&_&Bf&_).
pose proof Journal0 as(Runtime0&_&Before&After& (e&rr&aa&ak&_&_&_&L0) &Core0&Links0&Names0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
assert(Eg:globals s=globals x)by exact(f_equal(@globals 64 _)Begin).
assert(Em:memory s=memory x)by exact(f_equal(@memory 64 _)Begin).
pose proof L0 as(Start0&Runtime1& (hq&Rows0) &Child0).
pose proof(proj1 Exec)as(Ev&Cur&_).
assert(e=ev)as ->by(pose proof(proj1 Start0)as E0;unfold YF in E0,Ev;rewrite E0 in Ev;now injection Ev).
assert(rr=rec)as ->by(pose proof(proj1(proj2 Start0))as E0;rewrite E0 in Cur;now injection Cur).
assert(Chain:YaK x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(Yhg x s root stack ev rec tail l Nest(f_equal(@Yy _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:Yad s ev)by(change(Yad(Yl s)ev);rewrite Begin;exact Bf).
pose proof(Yh2 bs pl rows n bo arr tx log buf msg fence first x s _ Begin(Store ev rec tail Chain))as Old.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YfT bs tx msg fence first x s ev Begin(Target ev rec tail Chain))as Ta.
pose proof(Yia start x bs tx msg fence first Full Stack Owned)as(AllRes&Logs).
pose proof(Yko x s bs tx msg fence first _ Em Eg(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.
 
assert(Runtime:Yam s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(YpJ s bs pl rows n bo arr tx log buf msg fence first _ Old). }
assert(Core:YoK s)by exact(Yqz x s Begin Core0).
assert(Links:Yaw s)by exact(Yce x s Begin Links0).
pose proof Runtime as(hp&old&fresh&warm&Ptr&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(Yk5 input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D Site(Yh7 s _ _ _ _ _ _ _ _ _ _ _ _ Runtime Core))as Layout.
assert(Ca:YaK s ev rec tail).
{ unfold YaK;rewrite Eg;exact(conj Ev(conj Cur(Yip x s ev rec _ Em Spill))). }
assert(Reads:YbW s bs tx).
{ destruct Core as(b1&t1&B1&T1&_&Rd);rewrite Bs in B1;injection B1 as<-;rewrite Ts in T1;injection T1 as<-;exact Rd. }
destruct(Links bs tx Bs Ts)as(Tf&Tl&_).
assert(Indexed:Ybu s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(conj Runtime(conj Reads(conj Tf Tl))).
assert(Jn:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite Eg;exact(proj1 Names0)).
assert(Ls:YgT s ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak).
{ exact(Yil x s ev rec _ _ _ _ _ _ _ _ _ _ _ _ _ _ Begin L0). }
 
destruct(Yjt input ctxt s0 k s D Site)as(block&kb&_&_&_&Key&_).
destruct(YmF input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)
as(_&ws&prior&_&Work&_&_&_&Cache&_).
assert(OwnerS:exists own,Y7 s bs tx msg fence first own/\
forall p r,List.In(p,r)(cons(ev,rec)tail) ->forall b len,YcI s p b len ->own b len/\w2n msg+176<=w2n b).
{ destruct Owned as(regions&Owner&All).
exists regions;split;[exact(Ya1 x s bs tx msg fence first Begin regions Owner)|].
intros p r I b len Item.
change(YcI(Yl s)p b len)in Item;rewrite Begin in Item.
exact(conj(All ev rec tail Chain p r I b len Item)(Stack ev rec tail Chain p r I b len Item)). }
destruct(YIT s bs pl rows n bo arr tx log buf msg fence first _ ws prior kb Old OwnerS Res ltac:(lia)Cache)
as(Reg0&item&address&inner&Place&Gaps&Loc&High&Rows&Sep).
destruct(evaluate(YA,s))as[ow u]eqn:Run.
pose proof(Late _ _ Run)as Low.
pose proof(evaluate_clock _ _ _ _ Run)as Less.
assert(Base:base_addr start=n2w sourceBase)by(unfold start;cbn[base_addr set_clock];rewrite(Yae _ _ _ D);reflexivity).
pose proof(YyG start s lower M Base U Prior Site ltac:(lia))as Arena.
pose proof Runtime as(_&_&_&_&_&_&_&Fit0&_).
pose proof(Yy4 input ctxt s0 k s bs tx log D M Site Bs Ts Jn Fit0)as KeyGap.
pose proof Ls as(_&_&Child&Wl).
pose proof(Ybp s ev 168)as C1;pose proof(Ybp s msg 152)as C2.
assert(Same:Yj s ev 168=Yj s msg 152)by(rewrite C1,C2;exact(f_equal panSem.Word(proj1 Wl))).
assert(Slot:YjK s msg 152).
{ destruct OwnerS as(own&R&_).
destruct Child as(floor0&Access).
intros h0 Ptr0.
destruct(YxN s bs tx h0 msg fence first own ev floor0 aa ak R Ptr0 Access(proj1 Wl)(proj2 Wl))as(A&_&_&_&Ra&_).
exists aa;split;[rewrite C2,<-(proj1 Wl),A;reflexivity|exact Ra]. }
refine(creation_pairs(item,(0,address))(YnQ s((ev,rec)::tail))ws kb root stack tail l input ctxt s0 k lower s u h ev rec bs pl rows n bo arr tx log msg fence first buf d
D Work KeyGap(proj1 Work)Before After U Prior Site Hit Eq Run Low Nest X Arena Buf Layout Ta Res Same Slot Jn Tf Tl _).
split;[exact Reg0|].
exists item,address,inner.
refine(conj Place(conj Gaps(conj Loc(conj High(conj _(conj Sep(conj eq_refl eq_refl))))))).
unfold Yse;cbn[fst snd];rewrite N.max_0_r;exact Rows.
Qed.
End QdaT.

Module QdaU.
Import byte.
Import QjA QOL QOk Qiz Qag QoY QMb QDo QuE QvG QLy QhT QaV QpP QdP Qax Qbq Qbg QEh QeC QDX QPG QKq QgZ Qau QaT Qa9 QxE Qca Qbk QaU Qa8 Qbn Qc8 QdW QdG QzM Qs5 QN8 QaR Qaq Qaz Qby QmR Qk6 Qas QmE QOE QGf QPw QNc QMc QcA QcZ QiU Qgp QoQ QiT Qkg Qxm QjU QxW QQP QoA Qbp Qux Qdr.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QOM QPq QON QQ0 QI0 Qtz Qar Qda Qjt QbF QaC QbI QAU Qcd QPv QC1 QRz Qni QRA QRB QRw QRC QhH QaW.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QME Qhh Qya QQQ QBd QRy QPc QN7 QBY Qef QeE QY QT QU Qke QQG QIG QEF QQA QSh QyR Qb3 Qan QaJ QZ Qap Qbh QaF Qaj Qu4 Qm5 Qkb QQ Qab QA1 Qai QJ Qac QC7 Qaa QmS QN QkE QdF QG Qad Qbi Qae Quf QNa QOo Qbo QRO QRj Qah Qci QcR QxJ Qb6 QJk Qaf Qgu QAe Qmi QM6 Qa3 Qmp Qao Qjh QjV Qak QaK QaG Qa2 Qqy Qvu QB2 QFa Qav Qj3 QbT.

Import QyW QRW QSm QjF Qlk.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation YjW:=(Yh guestFn_frame_start).
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem.
Import Ast.
Import Qbg QT QU Qax Qdv QdG Qag Qaf Qao QJ QN Qam.

Import QHM Qa6i Qa6r Qa2j QaAK Qgw QacM Qbw Qbl Qbx QdZw.
Local Opaque evaluate Yi guestAst.
 
Module G1.
Definition msm_body:=Yh guestFn_pre_bls_g1_msm.
Definition pair_mark(p:prog 64):bool:=match p with Dec x _ _ _=>bool_decide(x=strlit "msg") &&hasc(strlit "bls_g1_msm_exec")p|_=>false end.
Example pair_marked:pair_mark msm_body=true.
Proof. vm_compute;reflexivity. Qed.
Definition pair_users:list funname:=Eval vm_compute in Nat.iter 24 more_users[strlit "pre_bls_g1_msm"].
Definition apart f:=negb(in_list pair_users f).
Example apart_closed:forallb(YaG pair_mark apart)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition pairs_ok {F}(root:prog 64)(s:state 64 F):=forall e,reached root s msm_body e ->frame_values e.
Theorem pairs_lexical {F}(names:list funname)(root:prog 64)(s:state 64 F):code s=Yi ->
excludes_site pair_mark(fun f=>named names f||apart f)root=true ->
(forall f c x args b ls rt,named names f=true ->lreach root s c x ->YN c f args ->QJ.entry_call x f args b ls rt ->
pairs_ok b(set_locals ls(dec_clock x))) ->pairs_ok root s.
Proof.
intros C O All e At.
destruct(Yop pair_mark(named names)apart apart_closed root s _ e C O At ltac:(vm_compute;reflexivity))
as(f&c&x&args&b&ls&rt&N&L&Here&En&In).
exact(All f c x args b ls rt N L Here En e In).
Qed.
 
Local Abbreviation check_name:=(strlit "pre_bls_g1_msm").
Lemma leaf_never_falls {F}(s t:state 64 F)name:evaluate(Yld name,s)=(None,t) ->False.
Proof.
unfold Yld;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
destruct(evaluate(panLang.Call _ _ _,s))as[[o|]u];[discriminate|].
rewrite evaluate_eqn;cbn[evaluate_body eval];destruct(_<=? _);discriminate.
Qed.
Lemma arm_falls {F} i name(s u:state 64 F):evaluate(If(pre_guard i)(Yld name)panLang.Skip,s)=(None,u) ->u=s.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s(pre_guard i))as[[[w]|fs|nm fs]|];try discriminate.
destruct(negb _);[intro E;destruct(leaf_never_falls _ _ _ E)|rewrite evaluate_eqn;cbn[evaluate_body];congruence].
Qed.
Fixpoint last_free p(plan:pre_plan p):bool:=match plan with Last q=>negb(hasc check_name q)|Arm _ _ _ r=>last_free _ r end.
Lemma leaf_site {F} name(s x:state 64 F)c a:lreach(Yld name)s c x ->YN c check_name a ->x=s.
Proof.
intros L Here;unfold Yld in L;destruct(YeD _ _ _ _ _ L)as[(-> &_)|[In|(u&_&Bad)]];[contradiction Here| |].
- destruct(YXi _ _ _ _ In)as[(_& ->)|(b&v&Down&_)];[reflexivity|inversion Down].
- exfalso;exact(YgA _ _ _ _ _ _ Bad Here eq_refl).
Qed.
Lemma arm_site {F} p(plan:pre_plan p):last_free p plan=true ->forall(s x:state 64 F)c a,lreach p s c x ->YN c check_name a ->x=s.
Proof.
induction plan as[p|i name tail rest IH];cbn[last_free];intros Free s x c a L Here.
- apply negb_true_iff in Free;exfalso;exact(YgA _ _ _ _ _ _ L Here Free).
- unfold YaVc in L;destruct(YeD _ _ _ _ _ L)as[(-> &_)|[In|(u&Run&Tail)]];[contradiction Here| |].
+destruct(YXi _ _ _ _ In)as[(-> &_)|(b&v&Down&Later)];[contradiction Here|].
inversion Down;subst;match type of Later with context[if ?g then _ else _]=>destruct g end;[exact(leaf_site _ _ _ _ _ Later Here)|].
exfalso;exact(YgA _ _ _ _ _ _ Later Here eq_refl).
+rewrite<-(arm_falls _ _ _ _ Run);exact(IH Free _ _ _ _ Tail Here).
Qed.
Example route_free:last_free _ YaVd=true.
Proof. vm_compute;reflexivity. Qed.
 
Example wrapper_inside:match msm_body with Dec _ _ _ q=>excludes_site pair_mark apart q|_=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Lemma wrapper_once {F}(s e:state 64 F):code s=Yi ->reached msm_body s msm_body e ->e=s.
Proof.
intros C R;destruct(Ya2 _ _ _ _ R)as[(_&E)|(q&u&Edge&Tail)];[first[exact E|exact(eq_sym E)]|exfalso].
pose proof wrapper_inside as In;pose proof(Yfb _ _ _ _ C Edge)as Cu.
destruct msm_body eqn:Shape;try discriminate In.
inversion Edge;subst.
pose proof(YaT pair_mark apart apart_closed _ _ _ _ Cu In Tail)as Bad;rewrite<-Shape in Bad.
rewrite pair_marked in Bad;discriminate Bad.
Qed.
Theorem route_msm {F}(s:state 64 F):code s=Yi ->frame_values s ->pairs_ok YNK s.
Proof.
intros C V;refine(pairs_lexical[check_name]YNK s C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En e In.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
pose proof(arm_site _ YaVd route_free _ _ _ _ L Here)as ->.
assert(b=msm_body)as ->by(rewrite(Qci.entry_body s _ _ _ _ _ C En);reflexivity).
rewrite(wrapper_once _ _(C:code(set_locals ls(dec_clock s))=Yi)In).
exact(frame_values_preserved s _ eq_refl V).
Qed.

End G1.
Module G2.
Definition msm_body:=Yh guestFn_pre_bls_g2_msm.
Definition pair_mark(p:prog 64):bool:=match p with Dec x _ _ _=>bool_decide(x=strlit "msg") &&hasc(strlit "bls_g2_msm_exec")p|_=>false end.
Example pair_marked:pair_mark msm_body=true.
Proof. vm_compute;reflexivity. Qed.
Definition pair_users:list funname:=Eval vm_compute in Nat.iter 24 more_users[strlit "pre_bls_g2_msm"].
Definition apart f:=negb(in_list pair_users f).
Example apart_closed:forallb(YaG pair_mark apart)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition pairs_ok {F}(root:prog 64)(s:state 64 F):=forall e,reached root s msm_body e ->frame_values e.
Theorem pairs_lexical {F}(names:list funname)(root:prog 64)(s:state 64 F):code s=Yi ->
excludes_site pair_mark(fun f=>named names f||apart f)root=true ->
(forall f c x args b ls rt,named names f=true ->lreach root s c x ->YN c f args ->QJ.entry_call x f args b ls rt ->
pairs_ok b(set_locals ls(dec_clock x))) ->pairs_ok root s.
Proof.
intros C O All e At.
destruct(Yop pair_mark(named names)apart apart_closed root s _ e C O At ltac:(vm_compute;reflexivity))
as(f&c&x&args&b&ls&rt&N&L&Here&En&In).
exact(All f c x args b ls rt N L Here En e In).
Qed.
 
Local Abbreviation check_name:=(strlit "pre_bls_g2_msm").
Lemma leaf_never_falls {F}(s t:state 64 F)name:evaluate(Yld name,s)=(None,t) ->False.
Proof.
unfold Yld;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
destruct(evaluate(panLang.Call _ _ _,s))as[[o|]u];[discriminate|].
rewrite evaluate_eqn;cbn[evaluate_body eval];destruct(_<=? _);discriminate.
Qed.
Lemma arm_falls {F} i name(s u:state 64 F):evaluate(If(pre_guard i)(Yld name)panLang.Skip,s)=(None,u) ->u=s.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s(pre_guard i))as[[[w]|fs|nm fs]|];try discriminate.
destruct(negb _);[intro E;destruct(leaf_never_falls _ _ _ E)|rewrite evaluate_eqn;cbn[evaluate_body];congruence].
Qed.
Fixpoint last_free p(plan:pre_plan p):bool:=match plan with Last q=>negb(hasc check_name q)|Arm _ _ _ r=>last_free _ r end.
Lemma leaf_site {F} name(s x:state 64 F)c a:lreach(Yld name)s c x ->YN c check_name a ->x=s.
Proof.
intros L Here;unfold Yld in L;destruct(YeD _ _ _ _ _ L)as[(-> &_)|[In|(u&_&Bad)]];[contradiction Here| |].
- destruct(YXi _ _ _ _ In)as[(_& ->)|(b&v&Down&_)];[reflexivity|inversion Down].
- exfalso;exact(YgA _ _ _ _ _ _ Bad Here eq_refl).
Qed.
Lemma arm_site {F} p(plan:pre_plan p):last_free p plan=true ->forall(s x:state 64 F)c a,lreach p s c x ->YN c check_name a ->x=s.
Proof.
induction plan as[p|i name tail rest IH];cbn[last_free];intros Free s x c a L Here.
- apply negb_true_iff in Free;exfalso;exact(YgA _ _ _ _ _ _ L Here Free).
- unfold YaVc in L;destruct(YeD _ _ _ _ _ L)as[(-> &_)|[In|(u&Run&Tail)]];[contradiction Here| |].
+destruct(YXi _ _ _ _ In)as[(-> &_)|(b&v&Down&Later)];[contradiction Here|].
inversion Down;subst;match type of Later with context[if ?g then _ else _]=>destruct g end;[exact(leaf_site _ _ _ _ _ Later Here)|].
exfalso;exact(YgA _ _ _ _ _ _ Later Here eq_refl).
+rewrite<-(arm_falls _ _ _ _ Run);exact(IH Free _ _ _ _ Tail Here).
Qed.
Example route_free:last_free _ YaVd=true.
Proof. vm_compute;reflexivity. Qed.
 
Example wrapper_inside:match msm_body with Dec _ _ _ q=>excludes_site pair_mark apart q|_=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Lemma wrapper_once {F}(s e:state 64 F):code s=Yi ->reached msm_body s msm_body e ->e=s.
Proof.
intros C R;destruct(Ya2 _ _ _ _ R)as[(_&E)|(q&u&Edge&Tail)];[first[exact E|exact(eq_sym E)]|exfalso].
pose proof wrapper_inside as In;pose proof(Yfb _ _ _ _ C Edge)as Cu.
destruct msm_body eqn:Shape;try discriminate In.
inversion Edge;subst.
pose proof(YaT pair_mark apart apart_closed _ _ _ _ Cu In Tail)as Bad;rewrite<-Shape in Bad.
rewrite pair_marked in Bad;discriminate Bad.
Qed.
Theorem route_msm {F}(s:state 64 F):code s=Yi ->frame_values s ->pairs_ok YNK s.
Proof.
intros C V;refine(pairs_lexical[check_name]YNK s C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En e In.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
pose proof(arm_site _ YaVd route_free _ _ _ _ L Here)as ->.
assert(b=msm_body)as ->by(rewrite(Qci.entry_body s _ _ _ _ _ C En);reflexivity).
rewrite(wrapper_once _ _(C:code(set_locals ls(dec_clock s))=Yi)In).
exact(frame_values_preserved s _ eq_refl V).
Qed.

End G2.
End QdaU.

Module QdaV.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.


Import Ast.
Import Qjm Qa6l QT QU Qx3 Qa1b QbL QN Qa0h QB0.
Open Scope N_scope.

Import Qa6m Qa0 QaD.
Local Opaque evaluate.
Import Qda8.
Section FixedWidth.
Variable d:N.
Hypothesis width:0<d<=1000.
Definition division_state {F} (s:state 64 F)a(i:N):=exists iw q r,
Ya s(strlit "a")a/\Ya s(strlit "b") (n2w d) /\
Ya s(strlit "i")iw/\Ya s(strlit "q")q/\Ya s(strlit "r")r/\
w2n iw=i/\ prefix_division d(w2n a)i(w2n q) (w2n r).
Local Ltac slots:=unfold Ya in*;cbn[set_var set_locals locals]in*;repeat rewrite FLOOKUP_UPDATE;auto.
Lemma shift_wide {F} (s:state 64 F)a i r:Ya s(strlit "a")a ->Ya s(strlit "i")i ->
Ya s(strlit "r")r ->w2n i<64 ->w2n r<1000 ->
eval s Yb4n=Some(ValWord(n2w(Yb4j(w2n a)(w2n i)(w2n r)))).
Proof.
intros A I R Small Low;pose proof(Yb4r _ _ _ A I Small)as Bit.
unfold Yb4n;cbn[eval extra.OPT_MMAP local_arg];rewrite R,Bit.
set(b:=w2n a/2^w2n i mod 2).
change(Some(ValWord(word_or(word_lsl r 1) (word_or(n2w b)(n2w 0))))=
Some(ValWord(n2w(2*w2n r+b)))).
rewrite YaLS;replace r with(n2w(w2n r):word 64)at 1 by apply n2w_w2n.
rewrite word_lsl_n2w;change(dimindex 64-1<?1)with false;unfold word_or.
rewrite !w2n_n2w;assert(B:b<2)by(unfold b;apply N.mod_lt;discriminate).
rewrite !N.mod_small by(change(dimword 64)with 18446744073709551616;change(2^1)with 2;lia).
rewrite N.lor_comm,pack_lanes by exact B;change(2^1)with 2;replace(b+w2n r*2)with(2*w2n r+b)by ring;reflexivity.
Qed.
Lemma division_iteration {F} (s t:state 64 F)a j:
j<64 ->division_state s a(N.succ j) ->evaluate(Yb4p,s)=(None,t) ->division_state t a j.
Proof.
intros Bits(iw&q&r&A&B&I&Q&R&Index&Inv)Run.
destruct(Ya4 _ _ _ _ Run)as(u&Dec&Tail).
destruct(YcX _ _ _ _ Dec)as(iv&V& ->).
cbn[eval extra.OPT_MMAP]in V;rewrite I in V;injection V as<-.
set(jw:=(iw-n2w 1)%w);set(u:=set_var(strlit "i")(ValWord jw)s)in*.
assert(J:w2n jw=j)by(unfold jw;rewrite word_sub_w2n;[change(w2n(n2w 1:word 64))with 1;lia|apply WORD_LS;change(1<=w2n iw);lia]).
destruct(Ya4 _ _ _ _ Tail)as(z&Shift&Branch).
destruct(YcX _ _ _ _ Shift)as(rv&V& ->).
assert(Low:w2n r<d)by(destruct Inv as(? &_&_&L);exact L).
change(eval u Yb4n=Some rv)in V.
rewrite(shift_wide u a jw r ltac:(unfold u;slots)ltac:(unfold u;slots)ltac:(unfold u;slots)ltac:(lia)ltac:(lia)),J in V.
injection V as<-;set(v:=Yb4j(w2n a)j(w2n r))in*.
set(z:=set_var(strlit "r")(ValWord(n2w v))u)in*.
assert(Fit:v<dimword 64)by(unfold v,Yb4j;pose proof(N.mod_lt(w2n a/2^j)2 ltac:(discriminate));change(dimword 64)with 18446744073709551616;lia).
assert(Zr:Ya z(strlit "r")(n2w v))by(unfold z;slots).
assert(Zb:Ya z(strlit "b")(n2w d))by(unfold z,u;slots).
pose proof(division_bit d(proj1 width)_ _ _ _ Inv)as Step;cbv zeta in Step;fold v in Step.
change(evaluate(Yb4o,z)=(None,t))in Branch.
rewrite evaluate_eqn in Branch;cbn[Yb4o evaluate_body eval QB0.local_arg]in Branch;rewrite Zr,Zb in Branch.
cbn[ValWord word_cmp]in Branch.
rewrite word_lo_w2n in Branch;assert(Dw:w2n(n2w d:word 64)=d)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;lia]);rewrite Dw in Branch.
rewrite w2n_n2w,N.mod_small in Branch by exact Fit.
destruct(v<?d)eqn:Less;try rewrite Less in Step.
- change(evaluate(panLang.Skip,z)=(None,t))in Branch;rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;injection Branch as<-.
exists jw,q,(n2w v);repeat split;try(unfold z,u;slots);try exact J.
rewrite w2n_n2w,N.mod_small by exact Fit;exact Step.
- destruct(Ya4 _ _ _ _ Branch)as(y&Sub&Write).
destruct(YcX _ _ _ _ Sub)as(rv&V& ->).
cbn[eval QB0.local_arg extra.OPT_MMAP]in V;rewrite Zr,Zb in V;injection V as<-.
set(rw:=(n2w v-n2w d)%w:word 64);set(y:=set_var(strlit "r")(ValWord rw)z)in*.
destruct(YcX _ _ _ _ Write)as(val&V& ->).
change(eval y Yb4I=Some val)in V.
rewrite(Yb4t y q jw ltac:(unfold y,z,u;slots)ltac:(unfold y,z,u;slots)ltac:(lia)),J in V;injection V as<-.
exists jw,(n2w(N.lor(w2n q)(2^j))),rw;repeat split;try(unfold y,z,u;slots);try exact J.
assert(High:d<=v)by(apply N.ltb_ge;exact Less).
assert(Rw:w2n rw=v-d).
{ unfold rw;rewrite word_sub_w2n;[rewrite Dw,w2n_n2w,N.mod_small by exact Fit;reflexivity|apply WORD_LS;rewrite Dw;rewrite w2n_n2w,N.mod_small by exact Fit;exact High]. }
rewrite Rw,w2n_n2w,N.mod_small;[exact Step|].
change(N.lor(w2n q)(2^j)<2^64);apply Yb4M;[lia|exact(w2n_lt q)|apply N.pow_lt_mono_r;lia].
Qed.

End FixedWidth.
End QdaV.

Module QdaW.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.


Import Ast.
Import Qjm Qa6l QT QU Qx3 Qa1b QbL QN Qa0h QB0.
Open Scope N_scope.

Import Qa6m Qa0 QaD Qa6n Qhu QaZ.
Local Opaque evaluate.
Import Qa6o Qda8 QdaV.
Section FixedWidth.
Variable d:N.
Hypothesis width:0<d<=1000.
Lemma division_loop_exit {F} (s t:state 64 F)a i:
i<=64 ->division_state d s a i ->evaluate(Yb4q,s)=(None,t) ->division_state d t a 0.
Proof.
revert s;induction i using(well_founded_induction N.lt_wf_0).
intros s Small Inv E.
destruct Inv as(iw&q&r&A&B&I&Q&R&Index&D).
rewrite evaluate_eqn in E;cbn[Yb4q evaluate_body]in E;rewrite fix_clock_evaluate in E.
cbn[Ya2N eval]in E;rewrite I in E;cbn[ValWord word_cmp]in E;rewrite word_lt_Zs in E.
assert(Signed:Zs iw=Z.of_N i).
{ unfold Zs;change(INT_MIN 64)with 9223372036854775808;rewrite Index;destruct(N.leb_spec 9223372036854775808 i);[lia|reflexivity]. }
rewrite Signed in E;change(Zs(n2w 0:word 64))with 0%Z in E.
destruct(Z.ltb_spec 0(Z.of_N i))as[Pos|Zero].
- destruct(clock s=?0);[discriminate|].
destruct(evaluate(Yb4p,dec_clock s))as[res u]eqn:Body.
destruct(Yb4Q Yb4p eq_refl _ _ _ Body)as[Ok|Bad];subst res;[|discriminate].
assert(Succ:i=N.succ(i-1))by lia.
apply(H(i-1)ltac:(lia)u ltac:(lia));[|exact E].
apply(division_iteration d width(dec_clock s)u a(i-1)ltac:(lia));[|exact Body].
rewrite<-Succ;exists iw,q,r;repeat split;assumption.
- assert(Z:i=0)by lia;rewrite Z in D,Index;injection E as<-;exists iw,q,r;repeat split;assumption||reflexivity.
Qed.
Definition quotient_result(a:word 64):=panSem.RStruct[ValWord(n2w(w2n a/d):word 64);ValWord(n2w(w2n a mod d):word 64)].
Local Ltac slots:=unfold Ya in*;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;auto.
Lemma initialized_answer {F} (s t:state 64 F)a val:
Ya s(strlit "a")a ->Ya s(strlit "b")(n2w d) ->
evaluate(Yb4v,s)=(Some(panSem.Return val),t) ->val=quotient_result a.
Proof.
intros A B E;destruct(returned_decl _ _ _ _ _ _ _ E)as(q0&t1&Init&B1&_);injection Init as<-.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(r0&t2&Init&B2&_);injection Init as<-.
destruct(returned_decl _ _ _ _ _ _ _ B2)as(i0&t3&Init&B3&_);injection Init as<-.
set(entry:=set_var(strlit "i")(ValWord(n2w 64))(set_var(strlit "r")(ValWord(n2w 0))(set_var(strlit "q")(ValWord(n2w 0))s))).
change(evaluate(Seq Yb4q Yb4u,entry)=(Some(panSem.Return val),t3))in B3.
rewrite evaluate_eqn in B3;cbn[evaluate_body]in B3;rewrite fix_clock_evaluate in B3.
destruct(evaluate(Yb4q,entry))as[[res|]u]eqn:L.
{ injection B3 as -> ->;exfalso;exact(YL3(fun _=>false) (fun _=>False)ltac:(intros e X;discriminate X)Yb4q eq_refl _ _ _ L). }
assert(Init:division_state d entry a 64).
{ exists(n2w 64),(n2w 0),(n2w 0);repeat split;try(unfold entry;slots);apply division_initial;[lia|exact(w2n_lt a)]. }
destruct(division_loop_exit entry u a 64 ltac:(lia)Init L)as(iw&q&r&_&_&_&Q&R&_&D).
destruct(division_answer d _ _ _ D)as(Qu&Re).
rewrite evaluate_eqn in B3;cbn[Yb4u evaluate_body eval local_arg extra.OPT_MMAP]in B3;rewrite Q,R in B3.
cbn[option.OPTION_BIND option_map]in B3;destruct(_<=?_)in B3;[injection B3 as<- _|discriminate].
unfold quotient_result;rewrite<-Qu,<-Re,!n2w_w2n;reflexivity.
Qed.

Theorem guest_divide_fixed_width {F} (s t:state 64 F)a val:
Ya s(strlit "a")a ->Ya s(strlit "b")(n2w d) ->
evaluate(Yh guestFn_udivmod,s)=(Some(panSem.Return val),t) ->val=quotient_result a.
Proof.
intros A B E;rewrite division_shape,evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(Dw:w2n(n2w d:word 64)=d)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
assert(Ne:(n2w d:word 64)<>n2w 0)by(intro Eq;rewrite Eq in Dw;change(0=d)in Dw;lia).
assert(Guard:evaluate(Yb4w,s)=(None,s)).
{ rewrite evaluate_eqn;cbn[Yb4w Yh guestFn_udivmod body evaluate_body eval];rewrite B.
cbn[ValWord word_cmp];destruct(bool_decide((n2w d:word 64)=n2w 0))eqn:D;[apply bool_decide_spec in D;contradiction|].
change(evaluate(panLang.Skip,s)=(None,s));rewrite evaluate_eqn;reflexivity. }
rewrite Guard in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(Cond:eval s(Cmp Lower(local_arg "a") (local_arg "b"))=
Some(ValWord(if w2n a<?d then n2w 1 else n2w 0))).
{ cbn[local_arg eval];rewrite A,B;cbn[ValWord word_cmp];rewrite word_lo_w2n,Dw;reflexivity. }
rewrite(evaluate_eqn Yb4x s)in E.
change Yb4x with(If(Cmp Lower(local_arg "a")(local_arg "b"))
(panLang.Return(panLang.RStruct[panLang.Const(n2w 0);local_arg "a"]))panLang.Skip)in E.
cbn[evaluate_body]in E;rewrite Cond in E;destruct(N.ltb_spec(w2n a)d)as[Small|Large].
- change(match evaluate(panLang.Return(panLang.RStruct[panLang.Const(n2w 0);local_arg "a"]),s)with
|(None,u)=>evaluate(Yb4v,u)|(Some _ as res,u)=>(res,u)end=(Some(panSem.Return val),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval local_arg extra.OPT_MMAP]in E;rewrite A in E.
cbn[option.OPTION_BIND option_map]in E;destruct(_<=?_)in E;[injection E as<- _|discriminate].
unfold quotient_result;rewrite N.div_small,N.mod_small by exact Small;rewrite n2w_w2n;reflexivity.
- change(match evaluate(panLang.Skip,s)with
|(None,u)=>evaluate(Yb4v,u)|(Some _ as res,u)=>(res,u)end=(Some(panSem.Return val),t))in E.
rewrite(evaluate_eqn panLang.Skip s)in E;exact(initialized_answer s t a val A B E).
Qed.

End FixedWidth.
End QdaW.

Module QdaX.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaN QJ Qa6h Qa6i Qa6k Qak QN QU QQ Qa2u.
Open Scope N_scope.

Import Qa6o Qa6l QoD QU QT QQ Qbm Qaa.
Import extra.
Import QdaW Qa6m QdZw QkL QhI QcD.
Example udivmod_declaration:FLOOKUP Yi(strlit "udivmod")=
Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_udivmod,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi evaluate.
Import Qag QcD.
Lemma division_preserves_frame {F} (s t:state 64 F)r d:
(d=160 \/d=288 \/d=1000) ->
code s=Yi ->Ya s(strlit "b")(n2w d) ->
evaluate(Yh guestFn_udivmod,s)=(r,t) ->Yy t=Yy s.
Proof.
intros Width C B E;rewrite division_shape,evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(Guard:evaluate(Yb4w,s)=(None,s)).
{ rewrite evaluate_eqn;cbn[Yb4w Yh guestFn_udivmod body evaluate_body eval];rewrite B.
destruct Width as[-> | [-> | ->]];change(evaluate(panLang.Skip,s)=(None,s));rewrite evaluate_eqn;reflexivity. }
rewrite Guard in E;exact(Yf5 no_reads Yg5(Seq Yb4x Yb4v)ltac:(reflexivity)s t r C E).
Qed.
Lemma YlJh {F}(s mid:state 64 F)d n pc ls rt v:
(d=160 \/d=288 \/d=1000) ->code s=Yi ->
lookup_code(code s)(strlit "udivmod")[ValWord n;ValWord(n2w d)]=Some(pc,(ls,rt)) ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),mid) ->
v=QdaW.quotient_result d n/\Yy mid=Yy s.
Proof.
intros Width C Look Run.
unfold lookup_code in Look;rewrite C,udivmod_declaration in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate].
lazymatch type of Run with evaluate(_,?entry)=_=>split;[exact(guest_divide_fixed_width d ltac:(lia)entry mid n v eq_refl eq_refl Run)|exact(division_preserves_frame entry mid _ d Width C eq_refl Run)]end.
Qed.
Definition bytes(g:bool):N:=if g then 160 else 288.
Definition multiplier(g:bool):N:=if g then 12000 else 22500.
Definition discount(g:bool):N:=if g then 519 else 524.
Definition limit(g:bool):N:=if g then 4817 else 2544.
Lemma YlJi g n:
n<=2^32 ->
let k:=n/bytes g in
(128<k ->w2n(n2w(w2n(n2w(k*multiplier g*discount g):word 64)/1000):word 64)<=30002500) ->
k<=limit g.
Proof.
intros Size k Paid;destruct(N.le_gt_cases k 128)as[H|H];[destruct g;cbn[limit];lia|].
specialize(Paid ltac:(lia)).
assert(Small:k<=2^32)by(unfold k;destruct g;cbn[bytes];lia).
destruct g;cbn[multiplier discount limit]in*;rewrite !w2n_n2w in Paid;change(dimword 64)with 18446744073709551616 in Paid;rewrite !N.mod_small in Paid by lia;lia.
Qed.
End QdaX.

Module QdaY.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaN QJ Qa6h Qa6i Qa6k Qak QN QU QQ Qa2u.
Open Scope N_scope.

Import Qa6o Qa6l QoD QU QT QQ Qbm Qaa.
Import extra.
Import QdaW Qa6m QdZw QkL QhI QcD Qag QdaX.
Import lemmas.
Import ListNotations.
Definition YlJj(g:bool):list(exp 64):=
[Panop Mul[Panop Mul[Var Local(strlit "k");panLang.Const(n2w(multiplier g))];Var Local(strlit "discount")];panLang.Const(n2w 1000)].
Lemma YlJk {F} g(s mid:state 64 F)k pc ls rt v:
code s=Yi ->Ya s(strlit "k")(n2w k) ->Ya s(strlit "discount")(n2w(discount g)) ->
QJ.entry_call s(strlit "udivmod")(YlJj g)pc ls rt ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),mid) ->
v=QdaW.quotient_result 1000(n2w(k*multiplier g*discount g)) /\Yy mid=Yy s.
Proof.
intros C K D(vs&Args&Look&_)Run.
cbn[YlJj extra.OPT_MMAP eval]in Args;rewrite K,D in Args.
change(Some[ValWord(((n2w k:word 64)*n2w(multiplier g))*n2w(discount g))%w;ValWord(n2w 1000)]=Some vs)in Args.
rewrite !word_mul_n2w in Args;injection Args as<-.
exact(YlJh s mid 1000 _ pc ls rt v ltac:(lia)C Look Run).
Qed.
End QdaY.

Module QdaZ.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaN QJ Qa6h Qa6i Qa6k Qak QN QU QQ Qa2u.
Open Scope N_scope.

Import Qa6o Qa6l QoD QU QT QQ Qbm Qaa.
Import extra.
Import QdaW Qa6m QdZw QkL QhI QcD.
Import asm.
Import lemmas.
Import QdaX Qag QcD.
Local Opaque evaluate Yi.
Definition YlJl(g:bool):prog 64:=Yh(if g then guestFn_bls_g1_msm_discount else guestFn_bls_g2_msm_discount).
Definition YlJm(g:bool):=if g then strlit "bls_g1_msm_discount" else strlit "bls_g2_msm_discount".
Lemma YlJn {F} g(s t:state 64 F)k v:
Ya s(strlit "k")k ->128<w2n k ->
evaluate(YlJl g,s)=(Some(panSem.Return v),t) ->
v=ValWord(n2w(discount g)).
Proof.
intros K Big E.
assert(Test:eval s(Cmp Lower(panLang.Const(n2w 128)) (Var Local(strlit "k")))=Some(ValWord(n2w 1))).
{ cbn[eval];rewrite K;cbn[ValWord word_cmp];rewrite word_lo_w2n.
change(w2n(n2w 128:word 64))with 128;rewrite(proj2(N.ltb_lt _ _)Big);reflexivity. }
destruct g;unfold YlJl,Yh in E;cbn[guestFn_bls_g1_msm_discount guestFn_bls_g2_msm_discount body]in E;
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;
rewrite(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E;rewrite Test in E;
cbn[ValWord]in E;
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;destruct(_<=?_)in E;try discriminate;injection E as<- _;reflexivity.
Qed.
Lemma YlJo {F} g(s mid:state 64 F)k p ls rt v:
code s=Yi ->Ya s(strlit "k")k ->
entry_call s(YlJm g) [Var Local(strlit "k")]p ls rt ->
evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return v),mid) ->
Yy mid=Yy s/\(128<w2n k ->v=ValWord(n2w(discount g))).
Proof.
intros C K(vs&Args&Look&_)Run.
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
assert(D:FLOOKUP Yi(YlJm g)=Some([(strlit "k",One)],(YlJl g,One)))by(destruct g;vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate].
lazymatch type of Run with evaluate(_,?en)=_=>split;[exact(Yf5 no_reads Yg5(YlJl g)ltac:(destruct g;reflexivity)en mid _ C Run)|intro H;exact(YlJn g en mid k v eq_refl H Run)]end.
Qed.
End QdaZ.

Module Qdaa.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbL QTP Qvk QTX QUe QTY QTZ Qvx QJ Qa2v Qa3b Qa2u QcV QkJ Qa3d Qa3W QbW QaE Qat QQ QaN QaD Qa6A.
Import extra.
Import Qa6B QaP Qi0 QO8 Qa6C Qa3a Qa2v Qa3W Qa3b Qa2i Qa2Z Qa24 Qh6 Qa2d Qa6E QfI QcD Qhm Qa2V Qa2a QeY Qa2Y Qig Qa21 Qa6 Qa2c.
Import lemmas.
Import Qa2i Qa6U Qa6 Qvk Qa0h Qa1b Qa24 QaG Qa5n Qa6V QB7 Qa6e QQt Qa6f Qa6g Qay QZ Qdt.
Import alignment.
Import QAH Qo0 Qbc Qvl Qa6D QbS QEM QdY Qdl QtG Qa0t Qa5B Qa2j.

Import QaN QJ Qa6h Qa6i Qa6k Qak QN Qa2u.

Import Qa6o Qa6l QoD QU QT QQ Qbm Qaa Qag QcD.
Import Classical.
Import Qab.
Import Base Classical.
Import QaE Qc7 Qat Qc2 QT QN QQ QbW Qnn Qav Qc9 QbS QBr QJ QoD Qa6i Qa6k Qa6B Qbr QSH Qa6j Qa6D Qa2u QaN QcV QkJ Qvl Qa5U QUJ QAQ Qa6f Qa2j Qa5q Qbm Qa5B QU Qa5p QlX.
Import Qc0 Qap QjK Qzt QY Qak MessageFields.
Import Qa6p.
Import panSem.
Import QN QT QU Qak QY Qag QQ Qay QaN Qdt Qgw QaZ QJ Qsg QlX Qc0 Qab Qa6h Qa6i QoD Qa6q Qa6r.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdZx QdaB QdZw QkL QhI QdaA.
Import ListNotations.
Definition YlJp:exp 64:=RField 0(Var Local(strlit "gasq")).
Definition YlJq:prog 64:=panLang.Call(Some(None,None))(strlit "charge_gas")[YlJp].
Lemma YlJr {F}(s t:state 64 F)ev gas q:
code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
Yj s ev 64=panSem.Word gas ->w2n gas<=30002500 ->
eval s YlJp=Some(ValWord q) ->evaluate(YlJq,s)=(None,t) ->w2n q<=30002500.
Proof.
intros C V G Cap A Run.
unfold YlJq in Run.
destruct(YbC _ _ _ _ _ Run Logic.I)as(vs&p&ls&sh&ret&mid&Args&Look&Call&_).
cbn[extra.OPT_MMAP]in Args;rewrite A in Args;injection Args as<-.
rewrite C,YaTF in Look;injection Look as<- <- <-.
pose proof Call as Call0.
destruct(returned_decl _ _ _ _ _ _ _ Call)as(v&u&Loaded&_).
lazymatch type of Loaded with eval ?entry _=Some _=>
pose proof(YWf entry(Yfn(strlit "ev")64)_ v(Ydx entry _ ev 64 V)Loaded)as DM;
pose proof(YeI entry ev 64 gas V DM G)as Gas;
destruct(Y2w entry mid ev gas q ret V eq_refl Gas Call0)as(after&_&Paid)
end.
lia.
Qed.
End Qdaa.

Module Qdab.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaN QJ Qa6h Qa6i Qa6k Qak QN QU QQ Qa2u.
Open Scope N_scope.

Import Qa6o Qa6l QoD QU QT QQ Qbm Qaa.
Import extra.
Import QdaW Qa6m QdZw QkL QhI QcD Qag QdaX.
Import lemmas.
Import ListNotations.
Import QY QdaY QdaZ Qdaa QlX QSH Qab.
Definition YlJs(p:prog 64):bool:=match p with Seq(panLang.Call _ f _)_=>bool_decide(f=strlit "charge_gas")|_=>false end.
Definition YlJt g(q:prog 64):prog 64:=
DecCall(strlit "discount")One(YlJm g)[Var Local(strlit "k")]
(DecCall(strlit "gasq")(Comb[One;One])(strlit "udivmod")(YlJj g)(Seq YlJq q)).
Lemma YlJu {F} g n(s u t:state 64 F)ev gas q:
mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
Yj s ev 64=panSem.Word gas ->w2n gas<=30002500 ->n<=2^32 ->
Ya s(strlit "k")(n2w(n/bytes g)) ->
caller_path YlJs(Seq YlJq q)u(YlJt g q)s ->
evaluate(YlJq,u)=(None,t) ->
Ya u(strlit "k")(n2w(n/bytes g)) /\n/bytes g<=limit g.
Proof.
intros M Ev Gas Cap Fit K P Paid.
pose proof(path_mapped _ _ _ _ M(YR6 _ _ _ _ _ P _ _(reached_root _ _)))as Mu.
unfold YlJt in P.
destruct(Yb54 _ _ _ _ _ _ _ _ _ eq_refl P)as(pc&ls&rt&val&mid&En&Run&Next).
destruct(Yb54 _ _ _ _ _ _ _ _ _ eq_refl Next)as(pc' &ls' &rt' &v&fin&En' &Run' &Hit).
assert(Here:forall z:state 64 F,caller_path YlJs(Seq YlJq q)u(Seq YlJq q)z->u=z).
{ intros z R;inversion R;subst;try reflexivity;discriminate. }
rewrite(Here _ Hit)in Paid,Mu|-*.
split;[exact K|].
refine(YlJi g n Fit _);intro Large.
assert(Keq:w2n(n2w(n/bytes g):word 64)=n/bytes g).
{ rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;destruct g;cbn[bytes];lia]. }
destruct(YlJo g s mid _ pc ls rt val(proj1 M)K En Run)as[Keep D].
specialize(D ltac:(rewrite Keq;exact Large));subst val.
pose proof(YQ _ _ _ _ Run ltac:(exact M))as Mm.
destruct(YlJk g(set_var(strlit "discount")(ValWord(n2w(discount g)))(set_locals(locals s)mid))fin(n/bytes g)pc' ls' rt' v(proj1 Mm)K eq_refl En' Run')as[Ans Keep'].
subst v.
unfold Yy in Keep,Keep';injection Keep as Mem Gl;injection Keep' as Mem' Gl'.
change(memory fin=memory mid)in Mem';change(globals fin=globals mid)in Gl'.
rewrite<-Gl,<-Gl' in Ev;unfold Yj in Gas;rewrite<-Mem,<-Mem' in Gas.
exact(YlJr _ t ev gas _(proj1 Mu)Ev Gas Cap eq_refl Paid).
Qed.
End Qdab.

Module Qdac.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbL QTP Qvk QTX QUe QTY QTZ Qvx QJ Qa2v Qa3b Qa2u QcV QkJ Qa3d Qa3W QbW QaE Qat QQ QaN QaD Qa6A.
Import extra.
Import Qa6B QaP Qi0 QO8 Qa6C Qa3a Qa2v Qa3W Qa3b Qa2i Qa2Z Qa24 Qh6 Qa2d Qa6E QfI QcD Qhm Qa2V Qa2a QeY Qa2Y Qig Qa21 Qa6 Qa2c.
Import lemmas.
Import Qa2i Qa6U Qa6 Qvk Qa0h Qa1b Qa24 QaG Qa5n Qa6V QB7 Qa6e QQt Qa6f Qa6g Qay QZ Qdt.
Import alignment.
Import QAH Qo0 Qbc Qvl Qa6D QbS QEM QdY Qdl QtG Qa0t Qa5B Qa2j.

Import QaN QJ Qa6h Qa6i Qa6k Qak QN Qa2u.

Import Qa6o Qa6l QoD QU QT QQ Qbm Qaa Qag QcD.
Import Classical.
Import Qab.
Import Base Classical.
Import QaE Qc7 Qat Qc2 QT QN QQ QbW Qnn Qav Qc9 QbS QBr QJ QoD Qa6i Qa6k Qa6B Qbr QSH Qa6j Qa6D Qa2u QaN QcV QkJ Qvl Qa5U QUJ QAQ Qa6f Qa2j Qa5q Qbm Qa5B QU Qa5p QlX.
Import Qc0 Qap QjK Qzt QY Qak MessageFields.
Import Qa6p.
Import panSem.
Import QN QT QU Qak QY Qag QQ Qay QaN Qdt Qgw QaZ QJ Qsg QlX Qc0 Qab Qa6h Qa6i QoD Qa6q Qa6r.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdZx QdaB QdZw QkL QhI QdaA.
Import ListNotations.
Import Qdab QdaY QdaX Qdaa.
Definition msm(g:bool):prog 64:=Yh(if g then guestFn_pre_bls_g1_msm else guestFn_pre_bls_g2_msm).
Definition YlJv g:prog 64:=match msm g with
|Dec _ _ _(Dec _ _ _(Seq _(DecCall _ _ _ _(Seq _(Dec _ _ _(DecCall _ _ _ _(DecCall _ _ _ _(Seq _ q))))))))=>q
|_=>panLang.Skip end.
Definition at_count g:renv:=[(strlit "k",(0,limit g))].
Definition input_prefix g:prog 64:=
Dec(strlit "msg")One(panLang.Load One(Yfn(strlit "ev")112))
(Dec(strlit "n")One(panLang.Load One(QU.increment(strlit "msg")(n2w 96)))
(Seq(If(Cmp asm.Equal(Var Local(strlit "n"))(panLang.Const(n2w 0)))(Raise(strlit "EvmErr")(panLang.Const(n2w 10)))panLang.Skip)
(DecCall(strlit "qr")(Comb[One;One])(strlit "udivmod")[Var Local(strlit "n");panLang.Const(n2w(bytes g))]
(Seq(If(Cmp asm.NotEqual(RField 1(Var Local(strlit "qr")))(panLang.Const(n2w 0)))(Raise(strlit "EvmErr")(panLang.Const(n2w 10)))panLang.Skip)
(Dec(strlit "k")One(RField 0(Var Local(strlit "qr")))(YlJt g(YlJv g))))))).
Lemma YlJw g:msm g=input_prefix g.
Proof. destruct g;reflexivity. Qed.
Lemma YlJx {F} g(s caller t:state 64 F):mapped s->frame_values s->
caller_path YlJs(Seq YlJq(YlJv g))caller(msm g)s->
evaluate(YlJq,caller)=(None,t)->knows caller(at_count g).
Proof.
intros Map(ev&msg&n&gas&Ev&Msg&Len&Gas&Fit&Cap)P Paid.
rewrite YlJw in P;unfold input_prefix in P.
destruct(Yb5G _ _ _ _ _ _ _ _ eq_refl P)as(v&Read).
assert(DM:memaddrs s(ev+n2w 112)%w)by exact(YWf s(Yfn(strlit "ev")112)_ v(Ydx s _ ev _ Ev)Read).
pose proof(YeI s ev 112 msg Ev DM Msg)as M.
pose proof(Y0q _ _ _ _ _ _ _ _ _ eq_refl M P)as NPath.
destruct(Yb5G _ _ _ _ _ _ _ _ eq_refl NPath)as(v' &ReadN).
set(st:=set_var(strlit "msg")(ValWord msg)s).
assert(DN:memaddrs s(msg+n2w 96)%w)by exact(YWf st(QU.increment(strlit "msg")(n2w 96))_ v' (Ybd st(strlit "msg")msg(n2w 96)eq_refl)ReadN).

assert(L:eval st(panLang.Load One(QU.increment(strlit "msg")(n2w 96)))=Some(ValWord n)).
{ cbn[eval];rewrite(Ybd st(strlit "msg")msg(n2w 96)eq_refl).
cbn[ValWord mem_load mem_load_f is_wf_shape];destruct(classical_dec _);[change(Some(Val(memory s(msg+n2w 96)%w))=Some(ValWord n));unfold Yj in Len;rewrite Len;reflexivity|contradiction]. }
pose proof(Y0q _ _ _ _ _ _ _ _ _ eq_refl L NPath)as T.
pose proof(YlJg _ _ _ _ _ _ _ _ eq_refl T)as D.
destruct(Yb54 _ _ _ _ _ _ _ _ _ eq_refl D)as(pc&ls&rt&val&mid&En&Run&Next).
destruct En as(vs&Args&Look&_).
cbn[extra.OPT_MMAP eval]in Args;injection Args as<-.
destruct(YlJh(set_var(strlit "n")(ValWord n)st)mid(bytes g)n pc ls rt val ltac:(destruct g;cbn[bytes];lia) (proj1 Map)Look Run)as(-> &Keep).
pose proof(YlJg _ _ _ _ _ _ _ _ eq_refl Next)as B.
lazymatch type of B with caller_path _ _ _(Dec _ _ ?ee _) ?ss=>pose proof(Y0q _ _ _ ss _ _ ee _(n2w(w2n n/bytes g))eq_refl eq_refl B)as Hit end.
pose proof(YQ _ _ _ _ Run ltac:(exact Map))as Mm.
unfold Yy in Keep;injection Keep as Mem Gl.
change(globals mid=globals s)in Gl;change(memory mid=memory s)in Mem;rewrite<-Gl in Ev.
unfold Yj in Gas;rewrite<-Mem in Gas.
lazymatch type of Hit with caller_path _ _ _ _ ?ss=>destruct(YlJu g(w2n n)ss caller t ev gas(YlJv g)Mm Ev Gas Cap Fit eq_refl Hit Paid)as[K Small]end.
intros x a u A V;unfold at_count in A;cbn[rassoc]in A;destruct(YeO x(strlit "k"))as[->|];[|discriminate A];injection A as<-.
rewrite K in V;injection V as<-;apply inside_of;cbn[fst snd].
rewrite w2n_n2w,N.mod_small;[lia|change(dimword 64)with 18446744073709551616;destruct g;cbn[limit]in Small;lia].
Qed.
End Qdac.

Module Qdad.
Import Qv8 QlD QrG QfT Qm7 Qia QrH.
Import BBCopy QaM.
Import Qaa Qac Qe7 Qvd Qr3 QuN QrT Qfn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QaA QeC QfY QiF Qdg Qar Qb8 QhB Qd1 QU QdC Qh0 Qan QaJ QaX Qbe QaF QoH Qa4 QQ QaL Qcm Qai Qcu Qer Qew QdK QJ Qag QtQ QuG Qra Qov Qmq Qp7 Qjf Qiv Qso Qlg QqW QuQ Qu8 Qtx Qj1 QkC QkK QcJ Qcf Qcy QaR QN QhQ QG Qba Qaz Qct QtO Qe4 Qsv QfA Qq6 QdD Qie QrS Qlq QuV QrB Qae Qaj QjL Qga Qhl QbB Qab QT QaI Qrz QqX Qvj QuK Qvi QpS QuH QrU QaC Qr9 Qvm QcO Qkt QkO.




Import ffi.
Import Base.
Import SourceSemantics.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qae Qap QiP QfN Qu6 Qma Qj6 Qji.


Import Qa2 Qdh QgC QeC QbP QbY Qa0 Qeg Qcx Qd1 QaD QkG QbH QaY QkB QbC Qk8 Qix Qnm QlQ Qh0 Qct QmT Qpk QmO QcJ Qkq Qqc QuU QdD Qwu Qwx Qq9 Qy1 QyT QoM QlB Qpj Qw6 QyF QAj QwA Qlg Qv0 Qlq QsR QkO QuI Quv Qur Qut QxM QaM Qaz Qrf Qtq QsA Qtg QaC Qtp Qtu QsY Qsf Qtk QoP Qtj.

Import Qtt.

Import QU Qar.

Import QaX Qbm.

Import Qbe Qnt Qav Qcz QcO QlT Qo3 Qid Qlc QdH QkM QaJ Qi7 QiR Qnz Qlx QdL QgF Qcg QdB Qng QpA Qad Qme Qrn Qbj QoC Qpz Qan QrK Qi4 QiF QfY Qba Qqj Qfv Qse Qcu Qok QbB Qcm Qc4 Qa4 Qb4 Qak Qi5 Qju Qne QcL Qcd QcE Qbk Qa9 QaB Qmz QcQ Qdm QaT Qkv QfV Qtd QjL Qga.

Import QrL QY QT Qah QbZ Qda Qci QdO Qd9 Qd3 Qce Qjt QZ QlN QjU QaF QbM QmU QqQ Qiy QoB Qq5 QbI QaU QbT QaL Qns Qdk Qk1 Qab QaE Qbn QgI Qpo Qer Qj4 QdG QpQ Qew QqT Qeh Qj3 Qaf QdK Ql9 QJ Qac Qiu Qb7 QmD Qcy Qaa Qat Qd8 QkT Qp3 QlL Qgy Qjy Qq0 Qam Qay QjH Qe7 Qk0 Qjj QtI Qdg Qau Qb3 Qaj Qs2 QQ Qai Qua QN QjM QG QvK Qu7 QpI Qil Qjk Quk Qvh Qvc QtU QvM QvO QvR Qrt.
Import QrQ Qe4 QtJ QoF QnX QhA QoI BBPc QrY BBJump BBSwap Qr8 Qsa Qsb Qrv Qqk BBCopy QqV QfA Qff Qcf Qh9 QkA QvY QvZ.
Import Qxc Qzp Qv5 Qwa Qv1 Qm8 QkR Qny Qt5 Qnp Qn2 Qhl.
Import panSem.
Import Qyt Qcn Qmh QwU Qik Qln QnW Qax QcR Qo6 QeM QeO Qfm QiJ Qij Qde Qaj QQ Qh3 QaJ Qdh QaX Qb4 QpG Qcm QAc Qzy QBq QAl QAg.
Open Scope N_scope.
Import QBm Qlk Qga Qff Qgn Qba Qf5 QAg Qzy QAl QpG Qa2 QHM QjF Q2k Qzq Qyv QtX Qa6i Qda6 QdZv QdaE QdaF QdVk QdVl QdaL QdaO QdaT QdZw.
Local Opaque evaluate Yi guestAst evaluate_decls.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Definition opcode_pairs(f:funname)(k:N):Prop:=covered_starts(fun _ _ s0 r=>YjG 3 s0 r ->
forall head x s h,opcode_place(set_clock r s0)head x s h(bodyof f)k ->fst(evaluate(YA,s))=None ->pairs_ok(bodyof f)h).
Lemma metered_dispatch(x s:S):YlJ x ->Yl s=Yl x ->
forall ev,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Ydy s ev/\spendable s ev<=30000002.
Proof.
intros(base&credit& (Pot&ev0&rec&Act&_&Al&_) &Few)Eq ev Ev.
assert(ev0=ev)as ->.
{ unfold YF in Act;rewrite(f_equal(@globals 64 _)Eq:globals s=globals x)in Ev;rewrite Ev in Act;injection Act as Act;exact(eq_sym Act). }
pose proof(YlC8 x ev credit Act Pot)as Low.
split;[apply(YrQ x s ev Al);now rewrite(f_equal(@memory 64 _)Eq:memory s=memory x)|].
unfold spendable,Ybi,Yj in*;rewrite(f_equal(@memory 64 _)Eq:memory s=memory x);lia.
Qed.
Lemma paid_pairs_covered op f k:(op=241 \/op=242) ->bodyof f=Yh(Yaz op) ->opcode_pairs f k.
Proof.
intros Op B;unfold opcode_pairs,opcode_place;rewrite B.
refine(YbZ _ _ _(YaA _ _ covered_ground_holds(YaA _ _ Ysd YlC9))).
intros input ctxt s0 r((D&_&_&U&P&_) &Targets&Meters)E head x s h(Hd&Open&Pre&On&Late&Site&Begin&_&Hit&Eq)Whole.
destruct(Targets head x Hd Open Pre On Late)as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&O&Ta).
refine(paid_round_pairs op input ctxt s0 r 1 x s h bs pl rows n bo arr tx log buf msg fence first floor D U P O Ta Site Begin _ Whole(metered_dispatch x s(Meters head x Hd Pre On Late)Begin)Op Hit Eq).
intros o t Run;pose proof(late_everywhere 3 s0 r E _ s Site o t Run);lia.
Qed.
Lemma quiet_pairs_covered b f:bodyof f=Yh(Yaz(quiet_op b)) ->opcode_pairs f(quiet_op b).
Proof.
intros B;unfold opcode_pairs,opcode_place;rewrite B.
refine(YbZ _ _ _(YaA _ _ covered_ground_holds(YaA _ _ Ysd YlC9))).
intros input ctxt s0 r((D&_&_&U&P&_) &Targets&Meters)E head x s h(Hd&Open&Pre&On&Late&Site&Begin&Fetch&Hit&Eq)Whole.
destruct(Targets head x Hd Open Pre On Late)as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&O&Ta).
refine(quiet_round_pairs b input ctxt s0 r 1 x s h bs pl rows n bo arr tx log buf msg fence first floor D U P O Ta Site Begin _ Whole(metered_dispatch x s(Meters head x Hd Pre On Late)Begin)Fetch Hit Eq).
intros o t Run;pose proof(late_everywhere 3 s0 r E _ s Site o t Run);lia.
Qed.
Lemma creation_pairs_covered(d:bool)f k:bodyof f=Yff d ->opcode_pairs f k.
Proof.
intros B;unfold opcode_pairs,opcode_place;rewrite B.
refine(YbZ _ _ _(YaA _ _ covered_ground_holds Ysd)).
intros input ctxt s0 r((D&_&_&U&P&_) &Targets)E head x s h(Hd&Open&Pre&On&Late&Site&Begin&_&Hit&Eq)_.
destruct(Targets head x Hd Open Pre On Late)as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&O&Ta).
refine(creation_round_pairs d input ctxt s0 r 1 x s h bs pl rows n bo arr tx log buf msg fence first floor D U P O Ta Site Begin _ Hit Eq).
intros o t Run;pose proof(late_everywhere 3 s0 r E _ s Site o t Run);lia.
Qed.
Theorem launch_pairs:List.Forall(fun c=>opcode_pairs(fst c)(snd c))launch_codes.
Proof.
unfold launch_codes;repeat apply List.Forall_cons;try apply List.Forall_nil;cbn[fst snd].
- apply(creation_pairs_covered false);vm_compute;reflexivity.
- apply(paid_pairs_covered 241);[left;reflexivity|vm_compute;reflexivity].
- apply(paid_pairs_covered 242);[right;reflexivity|vm_compute;reflexivity].
- apply(quiet_pairs_covered true);vm_compute;reflexivity.
- apply(creation_pairs_covered true);vm_compute;reflexivity.
- apply(quiet_pairs_covered false);vm_compute;reflexivity.
Qed.
 
Definition open_users:list funname:=Eval vm_compute in Nat.iter 24(fun l=>List.filter(fun f=>negb(named(List.map fst launch_codes)f))(more_users l))[strlit "run_precompile"].
Definition round_apart f:=negb(in_list open_users f).
Example round_closed:forallb(Ywg(List.map fst launch_codes)pair_mark round_apart)(functions guestAst)=true/\excludes_site pair_mark round_apart YV=true.
Proof. split;vm_compute;reflexivity. Qed.
Theorem late_pairs:
covered_starts(fun _ _ s0 k=>YjG 3 s0 k ->forall h t,reached QG.entry_call(set_clock k s0)YV h ->evaluate(YV,h)=(None,t) ->pairs_ok YV h).
Proof.
pose proof(covered_list(fun c _ _ s0 r=>YjG 3 s0 r ->forall head x s h,opcode_place(set_clock r s0)head x s h(bodyof(fst c))(snd c) ->fst(evaluate(YA,s))=None ->pairs_ok(bodyof(fst c))h)
_ launch_pairs)as All.
refine(YbZ _ _ _(YaA _ _ covered_ground_holds(YaA _ _ stopped_rounds All))).
intros input ctxt s0 r((D&C0&_) &Stopped&Codes)E h t At Done0.
set(start:=set_clock r s0)in*.
destruct(YAQ start h C0 At)as(head&x&Hd&Pre&On&Eh).
assert(Ch:code h=Yi)by exact(YkL start _ _ h C0 At).
assert(Late:2<=clock x).
{ pose proof(late_start _ _ _(late_everywhere 3 s0 r E _ h At))as L;rewrite Eh in L;change(3<=clock x-1)in L;lia. }
intros e0 He0.
destruct(YtY(List.map fst launch_codes)pair_mark round_apart(proj1 round_closed)YV h blue_pair e0 Ch(proj2 round_closed)He0 pair_marked)
as(f&c&y&args&b&ls&rt&N&Ac&Here&En&Inside).
refine((_:pairs_ok b(set_locals ls(dec_clock y)))e0 Inside).
assert(Cy:code y=Yi)by exact(YkL h _ _ y Ch Ac).
pose proof(entry_code y f args b ls rt Cy En)as Eb.
assert(Which:exists k,List.In(f,k)launch_codes).
{ unfold named in N;apply List.existsb_exists in N as(g&I&Eg);apply bool_decide_spec in Eg;subst g.
apply List.in_map_iff in I as((g&k) & <- &I);exists k;exact I. }
destruct Which as(k&I).
subst b;pose proof(proj1(List.forallb_forall _ _)round_codes_checked(f,k)(or_intror I))as Ck.
destruct(YlC7 f k h y t c args(bodyof f)ls rt Done0 Ck Ch Ac Here En)as(pc&Site&Whole&Stop&Fetch&Hit&Eq).
refine(Codes(f,k)I E head x _ _ _ Whole).
split;[exact Hd|split].
{ intro Done;refine(stopped_no_dispatch head h Done _ Stop);rewrite Eh,(Stopped head x Hd Done Pre On Late);reflexivity. }
split;[exact Pre|split;[exact On|split;[exact Late|split;[exact(Yn _ _ _ _ _ _ At Site)|split;[|split;[exact Fetch|split;[exact Hit|exact Eq]]]]]]].
rewrite Eh;reflexivity.
Qed.
Definition done_pairs:Prop:=covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call(set_clock k s0)YV s ->
evaluate(YV,s)=(None,t) ->forall e,reached YV s blue_pair e ->mapped e ->frame_values e).
Theorem done_pairs_hold:done_pairs.
Proof.
refine(YkhQ 3 _ _ late_pairs _).
intros input ctxt s0 k _ B s t At Run e He _.
pose proof(B(raised 3 s)(raised 3 t)(YMD 3 _ _ _ _ At)(YXW 3 _ _ _ _ Run ltac:(discriminate))(raised 3 e)(YMD 3 _ _ _ _ He))as V.
exact V.
Qed.
End Qdad.

Module Qdae.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG QjJ QjC Qis QyL QG1 QaE Qat Qqo QN QT QQ QJ Qaj Qei Qzl QsL Qob QIA QHq QGq Qb0 Qw8 Qmx QFi QHr Quc QhA QjQ QGA QsB QG0 Qod QmV Qbi Qbe QaL Qw9 QGl QG5 QHc QaX QnU QtR Qwc Qsj Qgq QcT QHw QcV QBB Qvv QHe Qcy Qof QGm Qba Qom Qi6 QGy Qam QjN Qn0 Qqf Qja Qav Qqs Qij QeM QeO Qlh Qo8 Qoq Qfm QJm QiJ QsD QLi Qa4 QsH QjS QeA Qc9 Qc7 Qaa.

Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.

Import QLp Qgk QNb QEA QFB QMl QB5 QyV QJ Qaa.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QL5 QMr QJ0 QNz QNj QMR Qfm QkJ QFB QMZ QNn Qld QNX QL7 Qrp Qq1 QuZ QkL QaX QbS Qc2 QOp.

Import Qpb QtV QxZ QhI QQp QmM Qfp.


Import Qdh.

Import words.

Import QQW QAG QdVc Qpw QdM5 Qa6i Qa6r QdZu QdVg.
 
Import QdZv QdZx QdZy QxR Qyc QdM8 Qda3 QlX QSH QaN Qa6B Qbr Qa6a.
Definition fee_rate:N:=450000000000000.
Definition pair_plan:=QdZy.take_cost trial_text(YHA,YJc) (Row 400 "bls_pairing_exec" [top;(0,11184810);top]).
Lemma pair_good F:good F pair_plan.
Proof.
unfold pair_plan;apply(QdZy.cost_good F trial_text(trial_text_ok F)).
split;[exact YUa|exact YVO].
Qed.
Definition charge_cut(p:prog 64):bool:=match p with Seq(panLang.Call _ f _)_=>bool_decide(f=strlit "charge_gas")|_=>false end.
Definition charge_tail:prog 64:=match blue_pair with Dec _ _ _(Dec _ _ _(Seq _(DecCall _ _ _ _(Seq _(Dec _ _ _ q)))))=>q|_=>panLang.Skip end.
Lemma cut_ok:normal_tail charge_cut(strlit "")blue_pair=Some charge_tail.
Proof. reflexivity. Qed.
Definition at_k:renv:=[(strlit "k",(0,11184810))].
Definition tail_table:=least curves(known(fst pair_plan)(snd pair_plan)).
Definition paid_tail:=tier fee_rate tail_table no_loops 100 at_k charge_tail.
Definition paid_front:=body_price YHA YJc 400(before_mark charge_cut blue_pair) [].
Import Qda6 QdZw.
Lemma tail_ok:paid_tail=Some 126.
Proof. vm_cast_no_check(eq_refl(Some 126)). Qed.
Lemma front_ok:match paid_front with Some o=>rc o=?2329|None=>false end=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma front_fine {F}:@QbW.Ycm F YI(before_mark charge_cut blue_pair)2329.
Proof.
intros s r t k M;exact(body_from_known YHA YJc 400(before_mark charge_cut blue_pair) []2329 s YUa YVO front_ok M(knows_none F s)r t k).
Qed.
Lemma priced_tail {F}(s:state 64 F):mapped s->has_heap s->knows s at_k->Yfx fee_rate s charge_tail 126.
Proof.
intros M H K;pose proof(pair_good F)as[Env Rows].
assert(T:holds charge_tail s tail_table).
{ apply least_holds;apply fine_rows;apply known_ok;assumption||first[exact YUa|exact YVO]. }
exact(YlC1 fee_rate tail_table no_loops charge_tail s T(no_loops_hold _ _)100%nat charge_tail at_k 126 s tail_ok(reached_root _ _)M H K).
Qed.
End Qdae.

Module Qdaf.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbL QTP Qvk QTX QUe QTY QTZ Qvx QJ Qa2v Qa3b Qa2u QcV QkJ Qa3d Qa3W QbW QaE Qat QQ QaN QaD Qa6A.
Import extra.
Import Qa6B QaP Qi0 QO8 Qa6C Qa3a Qa2v Qa3W Qa3b Qa2i Qa2Z Qa24 Qh6 Qa2d Qa6E QfI QcD Qhm Qa2V Qa2a QeY Qa2Y Qig Qa21 Qa6 Qa2c.
Import lemmas.
Import Qa2i Qa6U Qa6 Qvk Qa0h Qa1b Qa24 QaG Qa5n Qa6V QB7 Qa6e QQt Qa6f Qa6g Qay QZ Qdt.
Import alignment.
Import QAH Qo0 Qbc Qvl Qa6D QbS QEM QdY Qdl QtG Qa0t Qa5B Qa2j.

Import QaN QJ Qa6h Qa6i Qa6k Qak QN Qa2u.

Import Qa6o Qa6l QoD QU QT QQ Qbm Qaa Qag QcD.
Import Classical.
Import Qab.
Import Base Classical.
Import QaE Qc7 Qat Qc2 QT QN QQ QbW Qnn Qav Qc9 QbS QBr QJ QoD Qa6i Qa6k Qa6B Qbr QSH Qa6j Qa6D Qa2u QaN QcV QkJ Qvl Qa5U QUJ QAQ Qa6f Qa2j Qa5q Qbm Qa5B QU Qa5p QlX.
Import Qc0 Qap QjK Qzt QY Qak MessageFields.
Import Qa6p.
Import panSem.
Import QN QT QU Qak QY Qag QQ Qay QaN Qdt Qgw QaZ QJ Qsg QlX Qc0 Qab Qa6h Qa6i QoD Qa6q Qa6r.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qdae QdZx QdaB QdZw QkL QhI QdaA.
Lemma entry_k {F}(s caller:state 64 F):mapped s->frame_values s->caller_path charge_cut charge_tail caller blue_pair s->
globals caller=globals s/\ knows caller at_k.
Proof.
intros Map(ev&msg&n&gas&Ev&Msg&Len&Gas&Fit&Cap)Path.
pose proof Path as P;unfold blue_pair in P;cbn[guestFn_pre_bls_pairing Yh body]in P.
destruct(Yb5G _ _ _ _ _ _ _ _ eq_refl P)as(v&Read).
assert(DM:memaddrs s(ev+n2w 112)%w)by exact(YWf s(Yfn(strlit "ev")112)_ v(Ydx s _ ev _ Ev)Read).
pose proof(YeI s ev 112 msg Ev DM Msg)as M.
pose proof(Y0q _ _ _ _ _ _ _ _ _ eq_refl M P)as NPath.
destruct(Yb5G _ _ _ _ _ _ _ _ eq_refl NPath)as(v' &ReadN).
set(st:=set_var(strlit "msg")(ValWord msg)s).
assert(DN:memaddrs s(msg+n2w 96)%w)by exact(YWf st(QU.increment(strlit "msg")(n2w 96))_ v' (Ybd st(strlit "msg")msg(n2w 96)eq_refl)ReadN).

assert(L:eval st(panLang.Load One(QU.increment(strlit "msg")(n2w 96)))=Some(ValWord n)).
{ cbn[eval];rewrite(Ybd st(strlit "msg")msg(n2w 96)eq_refl).
cbn[ValWord mem_load mem_load_f is_wf_shape];destruct(classical_dec _);[change(Some(Val(memory s(msg+n2w 96)%w))=Some(ValWord n));unfold Yj in Len;rewrite Len;reflexivity|contradiction]. }
pose proof(Y0q _ _ _ _ _ _ _ _ _ eq_refl L NPath)as T.
pose proof(YlJg _ _ _ _ _ _ _ _ eq_refl T)as D.
destruct(Yb54 _ _ _ _ _ _ _ _ _ eq_refl D)as(pc&ls&rt&val&mid&En&Run&Next).
destruct(QdaB.pairing_division_effect(set_var(strlit "n")(ValWord n)st)mid n _ _ _ _(proj1 Map)eq_refl En Run)as(-> &Keep).
pose proof(YlJg _ _ _ _ _ _ _ _ eq_refl Next)as B.
lazymatch type of B with caller_path _ _ _(Dec _ _ ?ee _) ?ss=>pose proof(Y0q _ _ _ ss _ _ ee _(n2w(w2n n/384))eq_refl eq_refl B)as Hit end.
assert(Here:forall z:state 64 F,caller_path charge_cut charge_tail caller charge_tail z->caller=z).
{ intros z R;inversion R;subst;try reflexivity;discriminate. }
rewrite(Here _ Hit);split.
- unfold Yy in Keep;injection Keep as Mem Gl;exact Gl.
- intros x a u A V;unfold at_k in A;cbn[rassoc]in A;destruct(YeO x(strlit "k"))as[->|];[|discriminate A];injection A as<-.
change(Some(ValWord(n2w(w2n n/384):word 64))=Some u)in V;injection V as<-;apply inside_of;cbn[fst snd].
assert(Q:w2n n/384<=11184810)by(change 11184810 with(2^32/384);apply N.Div0.div_le_mono;exact Fit).
rewrite w2n_n2w,N.mod_small;[lia|change(dimword 64)with 18446744073709551616;lia].
Qed.
End Qdaf.

Module Qdag.
Import Qab.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG QjJ QjC Qis QyL QG1 QaE Qat Qqo QN QT QQ QJ Qaj Qei Qzl QsL Qob QIA QHq QGq Qb0 Qw8 Qmx QFi QHr Quc QhA QjQ QGA QsB QG0 Qod QmV Qbi Qbe QaL Qw9 QGl QG5 QHc QaX QnU QtR Qwc Qsj Qgq QcT QHw QcV QBB Qvv QHe Qcy Qof QGm Qba Qom Qi6 QGy Qam QjN Qn0 Qqf Qja Qav Qqs Qij QeM QeO Qlh Qo8 Qoq Qfm QJm QiJ QsD QLi Qa4 QsH QjS QeA Qc9 Qc7 Qaa.

Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.

Import QLp Qgk QNb QEA QFB QMl QB5 QyV QJ Qaa.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QL5 QMr QJ0 QNz QNj QMR Qfm QkJ QFB QMZ QNn Qld QNX QL7 Qrp Qq1 QuZ QkL QaX QbS Qc2 QOp.

Import Qpb QtV QxZ QhI QQp QmM Qfp.


Import Qdh.

Import words.

Import QQW QAG QdVc Qpw QdM5 Qa6i Qa6r QdZu QdVg.
 
Import QdZv QdZx QdZy QxR Qyc QdM8 Qda3 QlX QSH QaN Qa6B Qbr Qa6a Qdaf Qdae QdZw Qc7 QaE.
Lemma path_result_globals {F} mark target(u:state 64 F)p s:caller_path mark target u p s ->
forall r t,evaluate(p,s)=(r,t) ->exists last,evaluate(target,u)=(r,last) /\globals last=globals t.
Proof.
intro Path;induction Path;intros r t E;[exists t;auto|..].
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite H0 in E.
assert(B:bool_decide(sh=shape_of v)=true)by(apply bool_decide_spec;exact H1);rewrite B in E.
destruct(evaluate(b,_))as[res z]eqn:Run;injection E as -> <-;exact(IHPath _ z eq_refl).
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,H0 in E;exact(IHPath _ _ E).
- destruct H0 as(vs&Args&Look&Clock);apply N.eqb_neq in Clock.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Args,Look,Clock,fix_clock_evaluate,H1 in E.
assert(B:bool_decide(shape_of v=sh) &&bool_decide(shape_of v=rt)=true)by(apply Bool.andb_true_iff;split;apply bool_decide_spec;assumption).
rewrite B in E;destruct(evaluate(q,_))as[res z]eqn:Run;injection E as -> <-;exact(IHPath _ z eq_refl).
Qed.

Lemma blue_paid {F}(s:state 64 F):mapped s->has_heap s->frame_values s->Yfx fee_rate s blue_pair 2454.
Proof.
intros M H V r t k E Nt W.
destruct(Yb3Q _ _ _ _ cut_ok s)as[[BE BW]|(u&Path)].
- assert(Floor:floor_ok(before_mark charge_cut blue_pair)=true)by(vm_compute;reflexivity).
refine(YIf fee_rate s _ 2454 Floor M H _ _ _ _(eq_trans BE E)Nt(eq_trans BW W)).
intros o z j R T B;pose proof(front_fine s o z j M R T B);lia.
- destruct(path_result_globals _ _ _ _ _ Path _ _ E)as(last&Run&Gl).
destruct(YaN YI charge_tail u)as(j&J).
destruct(Yao3 _ _ _ _ _ Path _ _ W J)as(z&i&PE&PW&Eq).
pose proof(front_fine s _ _ _ M PE ltac:(discriminate)PW)as Prefix.
pose proof(path_mapped blue_pair s charge_tail u M(YR6 _ _ _ _ _ Path blue_pair s(reached_root _ _)))as Mu.
destruct(entry_k s u M V Path)as[Same K].
assert(Hu:has_heap u)by(unfold has_heap;rewrite Same;exact H).
destruct(priced_tail u Mu Hu K r last j Run Nt J)as[Paid G].
split;[unfold owed,Qgk.room in*;rewrite Gl,Same in Paid;lia|].
unfold has_heap in*;rewrite<-Gl;exact G.
Qed.
End Qdag.

Module Qdah.
Import Base Classical.
Import panLang.
Import panSem.
Import QaN QJ Qat QaE Qc7.
Open Scope N_scope.

Fixpoint before_mark(mark:prog 64->bool) (p:prog 64):prog 64:=
if mark p then Skip else match p with
|Dec k sh e b=>Dec k sh e(before_mark mark b)
|Seq a b=>Seq a(before_mark mark b)
|DecCall k sh f args b=>DecCall k sh f args(before_mark mark b)
|_=>p end.

Lemma before_target mark p:mark p=true ->before_mark mark p=Skip.
Proof. destruct p;intro H;cbn[before_mark];rewrite H;reflexivity. Qed.
Local Opaque evaluate source_work.
 
Lemma YlJy {F} mark target(u:state 64 F)p s:
caller_path mark target u p s ->
forall z,evaluate(before_mark mark p,s)=(None,z) ->globals u=globals z.
Proof.
intro Path;induction Path as[On|k sh e b s v Off V Sh P IH|a b s mid Off A P IH|
k sh f args q s pc ls rt v mid Off Entry Call Sh Rt P IH];intros z E.
- rewrite(before_target _ _ On),evaluate_eqn in E;cbn[evaluate_body]in E;injection E as<-;reflexivity.
- cbn[before_mark]in E;rewrite Off in E.
assert(Test:bool_decide(sh=shape_of v)=true)by(apply bool_decide_spec;exact Sh).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite V,Test in E.
destruct(evaluate(before_mark mark b,_))as[r t]eqn:R;injection E as -> <-;exact(IH t eq_refl).
- cbn[before_mark]in E;rewrite Off,evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,A in E;exact(IH z E).
- cbn[before_mark]in E;rewrite Off in E.
destruct Entry as(vs&Args&Look&Clock);apply N.eqb_neq in Clock.
assert(Shapes:bool_decide(shape_of v=sh) &&bool_decide(shape_of v=rt)=true)by(apply Bool.andb_true_iff;split;apply bool_decide_spec;assumption).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Args,Look,Clock,fix_clock_evaluate,Call,Shapes in E.
destruct(evaluate(before_mark mark q,_))as[r t]eqn:R;injection E as -> <-;exact(IH t eq_refl).
Qed.
End Qdah.

Module Qdai.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG QjJ QjC Qis QyL QG1 QaE Qat Qqo QN QT QQ QJ Qaj Qei Qzl QsL Qob QIA QHq QGq Qb0 Qw8 Qmx QFi QHr Quc QhA QjQ QGA QsB QG0 Qod QmV Qbi Qbe QaL Qw9 QGl QG5 QHc QaX QnU QtR Qwc Qsj Qgq QcT QHw QcV QBB Qvv QHe Qcy Qof QGm Qba Qom Qi6 QGy Qam QjN Qn0 Qqf Qja Qav Qqs Qij QeM QeO Qlh Qo8 Qoq Qfm QJm QiJ QsD QLi Qa4 QsH QjS QeA Qc9 Qc7 Qaa.

Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.

Import QLp Qgk QNb QEA QFB QMl QB5 QyV QJ Qaa.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QL5 QMr QJ0 QNz QNj QMR Qfm QkJ QFB QMZ QNn Qld QNX QL7 Qrp Qq1 QuZ QkL QaX QbS Qc2 QOp.

Import Qpb QtV QxZ QhI QQp QmM Qfp.


Import Qdh.

Import words.

Import QQW QAG QdVc Qpw QdM5 Qa6i Qa6r QdZu QdVg.
 
Import QdZv QdZx QdZy QxR Qyc QdM8 Qda3 QlX QSH QaN Qa6B Qbr Qa6a Qdab Qdac QdaX Qdaa Qda6 QdZw.
Definition YlJz(g:bool):=if g then "bls_g1_msm_exec" else "bls_g2_msm_exec".
Definition YlK0 g:=QdZy.take_cost trial_text(YHA,YJc) (Row 400(YlJz g) [top;(0,limit g);top]).
Lemma YlK1 g F:good F(YlK0 g).
Proof.
unfold YlK0;apply(QdZy.cost_good F trial_text(trial_text_ok F)).
split;[exact YUa|exact YVO].
Qed.
Definition charge_tail g:=Seq YlJq(YlJv g).
Lemma cut_ok g:normal_tail YlJs(strlit "") (msm g)=Some(charge_tail g).
Proof. destruct g;reflexivity. Qed.
Definition tail_table g:=least curves(known(fst(YlK0 g))(snd(YlK0 g))).
Definition fee_rate:N:=1000000000000.
Definition paid_tail g:=tier fee_rate(tail_table g)no_loops 100(at_count g) (charge_tail g).
Definition paid_front g:=body_price YHA YJc 400(before_mark YlJs(msm g)) [].

Import Qpb QdOF.
Definition YlK2(g:bool):N:=if g then 4651 else 4653.
Lemma tail_ok g:paid_tail g=Some 123.
Proof. destruct g;vm_cast_no_check(eq_refl(Some 123)). Qed.
Lemma front_ok g:match paid_front g with Some o=>rc o=?YlK2 g|None=>false end=true.
Proof. destruct g;vm_cast_no_check(eq_refl true). Qed.
Lemma front_fine g {F}:@QbW.Ycm F YI(before_mark YlJs(msm g)) (YlK2 g).
Proof.
intros s r t k M;exact(body_from_known YHA YJc 400(before_mark YlJs(msm g)) [] (YlK2 g)s YUa YVO(front_ok g)M(knows_none F s)r t k).
Qed.
Lemma debit_ok g:tier fee_rate(tail_table g)no_loops 100[]YlJq=Some 36.
Proof. destruct g;vm_compute;reflexivity. Qed.
Local Opaque tier at_count.
Lemma priced_tail g {F}(s:state 64 F):mapped s->has_heap s->(forall t,evaluate(YlJq,s)=(None,t)->knows s(at_count g))->Yfx fee_rate s(charge_tail g)123.
Proof.
intros M H K;pose proof(YlK1 g F)as[Env Rows].
assert(T:holds(charge_tail g)s(tail_table g)).
{ apply least_holds;apply fine_rows;apply known_ok;assumption||first[exact YUa|exact YVO]. }
destruct(classic(exists u,evaluate(YlJq,s)=(None,u)))as[(u&U)|No].
- specialize(K u U);pose proof(tail_ok g)as Fee;unfold paid_tail in Fee.
exact(YlC1 fee_rate(tail_table g)no_loops(charge_tail g)s T(no_loops_hold _ _)100%nat(charge_tail g) (at_count g)123 s Fee(reached_root _ _)M H K).
- change(Yfx fee_rate s(Seq YlJq(YlJv g)) (1+(36+86))).
refine(Qpb.at_seq _ _ _ _ _ _ _ _).
+exact(YlC1 fee_rate(tail_table g)no_loops(charge_tail g)s T(no_loops_hold _ _)100%nat YlJq[]36 s(debit_ok g)
(reached_child _ _ _ _ _ _(reached_root(Seq YlJq(YlJv g))s)(seq_left_run _ _ _))M H(knows_none F s)).
+intros u U;exfalso;apply No;eauto.
Qed.
End Qdai.

Module Qdaj.
Import Qab.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG QjJ QjC Qis QyL QG1 QaE Qat Qqo QN QT QQ QJ Qaj Qei Qzl QsL Qob QIA QHq QGq Qb0 Qw8 Qmx QFi QHr Quc QhA QjQ QGA QsB QG0 Qod QmV Qbi Qbe QaL Qw9 QGl QG5 QHc QaX QnU QtR Qwc Qsj Qgq QcT QHw QcV QBB Qvv QHe Qcy Qof QGm Qba Qom Qi6 QGy Qam QjN Qn0 Qqf Qja Qav Qqs Qij QeM QeO Qlh Qo8 Qoq Qfm QJm QiJ QsD QLi Qa4 QsH QjS QeA Qc9 Qc7 Qaa.

Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.

Import QLp Qgk QNb QEA QFB QMl QB5 QyV QJ Qaa.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QL5 QMr QJ0 QNz QNj QMR Qfm QkJ QFB QMZ QNn Qld QNX QL7 Qrp Qq1 QuZ QkL QaX QbS Qc2 QOp.

Import Qpb QtV QxZ QhI QQp QmM Qfp.


Import Qdh.

Import words.

Import QQW QAG QdVc Qpw QdM5 Qa6i Qa6r QdZu QdVg.
 
Import QdZv QdZx QdZy QxR Qyc QdM8 Qda3 QlX QSH QaN Qa6B Qbr Qa6a Qdag Qdah Qdab Qdaa Qdac Qdai QdZw Qc7 QaE.

Lemma YlK3 {F} g(s:state 64 F):mapped s->has_heap s->frame_values s->Yfx fee_rate s(msm g)4775.
Proof.
intros M H V r t k E Nt W.
assert(Floor:floor_ok(before_mark YlJs(msm g))=true)by(destruct g;vm_compute;reflexivity).
assert(Cap:YlK2 g<=4653)by(destruct g;cbn[YlK2];lia).
destruct(Yb3Q _ _ _ _(cut_ok g)s)as[[BE BW]|(u&Path)].
- refine(YIf fee_rate s _ 4775 Floor M H _ _ _ _(eq_trans BE E)Nt(eq_trans BW W)).
intros o z j R T B;pose proof(front_fine g s o z j M R T B);lia.
- destruct(path_result_globals _ _ _ _ _ Path _ _ E)as(last&Run&Gl).
destruct(YaN YI(charge_tail g)u)as(j&J).
destruct(Yao3 _ _ _ _ _ Path _ _ W J)as(z&i&PE&PW&Eq).
pose proof(front_fine g s _ _ _ M PE ltac:(discriminate)PW)as Prefix.
pose proof(path_mapped(msm g)s(charge_tail g)u M(YR6 _ _ _ _ _ Path(msm g)s(reached_root _ _)))as Mu.
pose proof(YlJy _ _ _ _ _ Path z PE)as Same.
destruct(YhK _ s z _ Floor M H PE eq_refl)as[Le Hu].
unfold has_heap in Hu;rewrite<-Same in Hu.
destruct(priced_tail g u Mu Hu(fun v=>YlJx g s u v M V Path)r last j Run Nt J)as[Paid G].
pose proof(N.mul_le_mono_l _ _ fee_rate Le)as Bound.
split;[unfold owed,Qgk.room in*;rewrite Gl,Same in Paid;lia|].
unfold has_heap in*;rewrite<-Gl;exact G.
Qed.
End Qdaj.

Module Qdak.
Import Qv8 QlD QrG QfT Qm7 Qia QrH.
Import BBCopy QaM.
Import Qaa Qac Qe7 Qvd Qr3 QuN QrT Qfn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QaA QeC QfY QiF Qdg Qar Qb8 QhB Qd1 QU QdC Qh0 Qan QaJ QaX Qbe QaF QoH Qa4 QQ QaL Qcm Qai Qcu Qer Qew QdK QJ Qag QtQ QuG Qra Qov Qmq Qp7 Qjf Qiv Qso Qlg QqW QuQ Qu8 Qtx Qj1 QkC QkK QcJ Qcf Qcy QaR QN QhQ QG Qba Qaz Qct QtO Qe4 Qsv QfA Qq6 QdD Qie QrS Qlq QuV QrB Qae Qaj QjL Qga Qhl QbB Qab QT QaI Qrz QqX Qvj QuK Qvi QpS QuH QrU QaC Qr9 Qvm QcO Qkt QkO.




Import ffi.
Import Base.
Import SourceSemantics.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qae Qap QiP QfN Qu6 Qma Qj6 Qji.


Import Qa2 Qdh QgC QeC QbP QbY Qa0 Qeg Qcx Qd1 QaD QkG QbH QaY QkB QbC Qk8 Qix Qnm QlQ Qh0 Qct QmT Qpk QmO QcJ Qkq Qqc QuU QdD Qwu Qwx Qq9 Qy1 QyT QoM QlB Qpj Qw6 QyF QAj QwA Qlg Qv0 Qlq QsR QkO QuI Quv Qur Qut QxM QaM Qaz Qrf Qtq QsA Qtg QaC Qtp Qtu QsY Qsf Qtk QoP Qtj.

Import Qtt.

Import QU Qar.

Import QaX Qbm.

Import Qbe Qnt Qav Qcz QcO QlT Qo3 Qid Qlc QdH QkM QaJ Qi7 QiR Qnz Qlx QdL QgF Qcg QdB Qng QpA Qad Qme Qrn Qbj QoC Qpz Qan QrK Qi4 QiF QfY Qba Qqj Qfv Qse Qcu Qok QbB Qcm Qc4 Qa4 Qb4 Qak Qi5 Qju Qne QcL Qcd QcE Qbk Qa9 QaB Qmz QcQ Qdm QaT Qkv QfV Qtd QjL Qga.

Import QrL QY QT Qah QbZ Qda Qci QdO Qd9 Qd3 Qce Qjt QZ QlN QjU QaF QbM QmU QqQ Qiy QoB Qq5 QbI QaU QbT QaL Qns Qdk Qk1 Qab QaE Qbn QgI Qpo Qer Qj4 QdG QpQ Qew QqT Qeh Qj3 Qaf QdK Ql9 QJ Qac Qiu Qb7 QmD Qcy Qaa Qat Qd8 QkT Qp3 QlL Qgy Qjy Qq0 Qam Qay QjH Qe7 Qk0 Qjj QtI Qdg Qau Qb3 Qaj Qs2 QQ Qai Qua QN QjM QG QvK Qu7 QpI Qil Qjk Quk Qvh Qvc QtU QvM QvO QvR Qrt.
Import QrQ Qe4 QtJ QoF QnX QhA QoI BBPc QrY BBJump BBSwap Qr8 Qsa Qsb Qrv Qqk BBCopy QqV QfA Qff Qcf Qh9 QkA QvY QvZ.
Import Qxc Qzp Qv5 Qwa Qv1 Qm8 QkR Qny Qt5 Qnp Qn2 Qhl.
Import panSem.
Import Qyt Qcn Qmh QwU Qik Qln QnW Qax QcR Qo6 QeM QeO Qfm QiJ Qij Qde Qaj QQ Qh3 QaJ Qdh QaX Qb4 QpG Qcm QAc Qzy QBq QAl QAg.
Open Scope N_scope.
Import QBm Qlk Qga Qff Qgn Qba Qf5 QAg Qzy QAl QpG Qa2 QHM QjF Q2k Qzq Qyv QtX Qa6i Qda6 QdZv QdaE QdaF QdVk QdVl QdaL QdaO QdaT QdZw.
Local Opaque evaluate Yi guestAst evaluate_decls.

Import Qao Qa2j QdaU Qdac QXQ Qgk QjF.

Import ListNotations.
Definition YlK4 {F} root(start:state 64 F):=forall g e,reached root start(msm g)e ->mapped e ->frame_values e.
Definition targets:=[strlit "run_precompile"].
Definition allows1 f:=negb(bool_decide(f=strlit "pre_bls_g1_msm")).
Lemma cut1:List.forallb(Ywg targets G1.pair_mark allows1) (functions guestAst)=true/\
excludes_site G1.pair_mark allows1 YV=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma reach1 {F} (s:state 64 F):mapped s ->
(forall x,reached YV s YNK x ->mapped x ->frame_values x) ->
G1.pairs_ok YV s.
Proof.
intros M A e R.
destruct(YtY targets G1.pair_mark allows1(proj1 cut1)YV s _ _(proj1 M) (proj2 cut1)R G1.pair_marked)
as(f&c&y&args&b&ls&rt&N&Ac&Here&En&Inside).
unfold named,targets in N;cbn[List.existsb]in N;apply Bool.orb_true_iff in N as[N|N];[apply bool_decide_spec in N;subst f|discriminate].
pose proof(path_mapped _ _ _ _ M Ac)as My.
pose proof(entry_code y _ args b ls rt(proj1 My)En)as Eb.
assert(Eq:bodyof(strlit "run_precompile")=YNK)by(vm_compute;reflexivity).
rewrite Eq in Eb;subst b.
assert(At:reached YV s YNK(set_locals ls(dec_clock y))).
{ eapply reached_child;[exact Ac|];destruct c;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact En. }
exact(G1.route_msm(set_locals ls(dec_clock y)) (proj1 My) (A _ At My)e Inside).
Qed.
Definition allows2 f:=negb(bool_decide(f=strlit "pre_bls_g2_msm")).
Lemma cut2:List.forallb(Ywg targets G2.pair_mark allows2) (functions guestAst)=true/\
excludes_site G2.pair_mark allows2 YV=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma reach2 {F} (s:state 64 F):mapped s ->
(forall x,reached YV s YNK x ->mapped x ->frame_values x) ->
G2.pairs_ok YV s.
Proof.
intros M A e R.
destruct(YtY targets G2.pair_mark allows2(proj1 cut2)YV s _ _(proj1 M) (proj2 cut2)R G2.pair_marked)
as(f&c&y&args&b&ls&rt&N&Ac&Here&En&Inside).
unfold named,targets in N;cbn[List.existsb]in N;apply Bool.orb_true_iff in N as[N|N];[apply bool_decide_spec in N;subst f|discriminate].
pose proof(path_mapped _ _ _ _ M Ac)as My.
pose proof(entry_code y _ args b ls rt(proj1 My)En)as Eb.
assert(Eq:bodyof(strlit "run_precompile")=YNK)by(vm_compute;reflexivity).
rewrite Eq in Eb;subst b.
assert(At:reached YV s YNK(set_locals ls(dec_clock y))).
{ eapply reached_child;[exact Ac|];destruct c;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact En. }
exact(G2.route_msm(set_locals ls(dec_clock y)) (proj1 My) (A _ At My)e Inside).
Qed.
Theorem YlK5:covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call(set_clock k s0)YV s ->
evaluate(YV,s)=(None,t) ->YlK4 YV s).
Proof.
refine(YbZ _ _ _(YaA _ _ Yc3 Qdad.done_pairs_hold)).
intros input ctxt s0 k[(M&_)P]s t At Run g e R _.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct g;[exact(reach1 s Ms(P s t At Run)e R)|exact(reach2 s Ms(P s t At Run)e R)].
Qed.
End Qdak.

Module Qdal.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG QjJ QjC Qis QyL QG1 QaE Qat Qqo QN QT QQ QJ Qaj Qei Qzl QsL Qob QIA QHq QGq Qb0 Qw8 Qmx QFi QHr Quc QhA QjQ QGA QsB QG0 Qod QmV Qbi Qbe QaL Qw9 QGl QG5 QHc QaX QnU QtR Qwc Qsj Qgq QcT QHw QcV QBB Qvv QHe Qcy Qof QGm Qba Qom Qi6 QGy Qam QjN Qn0 Qqf Qja Qav Qqs Qij QeM QeO Qlh Qo8 Qoq Qfm QJm QiJ QsD QLi Qa4 QsH QjS QeA Qc9 Qc7 Qaa.

Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.

Import QLp Qgk QNb QEA QFB QMl QB5 QyV QJ Qaa.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QL5 QMr QJ0 QNz QNj QMR Qfm QkJ QFB QMZ QNn Qld QNX QL7 Qrp Qq1 QuZ QkL QaX QbS Qc2 QOp.

Import Qpb QtV QxZ QhI QQp QmM Qfp.


Import Qdh.

Import words.

Import QQW QAG QdVc QdM8 Qpw QdM5 Qa6i Qa6r QdZu QdVg.
 
Import QdaD QdZx Qda7 Qda3.

Definition lean_rate:N:=67000000000000.
Definition rows_fun:=mlstring ->list rng ->option(N*rng).
Definition least(A B:rows_fun):rows_fun:=fun f args=>match A f args,B f args with Some x,Some y=>Some(if fst x<=?fst y then x else y)|Some x,None=>Some x|None,o=>o end.
Definition holds {F} root(start:state 64 F) (T:rows_fun):Prop:=forall f args out,T f args=Some out ->YDb root start f args out.
Lemma least_holds {F} root(start:state 64 F)A B:holds root start A ->holds root start B ->holds root start(least A B).
Proof.
intros Ha Hb f args out Q;unfold least in Q;destruct(A f args)as[x|]eqn:X;destruct(B f args)as[y|]eqn:Y;try discriminate Q;
[destruct(_<=? _)|..];injection Q as<-;first[exact(Ha _ _ _ X)|exact(Hb _ _ _ Y)].
Qed.
Lemma fine_rows {F} root(start:state 64 F)T:rows_ok T F ->holds root start T.
Proof. intros H f args out Q ps body sh D s vs _;exact(H f args out Q ps body sh D s vs). Qed.
Definition no_loops:renv ->exp 64 ->prog 64 ->option N:=fun _ _ _=>None.
Lemma no_loops_hold {F} root(start:state 64 F):YJ2 root start no_loops.
Proof. intros l e q n Q;discriminate Q. Qed.
Definition base_rows:rows_fun:=known(Ydo Yie)sharp_rows.
Definition curves:rows_fun:=known YHA YJc.
Definition digits:rows_fun:=least base_rows(known(fst YlIp) (snd YlIp)).
Local Abbreviation grown T p:=(tier lean_rate T no_loops 100[]p).
Definition run_body:prog 64:=Yh guestFn_run_precompile.
Lemma grown_paid {F} root(start:state 64 F)T p n:holds root start T ->grown T p=Some n ->
forall s,reached root start p s ->mapped s ->has_heap s ->Yfx lean_rate s p n.
Proof.
intros H Q s Re M Hp;exact(YlC1 lean_rate T no_loops root start H(no_loops_hold root start)100%nat p[]n s Q Re M Hp(knows_none F s)).
Qed.
Definition body_of(o:option(list(mlstring*shape)*(prog 64*shape))):prog 64:=match o with Some(_,(p,_))=>p|None=>panLang.Skip end.
Lemma row_from {F} root(start:state 64 F)f p n:FLOOKUP Yi f=Some([],(p,One)) ->
(forall s,reached root start p s ->mapped s ->has_heap s ->Yfx lean_rate s p n) ->YdY lean_rate root start(f,([],n)).
Proof.
intros D P ps body sh D' s vs Re M Hp _ _ _.
assert(E:body=p)by exact(f_equal body_of(eq_trans(eq_sym D')D)).
clear D D';subst body;exact(P s Re M Hp).
Qed.
Lemma grown_holds {F} root(start:state 64 F)T f p n:FLOOKUP Yi f=Some([],(p,One)) ->holds root start T ->grown T p=Some n ->YdY lean_rate root start(f,([],n)).
Proof. intros D H Q;exact(row_from root start f p n D(grown_paid root start T p n H Q)). Qed.
Definition modexp_paid:N:=14854561479910.
Definition grown_names:list(mlstring*N):=[(strlit "pre_ecrecover",127);(strlit "pre_sha256",175);(strlit "pre_ripemd160",175);(strlit "pre_p256verify",127);
(strlit "pre_bls_g1_msm",4775);(strlit "pre_bls_g2_msm",4775);(strlit "pre_bls_pairing",2454);(strlit "pre_modexp",modexp_paid)].
Definition grown_rows:list Ydu:=List.map(fun a=>(fst a,([],snd a)))grown_names.
Definition pair_row:Ydu:=(strlit "pre_alt_bn128_pairing_check",([],few_wrapper_price)).
Lemma check_ecrecover:YfN(grown base_rows(Yh guestFn_pre_ecrecover))127=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_sha:YfN(grown base_rows(Yh guestFn_pre_sha256))175=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_ripemd:YfN(grown base_rows(Yh guestFn_pre_ripemd160))175=true. Proof. vm_compute;reflexivity. Qed.
Definition point_rows:=least base_rows(known(fst YlJJ)(snd YlJJ)).
Lemma check_p256:YfN(grown point_rows(Yh guestFn_pre_p256verify))127=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_modexp:YfN(grown digits(Yh guestFn_pre_modexp))modexp_paid=true. Proof. vm_compute;reflexivity. Qed.
 
Definition pre_new:N:=Eval vm_compute in match walk lean_rate base_rows no_loops(pair_row::grown_rows)200[]run_body with Some n=>n|None=>0 end.


Lemma new_computed:YfN(walk lean_rate base_rows no_loops(pair_row::grown_rows)200[]run_body)pre_new=true. Proof. vm_compute;reflexivity. Qed.


Lemma pair_decl:FLOOKUP Yi(strlit "pre_alt_bn128_pairing_check")=Some([],(Yh guestFn_pre_alt_bn128_pairing_check,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma pair_floor:floor_ok(Yh guestFn_pre_alt_bn128_pairing_check)=true.
Proof. vm_compute;reflexivity. Qed.
Ltac declared:=vm_compute;reflexivity.
Lemma decl_ecrecover:FLOOKUP Yi(strlit "pre_ecrecover")=Some([],(Yh guestFn_pre_ecrecover,One)). Proof. declared. Qed.
Lemma decl_sha:FLOOKUP Yi(strlit "pre_sha256")=Some([],(Yh guestFn_pre_sha256,One)). Proof. declared. Qed.
Lemma decl_ripemd:FLOOKUP Yi(strlit "pre_ripemd160")=Some([],(Yh guestFn_pre_ripemd160,One)). Proof. declared. Qed.
Lemma decl_p256:FLOOKUP Yi(strlit "pre_p256verify")=Some([],(Yh guestFn_pre_p256verify,One)). Proof. declared. Qed.
Lemma decl_g1:FLOOKUP Yi(strlit "pre_bls_g1_msm")=Some([],(Yh guestFn_pre_bls_g1_msm,One)). Proof. declared. Qed.
Lemma decl_g2:FLOOKUP Yi(strlit "pre_bls_g2_msm")=Some([],(Yh guestFn_pre_bls_g2_msm,One)). Proof. declared. Qed.
Lemma decl_pairs:FLOOKUP Yi(strlit "pre_bls_pairing")=Some([],(Yh guestFn_pre_bls_pairing,One)). Proof. declared. Qed.
Lemma decl_modexp:FLOOKUP Yi(strlit "pre_modexp")=Some([],(Yh guestFn_pre_modexp,One)). Proof. declared. Qed.
Local Opaque tier walk base_rows curves digits.
Section Prices.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall(YbV root start)Yie.
Lemma base_hold:holds root start base_rows.
Proof. exact(Ylj root start Yie Given). Qed.
Lemma curves_hold:holds root start curves.
Proof. exact(fine_rows root start curves(known_ok F YHA YJc YUa YVO)). Qed.
Lemma digits_hold:holds root start digits.
Proof.
refine(least_holds root start _ _ base_hold(fine_rows root start _ _)).
assert(G:good F YlIp).
{ exact(YlIq F). }
exact(known_ok F _ _(proj1 G) (proj2 G)).
Qed.
Definition blue_funded:Prop:=Qdak.YlK4 root start/\ forall s,reached root start blue_pair s->mapped s->QdZw.frame_values s.
Lemma grown_hold:blue_funded->List.Forall(YdY lean_rate root start)grown_rows.
Proof.
intros[Msm Blue];unfold grown_rows,grown_names;cbn[List.map fst snd].
repeat apply List.Forall_cons;[..|apply List.Forall_nil].
- exact(grown_holds root start _ _ _ _ decl_ecrecover base_hold(Ygh _ _ check_ecrecover)).
- exact(grown_holds root start _ _ _ _ decl_sha base_hold(Ygh _ _ check_sha)).
- exact(grown_holds root start _ _ _ _ decl_ripemd base_hold(Ygh _ _ check_ripemd)).
- refine(grown_holds root start _ _ _ _ decl_p256 _(Ygh _ _ check_p256)).
refine(least_holds root start _ _ base_hold(fine_rows root start _ _)).
exact(known_ok F _ _(proj1(YlJK F))(proj2(YlJK F))).
- refine(row_from root start _ _ _ decl_g1 _);intros s Re M H.
exact(QXQ.YME Qdai.fee_rate lean_rate s(Qdac.msm true)4775 ltac:(vm_compute;discriminate)ltac:(vm_compute;reflexivity)M H(Qdaj.YlK3 true s M H(Msm true s Re M))).
- refine(row_from root start _ _ _ decl_g2 _);intros s Re M H.
exact(QXQ.YME Qdai.fee_rate lean_rate s(Qdac.msm false)4775 ltac:(vm_compute;discriminate)ltac:(vm_compute;reflexivity)M H(Qdaj.YlK3 false s M H(Msm false s Re M))).
- refine(row_from root start _ _ _ decl_pairs _);intros s Re M H.
exact(blue_paid s M H(Blue s Re M)).
- exact(grown_holds root start _ _ _ _ decl_modexp digits_hold(Ygh _ _ check_modexp)).
Qed.
Lemma run_from R n:List.Forall(YdY lean_rate root start)R ->walk lean_rate base_rows no_loops R 200[]run_body=Some n ->Yb7 lean_rate root start run_body n.
Proof.
intros Rs Q s Re M H;refine(walk_ok lean_rate base_rows no_loops R root start base_hold(no_loops_hold root start)Rs 200 run_body[]n s Q Re M H _).
intros x a u Bad;discriminate Bad.
Qed.
Definition pairs_funded:Prop:=blue_funded/\ forall s,reached root start YnT s ->mapped s ->frame_values s.
Theorem run_precompile_paid:pairs_funded ->Yb7 lean_rate root start run_body pre_new.
Proof.
intros[Blue V];refine(run_from _ _(List.Forall_cons _ _(grown_hold Blue)) (Ygh _ _ new_computed)).
refine(row_from root start _ _ _ pair_decl _);intros s Re M H.
exact(YIf lean_rate s _ _ pair_floor M H(few_pairs_work root start s Re M(V s Re M))).
Qed.
End Prices.
End Qdal.

Module Qdam.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG QjJ QjC Qis QyL QG1 QaE Qat Qqo QN QT QQ QJ Qaj Qei Qzl QsL Qob QIA QHq QGq Qb0 Qw8 Qmx QFi QHr Quc QhA QjQ QGA QsB QG0 Qod QmV Qbi Qbe QaL Qw9 QGl QG5 QHc QaX QnU QtR Qwc Qsj Qgq QcT QHw QcV QBB Qvv QHe Qcy Qof QGm Qba Qom Qi6 QGy Qam QjN Qn0 Qqf Qja Qav Qqs Qij QeM QeO Qlh Qo8 Qoq Qfm QJm QiJ QsD QLi Qa4 QsH QjS QeA Qc9 Qc7 Qaa.

Open Scope N_scope.
Import QLp Qgk QNb QEA QMl QB5 QyV QJ Qaa QL5 QMr QJ0 QNz QNj QMR Qfm QkJ QFB QMZ QNn Qld QNX QL7 Qrp Qq1 QuZ QkL QaX QbS Qc2 QOp Qpb QtV QxZ QhI QQp QmM Qfp Qdh.
Import words.
Import QQW QWi QY5 Qyj QeM QeO QDj QdW7 QCH QEi QTW Qdal.
Local Opaque evaluate Yi guestAst evaluate_decls Yl9 Ydo walk.
Lemma pre_entry {F} root(start:state 64 F)n:
Yb7 lean_rate root start run_body n ->
YdY lean_rate root start(YhX n).
Proof.
intros P ps body sh D s vs R M H _ _ _.
assert(E:body=run_body)by exact(f_equal body_of(eq_trans(eq_sym D)QK9.run_decl)). subst body.
exact(P s R M H).
Qed.
End Qdam.

Module Qdan.
Import byte.
Import QjA QOL QOk Qiz Qag QoY QMb QDo QuE QvG QLy QhT QaV QpP QdP Qax Qbq Qbg QEh QeC QDX QPG QKq QgZ Qau QaT Qa9 QxE Qca Qbk QaU Qa8 Qbn Qc8 QdW QdG QzM Qs5 QN8 QaR Qaq Qaz Qby QmR Qk6 Qas QmE QOE QGf QPw QNc QMc QcA QcZ QiU Qgp QoQ QiT Qkg Qxm QjU QxW QQP QoA Qbp Qux Qdr.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QOM QPq QON QQ0 QI0 Qtz Qar Qda Qjt QbF QaC QbI QAU Qcd QPv QC1 QRz Qni QRA QRB QRw QRC QhH QaW.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QME Qhh Qya QQQ QBd QRy QPc QN7 QBY Qef QeE QY QT QU Qke QQG QIG QEF QQA QSh QyR Qb3 Qan QaJ QZ Qap Qbh QaF Qaj Qu4 Qm5 Qkb QQ Qab QA1 Qai QJ Qac QC7 Qaa QmS QN QkE QdF QG Qad Qbi Qae Quf QNa QOo Qbo QRO QRj Qah Qci QcR QxJ Qb6 QJk Qaf Qgu QAe Qmi QM6 Qa3 Qmp Qao Qjh QjV Qak QaK QaG Qa2 Qqy Qvu QB2 QFa Qav Qj3 QbT.

Import QyW QRW QSm QjF Qlk.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation YjW:=(Yh guestFn_frame_start).
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem.
Import Ast.
Import Qbg QT QU Qax Qdv QdG Qag Qaf Qao QJ QN Qam.

Import QHM Qa6i Qa6r Qa2j QaAK Qgw QacM Qbw Qbl Qbx QdZw.
Local Opaque evaluate Yi guestAst.
 
 
Definition pair_mark(p:prog 64):bool:=match p with Dec x _ _ _=>bool_decide(x=strlit "msg") &&hasc(strlit "bn254_pairing_check")p|_=>false end.
Example pair_marked:pair_mark YnT=true.
Proof. vm_compute;reflexivity. Qed.
Definition pair_users:list funname:=Eval vm_compute in Nat.iter 24 more_users[strlit "pre_alt_bn128_pairing_check"].
Definition apart f:=negb(in_list pair_users f).
Example apart_closed:forallb(YaG pair_mark apart)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition pairs_ok {F}(root:prog 64)(s:state 64 F):=forall e,reached root s YnT e ->frame_values e.
Theorem pairs_lexical {F}(names:list funname)(root:prog 64)(s:state 64 F):code s=Yi ->
excludes_site pair_mark(fun f=>named names f||apart f)root=true ->
(forall f c x args b ls rt,named names f=true ->lreach root s c x ->YN c f args ->QJ.entry_call x f args b ls rt ->
pairs_ok b(set_locals ls(dec_clock x))) ->pairs_ok root s.
Proof.
intros C O All e At.
destruct(Yop pair_mark(named names)apart apart_closed root s _ e C O At ltac:(vm_compute;reflexivity))
as(f&c&x&args&b&ls&rt&N&L&Here&En&In).
exact(All f c x args b ls rt N L Here En e In).
Qed.
 
Local Abbreviation check_name:=(strlit "pre_alt_bn128_pairing_check").
Lemma leaf_never_falls {F}(s t:state 64 F)name:evaluate(Yld name,s)=(None,t) ->False.
Proof.
unfold Yld;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
destruct(evaluate(panLang.Call _ _ _,s))as[[o|]u];[discriminate|].
rewrite evaluate_eqn;cbn[evaluate_body eval];destruct(_<=? _);discriminate.
Qed.
Lemma arm_falls {F} i name(s u:state 64 F):evaluate(If(pre_guard i)(Yld name)panLang.Skip,s)=(None,u) ->u=s.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s(pre_guard i))as[[[w]|fs|nm fs]|];try discriminate.
destruct(negb _);[intro E;destruct(leaf_never_falls _ _ _ E)|rewrite evaluate_eqn;cbn[evaluate_body];congruence].
Qed.
Fixpoint last_free p(plan:pre_plan p):bool:=match plan with Last q=>negb(hasc check_name q)|Arm _ _ _ r=>last_free _ r end.
Lemma leaf_site {F} name(s x:state 64 F)c a:lreach(Yld name)s c x ->YN c check_name a ->x=s.
Proof.
intros L Here;unfold Yld in L;destruct(YeD _ _ _ _ _ L)as[(-> &_)|[In|(u&_&Bad)]];[contradiction Here| |].
- destruct(YXi _ _ _ _ In)as[(_& ->)|(b&v&Down&_)];[reflexivity|inversion Down].
- exfalso;exact(YgA _ _ _ _ _ _ Bad Here eq_refl).
Qed.
Lemma arm_site {F} p(plan:pre_plan p):last_free p plan=true ->forall(s x:state 64 F)c a,lreach p s c x ->YN c check_name a ->x=s.
Proof.
induction plan as[p|i name tail rest IH];cbn[last_free];intros Free s x c a L Here.
- apply negb_true_iff in Free;exfalso;exact(YgA _ _ _ _ _ _ L Here Free).
- unfold YaVc in L;destruct(YeD _ _ _ _ _ L)as[(-> &_)|[In|(u&Run&Tail)]];[contradiction Here| |].
+destruct(YXi _ _ _ _ In)as[(-> &_)|(b&v&Down&Later)];[contradiction Here|].
inversion Down;subst;match type of Later with context[if ?g then _ else _]=>destruct g end;[exact(leaf_site _ _ _ _ _ Later Here)|].
exfalso;exact(YgA _ _ _ _ _ _ Later Here eq_refl).
+rewrite<-(arm_falls _ _ _ _ Run);exact(IH Free _ _ _ _ Tail Here).
Qed.
Example route_free:last_free _ YaVd=true.
Proof. vm_compute;reflexivity. Qed.
 
Example wrapper_inside:match YnT with Dec _ _ _ q=>excludes_site pair_mark apart q|_=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Lemma wrapper_once {F}(s e:state 64 F):code s=Yi ->reached YnT s YnT e ->e=s.
Proof.
intros C R;destruct(Ya2 _ _ _ _ R)as[(_&E)|(q&u&Edge&Tail)];[first[exact E|exact(eq_sym E)]|exfalso].
pose proof wrapper_inside as In;pose proof(Yfb _ _ _ _ C Edge)as Cu.
destruct YnT eqn:Shape;try discriminate In.
inversion Edge;subst.
pose proof(YaT pair_mark apart apart_closed _ _ _ _ Cu In Tail)as Bad;rewrite<-Shape in Bad.
rewrite pair_marked in Bad;discriminate Bad.
Qed.
Theorem route_pairs {F}(s:state 64 F):code s=Yi ->frame_values s ->pairs_ok YNK s.
Proof.
intros C V;refine(pairs_lexical[check_name]YNK s C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En e In.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
pose proof(arm_site _ YaVd route_free _ _ _ _ L Here)as ->.
assert(b=YnT)as ->by(rewrite(Qci.entry_body s _ _ _ _ _ C En);reflexivity).
rewrite(wrapper_once _ _(C:code(set_locals ls(dec_clock s))=Yi)In).
exact(frame_values_preserved s _ eq_refl V).
Qed.
End Qdan.

Module Qdao.
Import byte.
Import QjA QOL QOk Qiz Qag QoY QMb QDo QuE QvG QLy QhT QaV QpP QdP Qax Qbq Qbg QEh QeC QDX QPG QKq QgZ Qau QaT Qa9 QxE Qca Qbk QaU Qa8 Qbn Qc8 QdW QdG QzM Qs5 QN8 QaR Qaq Qaz Qby QmR Qk6 Qas QmE QOE QGf QPw QNc QMc QcA QcZ QiU Qgp QoQ QiT Qkg Qxm QjU QxW QQP QoA Qbp Qux Qdr.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QOM QPq QON QQ0 QI0 Qtz Qar Qda Qjt QbF QaC QbI QAU Qcd QPv QC1 QRz Qni QRA QRB QRw QRC QhH QaW.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QME Qhh Qya QQQ QBd QRy QPc QN7 QBY Qef QeE QY QT QU Qke QQG QIG QEF QQA QSh QyR Qb3 Qan QaJ QZ Qap Qbh QaF Qaj Qu4 Qm5 Qkb QQ Qab QA1 Qai QJ Qac QC7 Qaa QmS QN QkE QdF QG Qad Qbi Qae Quf QNa QOo Qbo QRO QRj Qah Qci QcR QxJ Qb6 QJk Qaf Qgu QAe Qmi QM6 Qa3 Qmp Qao Qjh QjV Qak QaK QaG Qa2 Qqy Qvu QB2 QFa Qav Qj3 QbT.

Import QyW QRW QSm QjF Qlk.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation YjW:=(Yh guestFn_frame_start).
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem.
Import Ast.
Import Qbg QT QU Qax Qdv QdG Qag Qaf Qao QJ QN Qam.

Import QHM Qa6i Qa6r Qa2j QaAK Qgw QacM Qbw Qbl Qbx.
Local Opaque evaluate Yi guestAst.
Import Qdan QkT Qj4 QaU QacM Qbw Qbg Qag QdZw.
Local Opaque evaluate Yi guestAst.
 
Definition transfer_name f:=(f=strlit "move_ether" \/f=strlit "emit_transfer_log").
Definition transfer_keeps {F}(en:state 64 F)(a:word 64):=forall site f caller args b ls rt o t,transfer_name f ->
reached prologue en site caller ->YN site f args ->QJ.entry_call caller f args b ls rt ->
evaluate(b,set_locals ls(dec_clock caller))=(o,t) ->Yaf o ->memory t a=memory caller a.
Definition run_site(p:prog 64):bool:=match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "run_precompile")|_=>false end.
Definition entry_callee f:=arithmetic_reader 3 f||bool_decide(f=strlit "move_ether") ||bool_decide(f=strlit "emit_transfer_log").
Definition below f:=apart f||bool_decide(f=strlit "run_precompile") ||bool_decide(f=strlit "pre_alt_bn128_pairing_check").
Example Yksx:forallb(YaG run_site below)(functions guestAst)=true/\
reached_prefix_check run_site below(arithmetic_read_only(arithmetic_reader 3))entry_callee prologue=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem prologue_cells {F}(en x:state 64 F)site args(K:word 64->Prop):code en=Yi ->(forall a,K a ->transfer_keeps en a) ->
reached prologue en site x ->YN site(strlit "run_precompile")args ->forall a,K a ->memory x a=memory en a.
Proof.
intros C Keep At Here.
assert(Mark:run_site site=true)by(destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity).
destruct Yksx as(Closed&Prefix).
refine(reached_prefix_sound run_site below(arithmetic_read_only(arithmetic_reader 3))entry_callee prologue en
(fun s=>forall a,K a ->memory s a=memory en a)_ _ _ Closed prologue Prefix en site x C(reached_root _ _)(fun _ _=>eq_refl)At Mark).
- intros s t Same Prior a Ka;rewrite<-(Prior a Ka);exact(f_equal(fun d=>fst d a)Same).
- intros p Pure u r t Now Prior Run _ a Ka;rewrite<-(Prior a Ka).
exact(f_equal(fun d=>fst d a)(Ydk _(@YbQ F 3)p Pure u t r(YP _ _ C _ _ Now)Run)).
- intros p f args0 Ok Called u b ls rt r t Now Prior Enter Run Flow a Ka;rewrite<-(Prior a Ka).
unfold entry_callee in Ok;rewrite !orb_true_iff in Ok;destruct Ok as[[Pure|M]|M].
+destruct Enter as(vs&Args&Look&Tick);pose proof(YP _ _ C _ _ Now)as Cu;rewrite Cu in Look.
exact(f_equal(fun d=>fst d a)(YbQ 3 f Pure vs b ls rt Look(set_locals ls(dec_clock u))t r Cu Run)).
+apply bool_decide_spec in M;exact(Keep a Ka p f u args0 b ls rt r t(or_introl M)Now Called Enter Run Flow).
+apply bool_decide_spec in M;exact(Keep a Ka p f u args0 b ls rt r t(or_intror M)Now Called Enter Run Flow).
Qed.
Definition frame_cells(ev msg a:word 64):=a=(ev+n2w 112)%w \/a=(ev+n2w 64)%w \/a=(msg+n2w 96)%w.
Theorem prologue_pairs {F}(en:state 64 F)ev msg n gas:code en=Yi ->
FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->Yj en ev 112=panSem.Word msg ->Yj en msg 96=panSem.Word n ->
Yj en ev 64=panSem.Word gas ->w2n n<=2^32 ->w2n gas<=30002500 ->(forall a,frame_cells ev msg a ->transfer_keeps en a) ->pairs_ok prologue en.
Proof.
intros C Ev Msg N G Size Cap Keep.
refine(pairs_lexical[strlit "run_precompile"]prologue en C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt Na L Here En.
unfold named in Na;cbn[existsb]in Na;apply orb_true_iff in Na as[Na|Na];[|discriminate Na];apply bool_decide_spec in Na;subst f.
pose proof(Yac _ _ _ _ L)as At;pose proof(YP _ _ C _ _ At)as Cx.
assert(b=YNK)as ->by(rewrite(Qci.entry_body x _ _ _ _ _ Cx En);reflexivity).
pose proof(prologue_cells en x c args(frame_cells ev msg)C Keep At Here)as Same.
apply route_pairs;[exact Cx|apply(frame_values_preserved x _ eq_refl)].
exists ev,msg,n,gas;unfold Yj in*;rewrite !Same by(unfold frame_cells;auto).
rewrite(proj2(Yak _ _(proj1 closed_active_frame)_ _ _ _ C(proj1 prologue_keeps_active)At));auto 8.
Qed.
Theorem start_pairs(entry:S):code entry=Yi ->
(forall p,reached YjW entry prologue p ->Yl p=Yl entry ->pairs_ok prologue p) ->pairs_ok YjW entry.
Proof.
intros C All.
refine(pairs_lexical[strlit "frame_prologue"]YjW entry C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(prologue_walk entry x c args L Here)as(E& ->).
pose proof(Yac _ _ _ _ L)as Rx.
pose proof(YbK _ _ _ _ _ _ _ _ _ Rx Here En)as Ry.
assert(B:b=prologue)by(rewrite(Qci.entry_body x _ _ _ _ _(YP _ _ C _ _ Rx)En);reflexivity).
subst b;exact(All _ Ry E).
Qed.
End Qdao.

Module Qdap.
Import byte.
Import QjA QOL QOk Qiz Qag QoY QMb QDo QuE QvG QLy QhT QaV QpP QdP Qax Qbq Qbg QEh QeC QDX QPG QKq QgZ Qau QaT Qa9 QxE Qca Qbk QaU Qa8 Qbn Qc8 QdW QdG QzM Qs5 QN8 QaR Qaq Qaz Qby QmR Qk6 Qas QmE QOE QGf QPw QNc QMc QcA QcZ QiU Qgp QoQ QiT Qkg Qxm QjU QxW QQP QoA Qbp Qux Qdr.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QOM QPq QON QQ0 QI0 Qtz Qar Qda Qjt QbF QaC QbI QAU Qcd QPv QC1 QRz Qni QRA QRB QRw QRC QhH QaW.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QME Qhh Qya QQQ QBd QRy QPc QN7 QBY Qef QeE QY QT QU Qke QQG QIG QEF QQA QSh QyR Qb3 Qan QaJ QZ Qap Qbh QaF Qaj Qu4 Qm5 Qkb QQ Qab QA1 Qai QJ Qac QC7 Qaa QmS QN QkE QdF QG Qad Qbi Qae Quf QNa QOo Qbo QRO QRj Qah Qci QcR QxJ Qb6 QJk Qaf Qgu QAe Qmi QM6 Qa3 Qmp Qao Qjh QjV Qak QaK QaG Qa2 Qqy Qvu QB2 QFa Qav Qj3 QbT.

Import QyW QRW QSm QjF Qlk.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation YjW:=(Yh guestFn_frame_start).
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem.
Import Ast.
Import Qbg QT QU Qax Qdv QdG Qag Qaf Qao QJ QN Qam.

Import QHM Qa6i Qa6r Qa2j QaAK Qgw QacM Qbw Qbl Qbx.
Local Opaque evaluate Yi guestAst.
Import Qdan QkT Qj4 QaU QacM Qbw Qbg Qag.
Local Opaque evaluate Yi guestAst.
Import Qdao QR1 QbfM QbfN Qvq Q1g QX7 Qef QdZw.
Local Opaque evaluate Yi guestAst.
 
Theorem transfer_cells input ctxt s0 k lower(entry en:S)cr child msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YjW entry ->late_run lower YjW entry ->
YF entry child ->YH child ->Yj entry child 112=panSem.Word msg ->
scratchStart<=w2n cr ->w2n cr+104<=w2n child ->Yyq entry child cr msg ->
reached YjW entry prologue en ->Yl en=Yl entry ->
forall a,w2n child<=w2n a ->transfer_keeps en a.
Proof.
intros D start U P At Late Ev Fr Ptr Lo Gap Mode R F a High.
assert(Time:lower<=clock(snd(evaluate(YjW,entry)))).
{ destruct(evaluate(YjW,entry))as[r0 t0]eqn:E0;exact(Late _ _ E0). }
pose proof(YZM input ctxt s0 k lower entry en cr child msg D U P At Time Ev Fr Ptr Lo Mode R F)as Move.
pose proof(Yn _ _ _ _ _ _ At R)as Pro.
assert(C0:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Ev1:YF en child)by(change(YF(Yl en)child);now rewrite F).
assert(Room:w2n child+280<=2965299200)by exact(proj1(proj2 Fr)).
assert(Tag:w2n(cr+n2w 103)%w=w2n cr+103)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Fresh:YgM en child(cr+n2w 103)%w).
{ apply(Ytv entry en _ _ Fr(proj2(proj2 Mode)));intros cell _;exact(f_equal(fun st=>memory st cell)F). }
pose proof(late_reached _ _ _ _ _ Late R)as Late1.
assert(Emit:forall site x args,reached prologue en site x ->YN site(strlit "emit_transfer_log")args ->YgM x child(cr+n2w 103)%w).
{ intros site x args Ax Call;apply(Ytv en x _ _ Fr Fresh);intros w Later;rewrite Tag in Later.
refine(YWB input ctxt s0 k en x site w lower D Pro _ _ Ax(ex_intro _ args Call)).
- destruct(evaluate(prologue,en))as[r0 t0]eqn:E0;exact(Late1 _ _ E0).
- intros p u args0 b ls rt r z Au Cu Eu Ru Fu _;exact(Move w ltac:(lia)p u args0 b ls rt Au Cu Eu r z Ru Fu). }
intros site f caller args b ls rt o t Name Ac Call Enter Run Flow;destruct Name as[->| ->].
- exact(Move a ltac:(lia)site caller args b ls rt Ac Call Enter o t Run Flow).
- exact(YfTH input ctxt s0 k en site caller args b ls rt child(cr+n2w 103)%w a D C0 Pro Ev1 Fr ltac:(lia)High
Emit Ac Call Enter o t Run Flow).
Qed.
 
Definition open_more(z p:S)m child:=exists entry cr,reached YfE z YjW entry/\reached YjW entry prologue p/\Yl p=Yl entry/\
scratchStart<=w2n cr/\w2n cr+104<=w2n child/\w2n child+280<=w2n m/\Yd7(w2n cr)(globals entry) /\YgM entry child(cr+n2w 103)%w/\
Yj p child 64=Yj z m 40.
Theorem open_pairs(z:S)m kd ev rec:mapped z ->Ya z(strlit "cm")m ->Ya z(strlit "kind")kd ->YiP z(strlit "csnap"::YfD) ->
FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->
Y8 z ->Ybh z ->YH ev ->FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->w2n m<=w2n ev ->
(forall p child,reached YfE z prologue p ->open_facts z p m child ->open_more z p m child ->pairs_ok prologue p) ->pairs_ok YfE z.
Proof.
intros M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Before All.
refine(pairs_lexical[strlit "frame_start"]YfE z(proj1 M)ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(open_walk z x m kd ev rec c args M Cm Kind Sc Ev Cur L Here)
as(op&opened&child&cr&Path&E&Msg&Tag&Open&Mx&G& -> &Act&C&_&_&Keep).
assert(Mop:mapped op)by(change(mapped(Yl op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(open_geometry op opened x m kd ev rec child cr Mop
ltac:(change(Y8(Yl op));now rewrite E)
ltac:(unfold Ybh;rewrite Ge;exact Em)Fr
ltac:(rewrite Ge;exact Ev)ltac:(rewrite Ge;exact Cur)ltac:(rewrite Ge;exact Ptr)
Room Before Msg Tag Open G C Keep)
as(Fc&Lo&Gap&Cut&Link&Upper&Lower&Hp&Order&Fresh).
rewrite Me in Upper,Lower;unfold Yo in Hp;rewrite Ge in Hp.
pose proof(Yac _ _ _ _ L)as Rx.
pose proof(YbK _ _ _ _ _ _ _ _ _ Rx Here En)as Ry.
assert(B:b=YjW)by(rewrite(Qci.entry_body x _ _ _ _ _(proj1 Mx)En);reflexivity).
subst b;apply start_pairs;[exact(proj1 Mx)|].
intros p Rp Ep.
change(Yl p=Yl x)in Ep.
 
assert(Gas:Yj x child 64=Yj z m 40).
{ pose proof Ar as(hp0&fp&sp& (_&Fp&Sp) &Ord);change(FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord sp))in Sp;rewrite Ptr in Sp;injection Sp as<-.
pose proof Ord as(_&_&_&Low0&_).
assert(Evo:FLOOKUP(globals op)(strlit "ev")=Some(ValWord ev))by(rewrite Ge;exact Ev).
assert(Fpo:FLOOKUP(globals op)(strlit "frame_mem_ptr")=Some(ValWord fp))by(rewrite Ge;exact Fp).
assert(Spo:FLOOKUP(globals op)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Ge;exact Ptr).
assert(Cont:Yqb op)by(exists rec;rewrite Ge;exact Cur).
pose proof(YGi op opened ev m fp m _ _ Mop Evo Msg Fpo Spo Low0(or_intror(N.le_refl _))Room(Ybp op m 120)Open)as Length.
destruct(Yawj op opened ev kd m fp m _ _ _ _ Mop Evo Cont Tag Msg Fpo Spo Low0(N.le_refl _)Room
(Ybp op m 120)Length(Ybp op m 40)(Ybp op m 48)Open)as(c1&_&Same&_&_&_&G64&_).
injection Same as<-.
assert(W:w2n(child+n2w 64)%w=w2n child+64).
{ pose proof(proj1(proj2 Fc))as Top;change(w2n child+280<=2965299200)in Top.
apply Yq;change(dimword 64)with 18446744073709551616;lia. }
unfold Yj at 1;rewrite Keep.
- change(Yj opened child 64=Yj z m 40);rewrite G64,<-(Ybp op m 40);unfold Yj;now rewrite Me.
- intros(i&I&Bad);apply(f_equal w2n)in Bad;rewrite W in Bad;rewrite Yq in Bad by(pose proof(w2n_lt child);lia);lia. }
refine(All p child(Yn _ _ _ _ _ _ Ry Rp)_ _).
- pose proof(f_equal globals Ep:globals p=globals x)as Gp.
pose proof(f_equal memory Ep:memory p=memory x)as Mp.
split;[change(mapped(Yl p));rewrite Ep;exact Mx|].
split;[unfold YF;rewrite Gp;exact Act|split;[exact Fc|]].
split;[unfold Yj;rewrite Mp;exact Link|].
split;[rewrite Mp;exact Upper|split;[rewrite Mp;exact Lower|]].
split;[unfold Yo;rewrite Gp;exact Hp|].
exists op,opened;repeat split;try assumption;try exact(proj1 Mop);try exact(proj2 Mop);now rewrite Gp.
- exists(set_locals ls(dec_clock x)),cr;split;[exact Ry|split;[exact Rp|split;[exact Ep|]]].
split;[exact Lo|split;[exact Gap|split;[exact Cut|split;[exact Order|split;[|]]]]].
+apply(Ytv x _ _ _ Fc Fresh);intros cell _;reflexivity.
+unfold Yj at 1;rewrite(f_equal memory Ep:memory p=memory x);exact Gas.
Qed.
Section Pins.
Context(cacheTag:Ygu).
Theorem open_site_pairs ws kb X input ctxt s0 k lower(z:S)m kd ev rec bs pl rows n bo arr tx log buf msg fence first sender recipient size gas:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YfE z ->late_run lower YfE z ->
Ya9 start ws ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Ya z(strlit "cm")m ->Ya z(strlit "kind")kd ->YiP z(strlit "csnap"::YfD) ->
FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->
Y8 z ->Ybh z ->YH ev ->FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->w2n m<=w2n ev ->
Ydp cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb X ->
Ybu z bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals z)(strlit "journal")=Some(ValWord log) ->
Yj z m 16=panSem.Word sender ->Yj z m 32=panSem.Word recipient ->
Ycv bs tx msg fence first z sender ->Ycv bs tx msg fence first z recipient ->
Yj z m 96=panSem.Word size ->Yj z m 40=panSem.Word gas ->w2n size<=2^32 ->w2n gas<=30002500 ->
pairs_ok YfE z.
Proof.
intros D start builder U P Site Late Work Before After Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Low Bundle Tbl Journal From To Sender Recipient Size Gas Fit Cap.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Site)as M.
refine(open_pairs z m kd ev rec M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Low _).
intros p child R(Mp&Act&Fc&Link&Upper&Lower&Hp&op&opened&E&Mop&Open&G) (entry&cr&Re&Rp&Ep&Lo&Gap&Cut&Order&Fresh&G64).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
assert(De:memaddrs p=memaddrs z)by exact(YbD _ _ _ _ R).
assert(Be:be p=be z)by exact(reached_byte_order _ _ _ _ R).
assert(Dop:memaddrs op=memaddrs z)by exact(f_equal memaddrs E).
assert(Bop:be op=be z)by exact(f_equal be E).
assert(Top:Ybu op bs pl rows n bo arr tx log builder msg fence first).
{ refine(Yel z op _ _ _ _ _ _ _ _ _ _ _ _ _ Dop Bop Tbl);unfold Yy;now rewrite Ge,Me. }
destruct(entry_tables op opened p child bs pl rows n bo arr tx log builder msg fence first Mop
(eq_trans De(eq_sym Dop))(eq_trans Be(eq_sym Bop))Open G ltac:(rewrite Me;exact Lower)Top)as(Switch&Te&J).
assert(Pass:Yb6 z p bs tx msg fence first).
{ exact(YeL z op p _ _ _ _ _(Ya1 z op _ _ _ _ _ E)(proj1 Switch)). }
pose proof(proj1 Tbl)as(hp&old&fresh&warm&H&Al&Lim&_).
change(w2n hp<=scratchStart)in Lim.
assert(Placed:Ydp cacheTag p bs pl rows n bo arr tx log buf msg fence first ws kb X).
{ refine(YKo cacheTag z p hp hp bs pl rows n bo arr tx log buf msg fence first ws kb X H(Hp hp H)Al
(conj(N.le_refl _)Lim)De Be _ Before After _ Bundle).
- intros key I0.
pose proof(proj1(forallb_forall _ _)Y4U key I0)as Pq;apply andb_true_iff in Pq as[Cl B].
rewrite G,(Yap _ _ Cl(Yh guestFn_frame_open,op) (proj1 Mop)B _ _ Open).
cbn[snd];now rewrite Ge.
- intros q _ Bound0;apply Lower;lia. }
assert(Cells:forall i,i<176 ->Yj p m i=Yj z m i).
{ intros i I;unfold Yj;apply Upper;rewrite Yq by lia;lia. }
refine(prologue_pairs p child m size gas(proj1 Mp)Act Link(eq_trans(Cells 96 ltac:(lia))Size)(eq_trans G64 Gas)Fit Cap _).
assert(Eg:globals p=globals entry)by exact(f_equal globals Ep).
assert(Eme:memory p=memory entry)by exact(f_equal memory Ep).
pose proof(Yn _ _ _ _ _ _ Site Re)as Top0.
assert(Mode:Yyq entry child cr m).
{ split;[|exact(conj Order Fresh)].
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,recipient.
split;[exact(Yel p entry _ _ _ _ _ _ _ _ _ _ _ _(eq_sym(f_equal(@Yy _)Ep))(eq_sym(f_equal memaddrs Ep))(eq_sym(f_equal be Ep))Te)|].
split;[rewrite<-Eg,J,Ge;exact Journal|].
split;[unfold Yj;rewrite<-Eme;exact(eq_trans(Cells 16 ltac:(lia))From)|].
split;[unfold Yj;rewrite<-Eme;exact(eq_trans(Cells 32 ltac:(lia))To)|].
assert(Back:forall key,Ycv bs tx msg fence first z key ->Ycv bs tx msg fence first entry key).
{ intros key K0;apply(YgK p entry);[intros Ow;apply Yg7;exact(eq_sym Ep)|exact(YgK z p _ _ _ _ _ key Pass K0)]. }
exact(conj(Back _ Sender)(Back _ Recipient)). }
pose proof(transfer_cells input ctxt s0 k lower entry p cr child m D U P Top0(late_reached _ _ _ _ _ Late Re)
ltac:(unfold YF;rewrite<-Eg;exact Act)Fc ltac:(unfold Yj;rewrite<-Eme;exact Link)Lo Gap Mode Rp Ep)as Keep.
pose proof(proj1(proj2 Fc))as Roof;change(w2n child+280<=2965299200)in Roof.
intros a[->|[->| ->]];apply Keep;rewrite Yq by(change(dimword 64)with 18446744073709551616 in*;lia);lia.
Qed.
End Pins.
End Qdap.

Module Qdaq.
Import byte.
Import QjA QOL QOk Qiz Qag QoY QMb QDo QuE QvG QLy QhT QaV QpP QdP Qax Qbq Qbg QEh QeC QDX QPG QKq QgZ Qau QaT Qa9 QxE Qca Qbk QaU Qa8 Qc8 QdW QdG QzM Qs5 QN8 QaR Qaq Qaz Qby QmR Qk6 Qas QmE QOE QGf QPw QNc QMc QcA QcZ QiU Qgp QoQ QiT Qkg Qxm QjU QxW QQP Qbp Qux Qdr QOM QPq QON QQ0 QI0 Qtz Qar Qda Qjt QbF QaC QbI QAU Qcd QPv QC1 QRz Qni QRA QRB QRw QRC QhH QaW Quf QNa QOo Qbo QRO QRj Qah Qci QcR QxJ QJk Qaf Qmi Qa3 Qmp Qao QaK QaG Qa2 Qqy Qvu QB2 QFa Qav QyW QSm QjF Qlk Q2q Qqa Qk4 QO1 Q2R.
Import Qs3 QaN QcI MessageFields Qaw Qbn Qa7 QeJ Qa6 Qat QaE QpC Qgl.
Import Qak Qa1.
Import asm.
Import Classical.
Import HostMemory.
Import QME Qhh Qya QQQ QBd QRy QPc QN7 QBY Qef Qb6 QeE QY Qke QQG QIG QEF QQA QSh QyR Qb3 Qan QaJ Qbh QaF Qaj Qu4 Qm5 Qkb QbT Qab QA1 Qai QJ Qac QC7 Qaa QmS QkE QdF QG Qad Qbi Qae.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panProps.
Import Ast.
Import QT QN QU QaD QbL QTP Qvk QTX QUe QTY QTZ.
Import Base.
Import words alignment.
Import lemmas.
Import panSem.
Import SourceSemantics Parameters.
Import Qap QQ QZ QRW Qog Ql5 Qkl QaP QkQ Qup QnE QjV Qjh QtD QqM QMT Qq7 QFn QxI QAe Qgu QkY QoA QPp QM6 QoU Qj3 QHM.

Import QtD QqM QMT Qq7 QFn QxI QAe Qgu QkY QoA QPp QM6 QoU Qj3 Q37 QdVm Qbsb Qbsa Qa59 QHM QD7 Qdan Qdao Qdap QdZw.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Definition call_keys:list mlstring:=[strlit "gas";strlit "in_size"].
Local Abbreviation child_body:=(Yh guestFn_start_child).
Local Abbreviation message_site:=Qs3.child_msg_site.
Theorem generic_slots(s x:S)c a ev empty:code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
lreach Ybn s c x ->YN c(strlit "start_child")a ->
exists v,reached Ybn s message_site v/\lreach message_site v c x/\YAS call_keys s v/\globals v=globals s/\
(forall q,(forall off,List.In off[144;152;216] ->q<>(ev+n2w off)%w) ->memory v q=memory s q).
Proof.
intros Code Ev Empty L Here.
destruct message_shape as(S1&S2&N1&N2).
pose proof(reached_root Ybn s)as Root;rewrite begin_generic_shape in L;change(reached Ybn s(Dec(strlit "empty")One(Var Global(strlit "evm_empty")) (Seq YEG(Dec(strlit "msg")One(Yba(strlit "ev")112)YaoX)))s)in Root.
destruct(YlP _ _ _ _ _ _ _ L)as[(-> &_)|(e&Read&_&L1)];[contradiction Here|].
change(FLOOKUP(globals s)(strlit "evm_empty")=Some e)in Read;rewrite Empty in Read;injection Read as<-.
set(y0:=set_var(strlit "empty")(ValWord empty)s)in*.
assert(At:=reached_child _ _ _ _ _ _ Root(dec_run(strlit "empty")One(Var Global(strlit "evm_empty"))_ s(ValWord empty)Empty eq_refl)).
destruct(YeD _ _ _ _ _ L1)as[(-> &_)|[Bad|(y&Clear&L2)]];[contradiction Here|exfalso;exact(YgA _ _ _ _ _ _ Bad Here N2)|].
assert(Local:Ya y0(strlit "empty")empty)by(unfold y0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YcMp y0 y ev empty Code Local Ev Empty Clear)as(G&Foot).
assert(AtY:=reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Clear)).
destruct(YlP _ _ _ _ _ _ _ L2)as[(-> &_)|(vm&V&_&L3)];[contradiction Here|].
destruct(QiG.YQU _ _ _ V)as([msg] & ->).
set(u:=set_var(strlit "msg")(ValWord msg)y)in*.
pose proof(reached_child _ _ _ _ _ _ AtY(dec_run(strlit "msg")One(Yba(strlit "ev")112)_ y(ValWord msg)V eq_refl))as Du.
change(lreach(Seq YUt(snd YxF))u c x)in L3.
destruct(YeD _ _ _ _ _ L3)as[(-> &_)|[Bad|(mid&Guard&L4)]];[contradiction Here|exfalso;exact(YgA _ _ _ _ _ _ Bad Here N1)|].
destruct(Yaoz _ _ Guard)as(-> &_).
pose proof(reached_child _ _ _ _ _ _ Du(seq_right_run _ _ _ _ Guard))as Dr.
change(reached Ybn s(snd YxF)u)in Dr;rewrite S1 in L4,Dr.
destruct(YlP _ _ _ _ _ _ _ L4)as[(-> &_)|(cd&Vc&Sc&L5)];[contradiction Here|].
pose proof(reached_child _ _ _ _ _ _ Dr(dec_run _ _ _ _ _ _ Vc Sc))as Dt.
rewrite S2 in L5,Dt.
set(w0:=set_var(strlit "call_data")cd u)in*.
assert(C0:code w0=Yi)by exact(YP _ _ Code _ _ Dt).
destruct(lexical_marker w0 x(strlit "child_mark")(strlit "scratch_mark")(strlit "scratch_ptr")_ c a(strlit "start_child")C0 ltac:(vm_compute;reflexivity)ltac:(intro Bad;discriminate Bad)L5 Here)as(v1&w1&_&E1&L6&R6).
assert(C1:code w1=Yi)by(rewrite E1;exact C0).
destruct(lexical_marker w1 x(strlit "child_mem_mark")(strlit "frame_mem_mark")(strlit "frame_mem_ptr")_ c a(strlit "start_child")C1 ltac:(vm_compute;reflexivity)ltac:(intro Bad;discriminate Bad)L6 Here)as(v2&w2&_&E2&L7&R7).
exists w2;split;[exact(Yn _ _ _ _ _ _ Dt(Yn _ _ _ _ _ _ R6 R7))|split;[exact L7|]].
split;[|split].
- intros key Member.
assert(Other:framed key YEG=true/\key<>strlit "msg" /\key<>strlit "empty" /\key<>strlit "call_data" /\key<>strlit "child_mark" /\key<>strlit "child_mem_mark").
{ destruct Member as[<-|[<-|[]]];repeat split;discriminate||reflexivity. }
destruct Other as(Fk&K1&K2&K3&K4&K5).
rewrite E2,E1;unfold w0,u;cbn[set_var set_locals locals dec_clock set_clock];rewrite !FLOOKUP_UPDATE.
do 4(destruct(decide _)as[Bad|];[congruence|]).
rewrite(Ybk key YEG Fk y0 y None Clear Logic.I).
unfold y0;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- rewrite E2,E1;exact G.
- intros q Away;rewrite E2,E1;exact(Foot q Away).
Qed.
Theorem message_sizes(v x:S)c a ev sp fp:
mapped v ->FLOOKUP(globals v)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals v)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals v)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
w2n fp<=w2n sp ->w2n sp<=w2n ev ->YH ev ->
lreach message_site v c x ->YN c(strlit "start_child")a ->
forall g0 n0,Ya v(strlit "gas")g0 ->Ya v(strlit "in_size")n0 ->
exists m,Ya x(strlit "cm")m/\Yj x m 40=panSem.Word g0/\Yj x m 96=panSem.Word n0.
Proof.
intros M E Sp Fp Ord Side Fr L Here g0 n0 G0 N0.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
pose proof(Yac _ _ _ _ L)as Visit.
unfold Qs3.child_msg_site,Ybn in L;rewrite Yaox in L.
destruct(YgU _ _ _ _ _ _ _ _ L)as[(-> &_)|(b&ls&rt&val&t&Entry&Body&Shape&Ty&Tail)].
{ cbn in Here;destruct Here as[E0 _];discriminate E0. }
pose proof Entry as(vs&Args&Fn&_);rewrite(proj1 M)in Fn.
destruct(YJa(dec_clock v)vs b ls rt Fn)as(-> &gas&bank&Typed).
set(en:=set_locals ls(dec_clock v))in*.
destruct(YP7 en t fp sp val(proj1 M)Sp Fp Ord Body)as(m& -> &Low&High&Globals).
unfold launch_tail in Tail.
destruct(YeD _ _ _ _ _ Tail)as[(-> &_)|[In|(z&_&In)]].
{ contradiction Here. }
2:{ exfalso;refine(YgA(strlit "start_child")_ _ _ _ _ In Here _);reflexivity. }
destruct(plain_call(Some(None,None)) (strlit "start_child")_ _ _ _ Logic.I In)as(-> & ->).
exists m;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
pose proof(YhAW v vs ls rt g0 G0 Args Fn)as G1.
pose proof(YlCA v vs ls rt n0 N0 Args Fn)as N1.
pose proof(proj1(proj2 Typed))as Value;unfold Ya in G1,Value;fold en in G1;rewrite G1 in Value;injection Value as<-.
destruct(YhAV en t fp sp g0 bank(ValWord m)(proj1 M)Sp Fp Ord Typed Body)as(m1& [= <-] &C40&_).
pose proof Typed as(_&_&_&_&tr&st&ds&Tr&_).
destruct(Yaou en t fp sp g0 bank n0 tr(ValWord m)(proj1 M)Sp Fp Ord Typed N1 Tr Body)as(m2& [= <-] &C96&_).
exact(conj C40 C96).
Qed.
Lemma start_one_pairs(e:S):code e=Yi ->Ya e(strlit "kind")(n2w 1) ->
(reached child_body e YfE(Yju e) ->pairs_ok YfE(Yju e)) ->pairs_ok child_body e.
Proof.
intros C K All.
refine(pairs_lexical[strlit "frame_start"]child_body e C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
assert(St:start_calls c=true).
{ refine(Yw4 _ _ _ _ Here _);unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f;vm_compute;reflexivity. }
destruct(start_walk e x c L St)as[(In&_)|(z&Run&_&Rz&In)].
{ contradiction(prelude_no_call e x c f args K In Here). }
rewrite(proj1(Yap2 e K))in Run;injection Run as<-.
pose proof(YbK _ _ _ _ _ _ _ _ _(Yac _ _ _ _ In)Here En)as Rb.
intros d Rd;exact(All Rz d(Yn _ _ _ _ _ _ Rb Rd)).
Qed.
Theorem generic_pairs(g:S)ev rec sp size gas:mapped g ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->
Ybh g ->Y8 g ->YH ev ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->
Ya g(strlit "gas")gas ->Ya g(strlit "in_size")size ->
(forall z m,reached Ybn g YfE z ->generic_open g z m ev rec ->Yj z m 40=panSem.Word gas ->Yj z m 96=panSem.Word size ->pairs_ok YfE z) ->
pairs_ok Ybn g.
Proof.
intros M Ev Cur Em Ar Fr Sp Side Gas Size All.
pose proof Em as(empty&Empty).
pose proof Ar as(hp&fp&sp0& (Hp&Fp&Sp0) &Ord).
rewrite Sp in Sp0;injection Sp0 as<-.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
pose proof(proj1 Fr)as Floor.
refine(pairs_lexical[strlit "start_child"]Ybn g(proj1 M)ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(generic_walk g x c args ev empty(proj1 M)Ev Empty L Here)as(v&Rv&Lv&Slots&Gv&Foot).
pose proof(path_mapped _ _ _ _ M Rv)as Mv.
 
destruct(generic_slots g x c args ev empty(proj1 M)Ev Empty L Here)as(v2&Rv2&Lv2&Slots2&Gv2&_).
destruct(message_sizes v2 x c args ev sp fp(path_mapped _ _ _ _ M Rv2)ltac:(rewrite Gv2;exact Ev)ltac:(rewrite Gv2;exact Sp)ltac:(rewrite Gv2;exact Fp)ltac:(exact(proj1(proj2(proj2(proj2 Ord)))))Side Fr Lv2 Here gas size
ltac:(unfold Ya;rewrite Slots2 by(left;reflexivity);exact Gas)ltac:(unfold Ya;rewrite Slots2 by(right;left;reflexivity);exact Size))as(m' &Cm' &C40&C96).
pose proof Ord as(_&Fl&Lo&Hi&_).
destruct(message_walk v x c args ev sp fp Mv ltac:(rewrite Gv;exact Ev)ltac:(rewrite Gv;exact Sp)ltac:(rewrite Gv;exact Fp)Hi Side Fr Lv Here)
as(m&Rx&_&Ea&Cm&Low&High&Gx&Addr&Quiet& (Dm0&Dm) &Keep).
unfold Ya in Cm',Cm;rewrite Cm in Cm';injection Cm' as<-.
pose proof(path_mapped _ _ _ _ Mv Rx)as Mx.
destruct(child_binding_call x args b ls rt m Mx Cm Ea En)as(-> &Ce&Ke&Se).
set(e:=set_locals ls(dec_clock x))in*.
pose proof(Yn _ _ _ _ _ _ Rv(YbK _ _ _ _ _ _ _ _ _ Rx Here En))as Re.
apply start_one_pairs;[exact(proj1 Mx)|exact Ke|intro Rz].
refine(All _ m(Yn _ _ _ _ _ _ Re Rz)_ C40 C96).
assert(Loc:forall key,key<>strlit "csnap" ->FLOOKUP(locals(Yju e))key=FLOOKUP(locals e)key).
{ intros key Ne;unfold Yju;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[congruence|reflexivity]. }
assert(Glob:globals(Yju e)=globals g|+ (strlit "scratch_ptr",ValWord m))by(change(globals x=globals g|+ (strlit "scratch_ptr",ValWord m));rewrite Gx,Gv;reflexivity).
assert(Gother:forall key,key<>strlit "scratch_ptr" ->FLOOKUP(globals(Yju e))key=FLOOKUP(globals g)key).
{ intros key Ne;rewrite Glob,FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[congruence|reflexivity]. }
split;[exact Mx|].
split;[unfold Ya;rewrite Loc by discriminate;exact Ce|].
split;[unfold Ya;rewrite Loc by discriminate;exact Ke|].
split.
{ intros key I;destruct(classic(key=strlit "csnap"))as[->|Ne].
- exists(n2w 0);unfold Ya,Yju;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- destruct I as[<-|I];[congruence|destruct(Se key I)as(w&W);exists w;unfold Ya;rewrite(Loc key Ne);exact W]. }
split;[rewrite Gother by discriminate;exact Ev|].
split;[rewrite Gother by discriminate;exact Cur|].
split.
{ exists hp,fp,m;split.
- split;[rewrite Gother by discriminate;exact Hp|split;[rewrite Gother by discriminate;exact Fp|rewrite Glob,FLOOKUP_UPDATE;reflexivity]].
- destruct Ord as(B1&B2&B3&B4&B5&H&F&_).
assert(Align:aligned 3 m=true).
{ apply YLF;rewrite<-(proj2 Mx);exact Dm0. }
unfold YbI;repeat split;assumption||lia. }
split;[exists empty;rewrite Gother by discriminate;exact Empty|].
split;[rewrite Glob,FLOOKUP_UPDATE;reflexivity|].
split;[change(dimword 64)with 18446744073709551616;lia|split;[lia|]].
split;[exact Dm|].
split.
{ intro Q;exact(Quiet(YdF0 g v Q(fun k I=>Slots k(or_intror(or_intror I))))). }
split.
{ intros a0 b0 A B;apply Addr;unfold Ya;rewrite Slots by(unfold YgNN;cbn;auto);assumption. }
split;[exact Gother|].
intros q Small;change(memory x q=memory g q);rewrite Keep by(left;lia);apply Foot.
intros off I E;apply(f_equal w2n)in E;rewrite Yq in E by(change(dimword 64)with 18446744073709551616;cbn in I;intuition lia);lia.
Qed.
Section Pins.
Context(cacheTag:Ygu).
Theorem generic_paid_pairs ws kb X input ctxt s0 k lower(g:S)ev rec sp bs pl rows n bo arr tx log buf msg fence first sender recipient size gas:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start Ybn g ->late_run lower Ybn g ->
Ya9 start ws ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->
Ybh g ->Y8 g ->YH ev ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->
Ydp cacheTag g bs pl rows n bo arr tx log buf msg fence first ws kb X ->
Ybu g bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals g)(strlit "journal")=Some(ValWord log) ->
Ya g(strlit "caller")sender ->Ya g(strlit "to")recipient ->
Ycv bs tx msg fence first g sender ->Ycv bs tx msg fence first g recipient ->
Ya g(strlit "gas")gas ->Ya g(strlit "in_size")size ->w2n size<=2^32 ->w2n gas<=30002500 ->
pairs_ok Ybn g.
Proof.
intros D start builder U P Site Late Work Before After Ev Cur Em Ar Fr Sp Side Bundle Tbl Journal Caller To Sender Recipient Gas Size Fit Cap.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Site)as M.
refine(generic_pairs g ev rec sp size gas M Ev Cur Em Ar Fr Sp Side Gas Size _).
intros z m R(Mz&Cm&Kd&Sc&Ez&Cz&Az&Emz&Pz&Room&Low&Dm&_&Addr&Gother&Keep)C40 C96.
assert(Dz:memaddrs z=memaddrs g)by exact(YbD _ _ _ _ R).
assert(Bz:be z=be g)by exact(reached_byte_order _ _ _ _ R).
destruct(low_frame cacheTag g z bs pl rows n bo arr tx log buf msg fence first ws kb X Dz Bz Gother Keep Before After Tbl Bundle)as(Tz&Bdz&Pass).
destruct(Addr sender recipient Caller To)as(Cs&Cr).
exact(open_site_pairs cacheTag ws kb X input ctxt s0 k lower z m(n2w 1)ev rec bs pl rows n bo arr tx log buf msg fence first sender recipient size gas
D U P(Yn _ _ _ _ _ _ Site R)(late_reached _ _ _ _ _ Late R)Work Before After Cm Kd Sc Ez Cz Az Emz Fr Pz Room Low Bdz Tz
ltac:(rewrite Gother by discriminate;exact Journal)Cs Cr
(YgK g z _ _ _ _ _ sender Pass Sender)(YgK g z _ _ _ _ _ recipient Pass Recipient)C96 C40 Fit Cap).
Qed.
End Pins.
End Qdaq.

Module Qdar.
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
Import alignment.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import Parameters SourceSemantics.
Import HostMemory.

Import Qxg QNP Qb8 QPN QOO QmS Qbi QiE QcXt QdTV.

Import Qmw QCx Q0T QSF Qa6.

Import QOu Qux Q5h QPx QxQ Qh7 QbU Qbh Qf5 QjE Qcu Qbw QcXo QDv Qvu Qi8 Qkl Qad Qae QdZ QC2 Q2y QOr QaD QlW Qch Qsk QzX QjP Qka QkQ Qqa Qkd Qau QCd QaN QfW QcRP QRT QnE QcV3 QQ2 QaA QUv Qbbf QcLh QcLf QcLg Qnk QgL QcRI QcRA QcV5 QcV6 QRU QkE.

Import QcXb QbJ QYG Qya QeE QEF QcMh Qsz QbT Qe8 QcRN QcV8 QcOa QhT Qas QcXc QdT0 QdSz QdSv QdSw QdSt QdSo QdSy QdSx QyK QcOK Q8J QcLQ Qk6 Qbr QcV7 QcOL QcOO QcOb QcNR QcMY QBY QdT1 QdT2 QZ1 Qhh QBd QH6 QNC QY QU QcMT QVy QDW QaU QgF QQ1 Qbq Qsu Quo Qrk Qcg Qcd QcOg QcR5 QcXd Q7G QcXg Qni QcQx QuE Qe7 QpV Qto QfY Qkv Qfb Qb3 Qan QnZ Qbe Qap QaF QaC QbB Qa4 QaL Qab QjZ QqG Qag QvG QoY Qxh Qwq Qwp Qv4 Qwv QBi Qjf Qiv Qe4 QlZ Qaa Qpu QjT Qj1 QkC Qmh QT QaI Qzx Qwi Qct Qgd QeI.

Import QdX QBH QzY Qid Quq QfJ Qef Qb6 Qar Qet QcA QaJ QaX Qb4 QbY QbM Qaj QQ QbP Qkz Qai QJ Qac Qfy QAL QwE Qie Qia QhH Qs6 QxL QeN Qmc QaR QN QG Qd8 QnI QtX Qav Qee Qaf Qao QKx QC1 Qdr QlF QaW Qly Qus QpW QcOH Qkb Qke QyR QC7 Q6A Qaz Quf Qax Qa2 QcR QdSW QdSZ QdSh QdT4 Qo6 QXb Q21 QjF Qlk QbF QdT3 QdTC QdTZ QdTa QdF Q4c QmR Q7r QM1 QJd QD5 QjV Qjh Qel Qbg Qwn QyW QyO QEu QU4.
Open Scope N_scope.
Import ListNotations.
Import Q5w QcaL QcaD QbsD Qxg Qff Qgn QId Qdan QdaJ QdZw.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Section TrackCache.
Context(cacheTag:Ygu).
Theorem paid_pairs input ctxt s0 k lower(s u h:S)op ev rec tail root stack l bs pl rows n bo arr tx log buf msg fence first ws kb X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->reached YA s(Yh(Yaz op))h ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(YA,s)=(None,u) ->lower<=clock u ->(op=241 \/op=242) ->Yl h=Yl s ->
Ya9 start ws ->w2n(YE bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
mapped s ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->
let Layout:=fun x=>Ydp cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in
Layout s ->Yad s ev ->Y8 s ->
let builder:=BuilderKeyBuffer buf in
YfY s bs pl rows n bo arr tx log builder msg fence first ->Ybg s ev msg ->
YbT s msg 152 ->YbT s msg 160 ->
YcB bs tx msg fence first s ev ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->YDS s tx ->
Ydy s ev ->spendable s ev<=30000002 ->
(forall g sp sender recipient size gas,
reached QG.entry_call start Ybn g ->(forall r t,evaluate(Ybn,g)=(r,t) ->lower<=clock t) ->
FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->
Ybh g ->Y8 g ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->
Layout g ->Ybu g bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals g)(strlit "journal")=Some(ValWord log) ->
Ya g(strlit "caller")sender ->Ya g(strlit "to")recipient ->
Ycv bs tx msg fence first g sender ->Ycv bs tx msg fence first g recipient ->
Ya g(strlit "gas")gas ->Ya g(strlit "in_size")size ->w2n size<=2^32 ->w2n gas<=30002500 ->
pairs_ok Ybn g) ->
pairs_ok(Yh(Yaz op))h.
Proof.
intros D start Site Hit U P Body Low Op Eq Work KeyGap Before After Ms N Inv Layout Seed Buf Arena builder Lay Links W1 W2 Targ Journal Lk Al Cap Leaf.
pose proof(proj1 Inv)as Ex.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
pose proof(f_equal(@Yy HostMemory.HostMemory)Eq:Yy h=Yy s)as MG.
pose proof(YUT cacheTag s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Seed)as RM.
set(f0:=Yaz op)in*.
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)
by(unfold f0;destruct Op as[->| ->];[left|right];reflexivity).
refine(pairs_lexical[strlit "generic_call"](Yh f0)h(proj1 Mh)_ _).
{ destruct Kind as[->| ->];vm_compute;reflexivity. }
intros f c caller args b ls rt Nm L Here Enter.
unfold named in Nm;cbn[existsb]in Nm;apply orb_true_iff in Nm as[Nm|Nm];[|discriminate Nm];apply bool_decide_spec in Nm;subst f.
destruct(paid_inputs op start s h ev rec c caller args b ls rt Op(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D))(Yn _ _ _ _ _ _ Site Hit)Eq Fr Gap Ex Buf Arena Al Cap
(Yifa input ctxt s0 k lower s u h op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Hit Body Low Op Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ)
(fun o node a0 Here0=>YiYg o input ctxt s0 k lower s u h op ev rec bs pl rows n bo arr tx log builder msg fence first node(strlit "get_account")a0
D U P Site Hit Body Low Op Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ(or_intror(or_introl eq_refl))ltac:(discriminate 1)Here0)
L Here Enter)as(size&gas&Gas&Size&Fit&Few).
destruct(paid_site op h c caller args b ls rt Op Mh L Here Enter)as(-> &tgt&v&pre&Path&Prefix&Data&Same0&Args).
set(en:=set_locals ls(dec_clock caller))in*.
assert(Reach:reached(Yh f0)h Ybn en)by exact(YbK _ _ _ _ _ _ _ _ _(Yac _ _ _ _ L)Here Enter).
pose proof(Yn _ _ _ _ _ _ Hit Reach)as At.
assert(Pfx:forall h1 pre1,reached YA s(Yh f0)h1 ->Yl h1=Yl s ->evaluate(before_mark YbX(Yh f0),h1)=(None,pre1) ->
rjbL h1 ev rec pre1/\Layout pre1/\Ybu pre1 bs pl rows n bo arr tx log builder msg fence first).
{ intros h1 pre1 Hit1 Eq1 Run1.
pose proof(f_equal(@Yy HostMemory.HostMemory)Eq1:Yy h1=Yy s)as MG1.
assert(Ah:Y8 h1)by(unfold Y8,YaL;rewrite(f_equal snd MG1:globals h1=globals s);exact Arena).
pose proof(prefix_call cacheTag input ctxt s0 k lower s u h1 op ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X
D Site Hit1 U P Body Low Op Eq1 Work KeyGap Before After Ms Fr Gap Ex Seed Buf Arena RM Lay Links W1 W2 Targ)as Wr.
destruct(paid_links_prefix cacheTag h1 ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X f0 pre1 None Kind
(path_mapped _ _ _ _ Ms Hit1)Fr Gap(Yer s h1 ev rec MG1 Ex)Before After
(Yen s h1 ev MG1 Buf)Ah
(pinned_frame cacheTag s h1 bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Eq1 Seed)
Wr(Yl4f s h1 tx Lk MG1(f_equal(@memaddrs 64 _)Eq1)(f_equal(@be 64 _)Eq1))Run1 Logic.I)as(Live&Q&_&_&LkP).
destruct(Yl5A input ctxt s0 k lower s u h1 op ev rec bs pl rows n bo arr tx log builder msg fence first pre1
D U P Site Hit1 Body Low Op(path_mapped _ _ _ _ Ms Hit1)Eq1 Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ Journal Run1)as(_&Ix1&_).
exact(conj Live(conj Q(Yl4i cacheTag pre1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q Ix1 LkP))). }
destruct(Pfx h pre Hit Eq Prefix)as(Live&Q&_).
assert(Time:lower<=clock pre).
{ destruct(evaluate(tgt,v))as[flag last]eqn:E.
pose proof(Ya6 _ _ _ _ _ _ _ _(Yn _ _ _ _ _ _ Hit(cut_path_reaches _ _ _ _ _ Path))Body E)as T.
pose proof(evaluate_clock _ _ _ _ E)as Final.
destruct(YAY _ _ _ _ _ Path)as(w&RunW&Lw).
rewrite Prefix in RunW;injection RunW as<-;lia. }
destruct(Yl5B input ctxt s0 k lower s u op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Op Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ Journal
(fun h1 Hit1 Eq1 pre1 Run1 _=>ex_intro _ bs(ex_intro _ pl(ex_intro _ rows(ex_intro _ n(ex_intro _ bo(ex_intro _ arr(ex_intro _ tx(ex_intro _ log
(ex_intro _ builder(ex_intro _ msg(ex_intro _ fence(ex_intro _ first(proj2(proj2(Pfx h1 pre1 Hit1 Eq1 Run1)))))))))))))))
h Hit Eq pre Prefix Time)as(Tables&Log&Key).
pose proof(eq_trans Same0(eq_sym Data):Yy en=Yy pre)as Same.

assert(Ev:YF h ev)by(unfold YF;rewrite(f_equal(@globals _ _)Eq:globals h=globals s);exact(proj1(proj1 Ex))).
destruct(YXM h pre v en ev f0 tgt bs tx msg fence first Kind Mh Fr Ev Path Data Args Key)
as(sender&recipient&From&Toward&Sender&Recipient).
destruct(evaluate_invariants _ _ _ _ Prefix)as(D0&_&B&_).
assert(Dom:memaddrs en=memaddrs pre)by(rewrite D0;exact(YbD _ _ _ _ Reach)).
assert(Byte:be en=be pre)by(rewrite B;exact(reached_byte_order _ _ _ _ Reach)).
assert(Pass:forall addr,Ycv bs tx msg fence first pre addr ->Ycv bs tx msg fence first en addr).
{ intros addr[K|K];[now left|right].
refine(Yb9 pre en bs tx msg fence first addr _ K).
intros owns R.
refine(YiS pre en bs tx msg fence first owns R _ _ _ _).
- exact Dom.
- exact Byte.
- intros key _;now rewrite(f_equal snd Same:globals en=globals pre).
- intros q _;now rewrite(f_equal fst Same:memory en=memory pre). }
pose proof Live as((Exp&_) &_&Ga).
pose proof(Yer pre en ev rec Same Exp)as St.
pose proof St as((Aev&Cur&Em&Pl) &_).
destruct Pl as(b0&sp0&cap&fp&top&_&_&_&_&_&_&_&Sp&_&_&_&Top).
refine(Leaf en top sender recipient size gas(Yn _ _ _ _ _ _ Site At)_ Aev Cur Em _ Sp Top _
(Yel pre en _ _ _ _ _ _ _ _ _ _ _ _ Same Dom Byte Tables)_ From Toward(Pass _ Sender)(Pass _ Recipient)Gas Size Fit Few).
- intros r z Rn;exact(N.le_trans _ _ _ Low(Ya6 _ _ _ _ _ _ _ _ At Body Rn)).
- unfold Y8,YaL;rewrite(f_equal snd Same:globals en=globals pre);exact Ga.
- refine(Yyp cacheTag pre en bs pl rows n bo arr tx log buf msg fence first ws kb X Before After _ Q).
refine(conj(f_equal snd Same)(conj Dom(conj Byte _)));intros;now rewrite(f_equal fst Same:memory en=memory pre).
- now rewrite(f_equal snd Same:globals en=globals pre).
Qed.
End TrackCache.
End Qdar.

Module Qdas.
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
Import SourceSemantics.
Import ffi.
Import Base.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import pan_commonProps.


Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QuE Qdr QpV Qto Qef Qb6 Qkv Qfb Qb3 Qet QnZ Qap QbY QbM QbP QjZ Qkz QqG Qfy QvG QoY Qxh Qwq Qwp Qv4 Qwv QBi QlZ QhH QnI Qpu QjT Qmh.


Import Qzx Qwi.

Import Qgd QeI QdF QdX Qlk QjF Qo6 QBH Qv8 QlD QrG QfT Qm7 Qia QrH.
Import BBCopy QaM.
Import Qaa Qac Qe7 Qvd Qr3 QuN QrT Qfn QaA QeC QfY QiF Qdg Qar Qb8 QhB Qd1 QU QdC Qh0 Qan QaJ QaX Qbe QaF QoH Qa4 QQ QaL Qcm Qai Qcu Qer Qew QdK QJ Qag QtQ QuG Qra Qov Qmq Qp7 Qjf Qiv Qso Qlg QqW QuQ Qu8 Qtx Qj1 QkC QkK QcJ Qcf Qcy QaR QN QhQ QG Qba Qaz Qct QtO Qe4 Qsv QfA Qq6 QdD Qie QrS Qlq QuV QrB Qae Qaj QjL Qga Qhl QbB Qab QT QaI Qrz QqX Qvj QuK Qvi QpS QuH QrU QaC Qr9 Qvm QcO Qkt QkO.




Import Qae Qap QiP QfN Qu6 Qma Qj6 Qji.


Import Qa2 QgC QeC Qa0 Qeg Qcx Qd1 QaD QkG QbH QaY QkB QbC Qk8 Qix Qnm QlQ Qh0 Qct QmT Qpk QmO QcJ Qkq Qqc QuU QdD Qwu Qwx Qq9 Qy1 QyT QoM QlB Qpj Qw6 QyF QAj QwA Qlg Qv0 Qlq QsR QkO QuI Quv Qur Qut QxM QaM Qaz Qrf Qtq QsA Qtg QaC Qtp Qtu QsY Qsf Qtk QoP Qtj.

Import Qtt.

Import QU.



Import Qbm.

Import Qbe Qnt Qcz QcO QlT Qo3 Qlc QkM Qi7 QiR Qnz Qlx QdL QgF Qcg QdB Qng QpA Qad Qme Qrn Qbj QoC Qpz Qan QrK Qi4 QiF QfY Qba Qqj Qfv Qse Qcu Qok QbB Qc4 Qa4 Qak Qi5 Qju Qne QcL Qcd QcE Qbk Qa9 QaB Qmz QcQ Qdm QaT Qkv QfV Qtd QjL Qga.

Import QrL QY QT Qah QbZ Qda Qci QdO Qd9 Qd3 Qce Qjt QZ QlN QjU QaF QmU QqQ Qiy QoB Qq5 QbI QaU QbT QaL Qns Qdk Qk1 Qab QaE Qbn QgI Qpo Qer Qj4 QdG QpQ Qew QqT Qeh Qj3 Qaf QdK Ql9 Qiu Qb7 QmD Qcy Qaa Qat QkT Qp3 QlL Qgy Qjy Qq0 Qam Qay QjH Qe7 Qk0 Qjj QtI Qdg Qau Qb3 Qs2 Qua QjM QvK Qu7 QpI Qil Qjk Quk Qvh Qvc QtU QvM QvO QvR Qrt.
Import QrQ Qe4 QtJ QoF QnX QhA QoI BBPc QrY BBJump BBSwap Qr8 Qsa Qsb Qrv Qqk BBCopy QqV QfA Qff Qcf Qh9 QkA QvY QvZ.
Import Qxc Qzp Qv5 Qwa Qv1 Qm8 QkR Qny Qt5 Qnp Qn2 Qhl Qyt Qcn Qmh QwU Qik Qln QnW Qax QcR Qo6 QeM QeO Qfm QiJ Qij Qde Qh3 Qdh QpG Qcm QAc Qzy QBq QAl QAg QBm Qyv QjF Qlk QzY Qdr Qid QfJ Qef Qb6 Qar Qet QcA QaJ QaX Qb4 QbY QbM Qaj QQ QbP Qkz Qai QJ Qac Qfy QAL QwE Qie Qia QhH Qs6 QxL QeN Qmc QaR QN QG Qd8 QnI QtX Qav QmR Qas QyB Qee QlF Qly Qus QdX QdH Qk6 QaV Qzq QyO Qf5 Quq Qb8 QiE QbF QdF QEu QId QD7.
Open Scope N_scope.
Import Qff Qgn QZx Qdan Qdaq Qdar QdZw.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem paid_round_pairs op input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
YqU start x bs pl rows n bo arr tx log buf msg fence first floor ->
(forall ev rec tail,YaK x ev rec tail ->YkZ bs tx msg fence first x ev) ->
reached QG.entry_call start YA s ->Yl s=Yl x ->
late_run lower YA s ->fst(evaluate(YA,s))=None ->
(forall ev,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Ydy s ev/\spendable s ev<=30000002) ->(op=241 \/op=242) ->
reached YA s(Yh(Yaz op))h ->Yl h=Yl s ->pairs_ok(Yh(Yaz op))h.
Proof.
intros D start U Prior(Geo&Bank&Keys& (Full&Stack&Owned&Order) &Journal0&Store)Target Site Begin Late Done Meter Op Hit Eq.
pose proof Bank as(ev&rec&tail&root&stack&Exec&Nest&Spill&_&_&Bf&_).
pose proof Journal0 as(Runtime0&_&Before&After& (e&rr&aa&ak&_&_&_&L0) &Core0&Links0&Names0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
assert(Eg:globals s=globals x)by exact(f_equal(@globals 64 _)Begin).
assert(Em:memory s=memory x)by exact(f_equal(@memory 64 _)Begin).
pose proof L0 as(Start0&Runtime1& (hq&Rows0) &Child0).
pose proof(proj1 Exec)as(Ev&Cur&_).
assert(e=ev)as ->by(pose proof(proj1 Start0)as E0;unfold YF in E0,Ev;rewrite E0 in Ev;now injection Ev).
assert(rr=rec)as ->by(pose proof(proj1(proj2 Start0))as E0;rewrite E0 in Cur;now injection Cur).
assert(Chain:YaK x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(Yhg x s root stack ev rec tail l Nest(f_equal(@Yy _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:Yad s ev)by(change(Yad(Yl s)ev);rewrite Begin;exact Bf).
pose proof(Yh2 bs pl rows n bo arr tx log buf msg fence first x s _ Begin(Store ev rec tail Chain))as Old.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YfT bs tx msg fence first x s ev Begin(Target ev rec tail Chain))as Ta.
pose proof(Yia start x bs tx msg fence first Full Stack Owned)as(AllRes&Logs).
pose proof(Yko x s bs tx msg fence first _ Em Eg(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.
 
assert(Runtime:Yam s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(YpJ s bs pl rows n bo arr tx log buf msg fence first _ Old). }
assert(Core:YoK s)by exact(Yqz x s Begin Core0).
assert(Links:Yaw s)by exact(Yce x s Begin Links0).
pose proof Runtime as(hp&old&fresh&warm&Ptr&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(Yk5 input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D Site(Yh7 s _ _ _ _ _ _ _ _ _ _ _ _ Runtime Core))as Layout.
assert(Ca:YaK s ev rec tail).
{ unfold YaK;rewrite Eg;exact(conj Ev(conj Cur(Yip x s ev rec _ Em Spill))). }
assert(Reads:YbW s bs tx).
{ destruct Core as(b1&t1&B1&T1&_&Rd);rewrite Bs in B1;injection B1 as<-;rewrite Ts in T1;injection T1 as<-;exact Rd. }
destruct(Links bs tx Bs Ts)as(Tf&Tl&_).
assert(Indexed:Ybu s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(conj Runtime(conj Reads(conj Tf Tl))).
assert(Jn:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite Eg;exact(proj1 Names0)).
assert(Ls:YgT s ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak).
{ exact(Yil x s ev rec _ _ _ _ _ _ _ _ _ _ _ _ _ _ Begin L0). }
 
destruct(Yjt input ctxt s0 k s D Site)as(block&kb&_&_&_&Key&_).
destruct(YmF input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)
as(_&ws&prior&_&Work&_&_&_&Cache&_).
assert(OwnerS:exists own,Y7 s bs tx msg fence first own/\
forall p r,List.In(p,r)(cons(ev,rec)tail) ->forall b len,YcI s p b len ->own b len/\w2n msg+176<=w2n b).
{ destruct Owned as(regions&Owner&All).
exists regions;split;[exact(Ya1 x s bs tx msg fence first Begin regions Owner)|].
intros p r I b len Item.
change(YcI(Yl s)p b len)in Item;rewrite Begin in Item.
exact(conj(All ev rec tail Chain p r I b len Item)(Stack ev rec tail Chain p r I b len Item)). }
destruct(YIT s bs pl rows n bo arr tx log buf msg fence first _ ws prior kb Old OwnerS Res ltac:(lia)Cache)
as(Reg0&item&address&inner&Place&Gaps&Loc&High&Rows&Sep).
destruct(evaluate(YA,s))as[ow u]eqn:Run;cbn[fst]in Done;subst ow.
destruct(Meter ev(eq_trans(f_equal(fun m=>FLOOKUP m(strlit "ev"))Eg)Ev))as(Al&Cap).
pose proof(Late _ _ Run)as Low.
pose proof(evaluate_clock _ _ _ _ Run)as Less.
assert(Base:base_addr start=n2w sourceBase)by(unfold start;cbn[base_addr set_clock];rewrite(Yae _ _ _ D);reflexivity).
pose proof(YyG start s lower M Base U Prior Site ltac:(lia))as Arena.
pose proof Runtime as(_&_&_&_&_&_&_&Fit0&_).
pose proof(Yy4 input ctxt s0 k s bs tx log D M Site Bs Ts Jn Fit0)as KeyGap.
pose proof Ls as(_&_&Child&Wl).
pose proof(Ybp s ev 168)as C1;pose proof(Ybp s msg 152)as C2.
destruct(Child)as(floor0&Access).
destruct(YCf s floor0 ev aa ak msg Access Wl)as(W1&W2).
refine(paid_pairs(item,(0,address))input ctxt s0 k lower s u h op ev rec tail root stack l bs pl rows n bo arr tx log buf msg fence first ws kb(YnQ s((ev,rec)::tail))
D Site Hit U Prior Run Low Op Eq Work KeyGap Before After(path_mapped _ _ _ _ M Site)Nest X _ Buf Arena Layout Wl W1 W2 Ta Jn
(Yl4g s _ _ _ _ _ _ _ _ _ _ _ _ Indexed)Al Cap _).
2:{ intros g sp sender recipient size gas Rg Tg Ge Gc Gm Ga Gs Gt Gp Gi Gj Gf Gto K1 K2 Y1 Y2 Y3 Y4.
exact(generic_paid_pairs(item,(0,address))ws kb(YnQ s((ev,rec)::tail))input ctxt s0 k lower g ev rec sp bs pl rows n bo arr tx log buf msg fence first sender recipient size gas
D U Prior Rg Tg Work Before After Ge Gc Gm Ga(proj1(proj1(YaM _ _ _ Nest)))Gs Gt Gp Gi Gj Gf Gto K1 K2 Y1 Y2 Y3 Y4). }
split;[exact Reg0|].
exists item,address,inner.
refine(conj Place(conj Gaps(conj Loc(conj High(conj _(conj Sep(conj eq_refl eq_refl))))))).
unfold Yse;cbn[fst snd];rewrite N.max_0_r;exact Rows.
Qed.
End Qdas.

Module Qdat.
Import byte.
Import QjA QOL QOk Qiz Qag QoY QMb QDo QuE QvG QLy QhT QaV QpP QdP Qax Qbq Qbg QEh QeC QDX QPG QKq QgZ Qau QaT Qa9 QxE Qca Qbk QaU Qa8 Qc8 QdW QdG QzM Qs5 QN8 QaR Qaq Qaz Qby QmR Qk6 Qas QmE QOE QGf QPw QNc QMc QcA QcZ QiU Qgp QoQ QiT Qkg Qxm QjU QxW QQP Qbp Qux Qdr QOM QPq QON QQ0 QI0 Qtz Qar Qda Qjt QbF QaC QbI QAU Qcd QPv QC1 QRz Qni QRA QRB QRw QRC QhH QaW Quf QNa QOo Qbo QRO QRj Qah Qci QcR QxJ QJk Qaf Qmi Qa3 Qmp Qao QaK QaG Qa2 Qqy Qvu QB2 QFa Qav QyW QSm QjF Qlk Q2q Qqa Qk4 QO1 Q2R.
Import Qs3 QaN QcI MessageFields Qaw Qbn Qa7 QeJ Qa6 Qat QaE QpC Qgl.
Import Qak Qa1.
Import asm.
Import Classical.
Import HostMemory.
Import QME Qhh Qya QQQ QBd QRy QPc QN7 QBY Qef Qb6 QeE QY Qke QQG QIG QEF QQA QSh QyR Qb3 Qan QaJ Qbh QaF Qaj Qu4 Qm5 Qkb QbT Qab QA1 Qai QJ Qac QC7 Qaa QmS QkE QdF QG Qad Qbi Qae.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panProps.
Import Ast.
Import QT QN QU QaD QbL QTP Qvk QTX QUe QTY QTZ.
Import Base.
Import words alignment.
Import lemmas.
Import panSem.
Import SourceSemantics Parameters.
Import Qap QQ QZ QRW Qog Ql5 Qkl QaP QkQ Qup QnE QjV Qjh QtD QqM QMT Qq7 QFn QxI QAe Qgu QkY QoA QPp QM6 QoU Qj3 QHM.

Import QtD QqM QMT Qq7 QFn QxI QAe Qgu QkY QoA QPp QM6 QoU Qj3 Q37 QdVx Qdaq QdVm Qbsb Qbsa Qa59 QHM QD7 Qdan Qdao Qdap QdZw.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Theorem quiet_prologue_pairs(en:S)ev msg n gas:code en=Yi ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->
memaddrs en(ev+n2w 112)%w ->Yj en ev 112=panSem.Word msg ->memaddrs en(msg+n2w 136)%w ->Yiw en msg ->
Yj en msg 96=panSem.Word n ->Yj en ev 64=panSem.Word gas ->w2n n<=2^32 ->w2n gas<=30002500 ->pairs_ok prologue en.
Proof.
intros C Ev D Cell Dm Quiet N G Fit Cap.
refine(prologue_pairs en ev msg n gas C Ev Cell N G Fit Cap _).
intros a _ site f caller args b ls rt o t Name At Here _ _ _;exfalso;destruct Name as[->| ->].
- exact(Yhsu en caller site args ev msg C Ev D Cell Dm Quiet At Here).
- exact(YlCc en caller site args ev msg C Ev D Cell Dm Quiet At Here).
Qed.
Theorem open_quiet_pairs(z:S)m kd ev rec size gas:mapped z ->Ya z(strlit "cm")m ->Ya z(strlit "kind")kd ->YiP z(strlit "csnap"::YfD) ->
FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->
Y8 z ->Ybh z ->YH ev ->FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->w2n m<=w2n ev ->
memaddrs z(m+n2w 136)%w ->Yiw z m ->
Yj z m 96=panSem.Word size ->Yj z m 40=panSem.Word gas ->w2n size<=2^32 ->w2n gas<=30002500 ->pairs_ok YfE z.
Proof.
intros M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Before Dm(flag&Flag&Q)Size Gas Fit Cap.
refine(open_pairs z m kd ev rec M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Before _).
intros p child R(Mp&Act&Fc&Link&Upper&_) (entry&cr&_&_&_&_&_&_&_&_&G64).
assert(D:memaddrs p=memaddrs z)by exact(YbD _ _ _ _ R).
assert(Cells:forall i,i<176 ->Yj p m i=Yj z m i).
{ intros i I;unfold Yj;apply Upper;rewrite Yq by lia;lia. }
refine(quiet_prologue_pairs p child m size gas(proj1 Mp)Act _ Link ltac:(rewrite D;exact Dm)_(eq_trans(Cells 96 ltac:(lia))Size)(eq_trans G64 Gas)Fit Cap).
{ exact(Yg1P p child Mp Fc 112 ltac:(lia)ltac:(reflexivity)). }
exists flag;split;[exact(eq_trans(Cells 136 ltac:(lia))Flag)|].
destruct Q as[->|Q];[now left|right].
rewrite D;refine(eq_trans(quad_same _ _ _ _ _ _ _)Q).
intros j J;rewrite<-WORD_ADD_ASSOC,word_add_n2w;apply Upper;rewrite Yq by lia;lia.
Qed.
Theorem generic_quiet_pairs(g:S)ev rec sp size gas:mapped g ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->
Ybh g ->Y8 g ->YH ev ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->Yl7 g ->
Ya g(strlit "gas")gas ->Ya g(strlit "in_size")size ->w2n size<=2^32 ->w2n gas<=30002500 ->pairs_ok Ybn g.
Proof.
intros M Ev Cur Em Ar Fr Sp Side Q Gas Size Fit Cap.
refine(generic_pairs g ev rec sp size gas M Ev Cur Em Ar Fr Sp Side Gas Size _).
intros z m _(Mz&Cm&Kd&Sc&Ez&Cz&Az&Emz&Pz&Room&Low&Dm&Qz&_)C40 C96.
exact(open_quiet_pairs z m(n2w 1)ev rec size gas Mz Cm Kd Sc Ez Cz Az Emz Fr Pz Room Low Dm(Qz Q)C96 C40 Fit Cap).
Qed.
End Qdat.

Module Qdau.
Import byte.
Import QjA QOL QOk Qiz QMb QDo QLy QhT QpP QdP Qbq Qbg QEh QDX QPG QKq QgZ QxE Qca Qa8 Qc8 QdW QzM Qs5 QN8 Qaq Qby QmE QOE QGf QPw QNc QMc QcZ QiU Qgp QoQ QiT Qkg Qxm QxW QQP Qbp QOM QPq QON QQ0 QI0 Qtz QbF QAU QPv QC1 QRz Qni QRA QRB QRw QRC QaW Quf QNa QOo Qbo QRO QRj QxJ QJk Qmi Qa3 Qmp Qao QaK QaG Qqy Qvu QB2.
Import QFa QSm Q2q Qqa Qk4 QO1 Q2R Qs3 QcI MessageFields.
Import Qaw Qa7 QeJ Qa6 QpC Qgl Qa1 QME Qya QQQ QBd QRy QPc QN7 QBY QeE Qke QQG QIG QEF QQA QSh QyR Qu4 Qm5 Qkb QA1 QC7 QbL QTP Qvk QTX QUe QTY QTZ QRW Qog Ql5 QaP QkQ Qup Qjh QtD QqM Qq7 QFn QxI QAe Qgu QkY QoA QPp QM6 QoU Q37 QbK Qiq QQ4 Qdo QfM QJ8 QQH QaN Qbr QbU QfI Qbu Qgs QaZ QuA Qbz QeY QNd QGw QhL QMT QnE Qux Qhh Qxg QNP QM1 Qka Qbh Qf5 Qrk QPN Qwn QDv QOO QmS Qkl Qbi QiE.
Import string.
Import mlstring.
Import panLang.
Import ffi.
Import Base.
Import extra.
Import GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import finite_map alist.
Import panProps.
Import words alignment.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SubmissionModel.
Import pan_commonProps.
Import Classical_Prop.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QuE QpV Qto Qfb QnZ QjZ QqG QvG QoY Qxh Qwq Qwp Qv4 Qwv QBi QlZ Qpu QjT Qzx Qwi Qgd QeI QdF QBH Qv8 QlD QrG QfT Qm7 QrH Qvd Qr3 QuN QrT Qfn QaA Qb8 QhB QdC QoH Qag QtQ QuG Qra Qov Qmq Qp7 Qjf Qiv Qso QqW QuQ Qu8 Qtx Qj1 QkC QkK QhQ QtO Qsv Qq6 QrS QuV QrB QaI Qrz QqX Qvj QuK Qvi QpS QuH QrU Qr9 Qvm Qkt Qae Qap QiP QfN Qu6 Qma Qj6 Qji Qa2 QgC QeC Qa0 Qeg Qcx Qd1 QaD QkG QbH QaY QkB QbC Qk8 Qix Qnm QlQ Qh0 Qct QmT Qpk QmO QcJ Qkq Qqc QuU QdD Qwu Qwx Qq9 Qy1 QyT QoM QlB Qpj Qw6 QyF QAj QwA Qlg Qv0 Qlq QsR QkO QuI Quv Qur Qut QxM QaM Qaz Qrf Qtq QsA Qtg QaC Qtp Qtu QsY Qsf Qtk QoP Qtj Qtt QU Qbm Qbe Qnt Qcz QcO QlT Qo3 Qlc QkM Qi7 QiR Qnz Qlx QdL QgF Qcg QdB Qng QpA Qad Qme Qrn Qbj QoC Qpz Qan QrK Qi4 QiF QfY Qba Qqj Qfv Qse Qcu Qok QbB Qc4 Qa4 Qak Qi5 Qju Qne QcL Qcd QcE Qbk Qa9 QaB Qmz QcQ Qdm QaT Qkv QfV Qtd QjL Qga QrL QY QT Qah QbZ Qda Qci QdO Qd9 Qd3 Qjt QZ QlN QjU QaF QmU QqQ Qiy QoB Qq5 QbI QaU QbT QaL Qns Qdk Qk1 Qab QaE Qbn QgI Qpo Qer Qj4 QdG QpQ Qew QqT Qeh Qj3 Qaf QdK Ql9 Qiu Qb7 QmD Qcy Qaa Qat QkT Qp3 QlL Qgy Qjy Qq0 Qam Qay QjH Qe7 Qk0 Qjj QtI Qdg Qau Qs2 Qua QjM QvK Qu7 QpI Qil Qjk Quk Qvh Qvc QtU QvM QvO QvR Qrt QrQ Qe4 QtJ QoF QnX.
Import QhA QoI BBPc QrY BBJump BBSwap Qr8 Qsa Qsb Qrv Qqk BBCopy QqV QfA Qff Qcf Qh9 QkA.
Import QvY QvZ Qxc Qzp Qv5 Qwa Qv1 Qm8 QkR Qny Qt5 Qnp Qn2 Qhl Qyt Qcn Qmh QwU Qik Qln QnW Qax QcR Qo6 QeM QeO Qfm QiJ Qij Qde Qh3 Qdh QpG Qcm QAc Qzy QBq QAg QBm Qyv QjF Qlk QzY Qdr Qid Quq QfJ Qef Qb6 Qar Qet QcA QaJ QaX Qb4 QbY QbM Qaj QQ QbP Qkz Qai QJ Qac Qfy QAL QwE Qie Qia QhH Qs6 QxL QeN Qmc QaR QN QG Qd8 QnI QtX Qav QmR Qas QyB Qee QlF Qly Qus QdX QdH Qk6 QaV QyO QTH QOr Qk5 QjE Qce QC2 QkE Qb3 QyW QjV QAl Qzq.

Import QHM QD7.
Open Scope N_scope.
Import ListNotations.
Import Q2k Qdan Qdat QdaJ QdZw.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation quiet_body b:=(Yh(Yaz(quiet_op b))).
 
Theorem quiet_round_inputs b input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
YqU start x bs pl rows n bo arr tx log buf msg fence first floor ->
reached QG.entry_call start YA s ->Yl s=Yl x ->
late_run lower YA s ->
reached YA s(quiet_body b)h ->Yl h=Yl s ->
(forall c y args p ls rt,lreach(quiet_body b)h c y ->YN c(strlit "generic_call")args ->QJ.entry_call y(strlit "generic_call")args p ls rt ->bounded_inputs(set_locals ls(dec_clock y))) ->
pairs_ok(quiet_body b)h.
Proof.
intros D start U Prior(_&Bank&_)Site Begin Late Hit Eq Inputs.
pose proof Bank as(ev&rec&tail&root&stack&Exec&Nest&_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Eh:Yl h=Yl x)by(rewrite Eq;exact Begin).
assert(Dh:Yy h=Yy x)by exact(f_equal(@Yy _)Eh).
pose proof(Yer x h ev rec Dh Exec)as Ex.
pose proof(Yn _ _ _ _ _ _ Site Hit)as Rh.
pose proof(path_mapped _ _ _ _ M Rh)as Mh.
destruct(YeV h ev rec Ex)as(sp&Sp&_&Side).
pose proof(proj1(proj1 Ex))as Ev.
pose proof(proj1(proj2(proj1 Ex)))as Cur.
destruct(Yl5F b)as(_&_&_&Ok&Kc).
refine(pairs_lexical[strlit "generic_call"](quiet_body b)h(proj1 Mh)_ _).
{ destruct b;vm_compute;reflexivity. }
intros f c y args p ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(Inputs c y args p ls rt L Here En)as(size0&gas0&Gas0&Size0&Fit0&Few0).
destruct(quiet_site b h y c args L Here)as(Ea&pre&Run&Same).
pose proof(Yac _ _ _ _ L)as Ry.
pose proof(YbK _ _ _ _ _ _ _ _ _ Ry Here En)as Rg.
pose proof(path_mapped _ _ _ _ Mh Ry)as My.
assert(p=Ybn)as ->.
{ rewrite(Qci.entry_body y _ _ _ _ _(proj1 My)En);reflexivity. }
set(g:=set_locals ls(dec_clock y))in*.
pose proof(Yn _ _ _ _ _ _ Rh Rg)as Rsg.
assert(Lg:late_run lower Ybn g)by exact(late_reached _ _ _ _ _ Late(Yn _ _ _ _ _ _ Hit Rg)).
assert(Time:lower<=clock g).
{ destruct(evaluate(Ybn,g))as[o u]eqn:E;exact(N.le_trans _ _ _(Lg _ _ E)(evaluate_clock _ _ _ _ E)). }
pose proof(Yv4 input ctxt s0 k lower g D U Prior Rsg Time)as Ar.
assert(Kind:Yaz(quiet_op b)=guestFn_op_staticcall \/Yaz(quiet_op b)=guestFn_op_delegatecall)by(destruct b;[right|left];reflexivity).
destruct(prefix_room(Yaz(quiet_op b))h pre g ev rec Kind Mh Ev(ex_intro _ sp(conj Sp Side))Run Same Ar)
as(fp&sp1&Eg&_&Sg&_&Sr).
assert(Cg:FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec)).
{ rewrite<-(f_equal snd Same:globals pre=globals g),(Yap _ _(proj2 active_writer_table)(YdK(quiet_body b),h)(proj1 Mh)Kc _ _ Run);exact Cur. }
assert(Q:Yl7 g).
{ pose proof En as(vs&Args&Look&_);rewrite Ea in Args;rewrite(proj1 My)in Look.
destruct(YdFS(quiet_op b)y vs Ybn ls rt ltac:(destruct b;auto)Args Look)as(tr&addr&a0&c0&d&e&size&Tr&Ca&V&_&Z);exists tr,addr,a0,c0,d,e;auto 6. }
refine(generic_quiet_pairs g ev rec sp1 size0 gas0(path_mapped _ _ _ _ Mh Rg)Eg Cg _ Ar Fr Sg ltac:(lia)Q Gas0 Size0 Fit0 Few0).
exact(YeE input ctxt s0 k _ _ g(strlit "evm_empty")D Rsg(or_introl eq_refl)).
Qed.
End Qdau.

Module Qdav.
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
Import SourceSemantics.
Import ffi.
Import Base.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import pan_commonProps.


Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QuE Qdr QpV Qto Qef Qb6 Qkv Qfb Qb3 Qet QnZ Qap QbY QbM QbP QjZ Qkz QqG Qfy QvG QoY Qxh Qwq Qwp Qv4 Qwv QBi QlZ QhH QnI Qpu QjT Qmh.


Import Qzx Qwi.

Import Qgd QeI QdF QdX Qlk QjF Qo6 QBH Qv8 QlD QrG QfT Qm7 Qia QrH.
Import BBCopy QaM.
Import Qaa Qac Qe7 Qvd Qr3 QuN QrT Qfn QaA QeC QfY QiF Qdg Qar Qb8 QhB Qd1 QU QdC Qh0 Qan QaJ QaX Qbe QaF QoH Qa4 QQ QaL Qcm Qai Qcu Qer Qew QdK QJ Qag QtQ QuG Qra Qov Qmq Qp7 Qjf Qiv Qso Qlg QqW QuQ Qu8 Qtx Qj1 QkC QkK QcJ Qcf Qcy QaR QN QhQ QG Qba Qaz Qct QtO Qe4 Qsv QfA Qq6 QdD Qie QrS Qlq QuV QrB Qae Qaj QjL Qga Qhl QbB Qab QT QaI Qrz QqX Qvj QuK Qvi QpS QuH QrU QaC Qr9 Qvm QcO Qkt QkO.




Import Qae Qap QiP QfN Qu6 Qma Qj6 Qji.


Import Qa2 QgC QeC Qa0 Qeg Qcx Qd1 QaD QkG QbH QaY QkB QbC Qk8 Qix Qnm QlQ Qh0 Qct QmT Qpk QmO QcJ Qkq Qqc QuU QdD Qwu Qwx Qq9 Qy1 QyT QoM QlB Qpj Qw6 QyF QAj QwA Qlg Qv0 Qlq QsR QkO QuI Quv Qur Qut QxM QaM Qaz Qrf Qtq QsA Qtg QaC Qtp Qtu QsY Qsf Qtk QoP Qtj.

Import Qtt.

Import QU.



Import Qbm.

Import Qbe Qnt Qcz QcO QlT Qo3 Qlc QkM Qi7 QiR Qnz Qlx QdL QgF Qcg QdB Qng QpA Qad Qme Qrn Qbj QoC Qpz Qan QrK Qi4 QiF QfY Qba Qqj Qfv Qse Qcu Qok QbB Qc4 Qa4 Qak Qi5 Qju Qne QcL Qcd QcE Qbk Qa9 QaB Qmz QcQ Qdm QaT Qkv QfV Qtd QjL Qga.

Import QrL QY QT Qah QbZ Qda Qci QdO Qd9 Qd3 Qce Qjt QZ QlN QjU QaF QmU QqQ Qiy QoB Qq5 QbI QaU QbT QaL Qns Qdk Qk1 Qab QaE Qbn QgI Qpo Qer Qj4 QdG QpQ Qew QqT Qeh Qj3 Qaf QdK Ql9 Qiu Qb7 QmD Qcy Qaa Qat QkT Qp3 QlL Qgy Qjy Qq0 Qam Qay QjH Qe7 Qk0 Qjj QtI Qdg Qau Qb3 Qs2 Qua QjM QvK Qu7 QpI Qil Qjk Quk Qvh Qvc QtU QvM QvO QvR Qrt.
Import QrQ Qe4 QtJ QoF QnX QhA QoI BBPc QrY BBJump BBSwap Qr8 Qsa Qsb Qrv Qqk BBCopy QqV QfA Qff Qcf Qh9 QkA QvY QvZ.
Import Qxc Qzp Qv5 Qwa Qv1 Qm8 QkR Qny Qt5 Qnp Qn2 Qhl Qyt Qcn Qmh QwU Qik Qln QnW Qax QcR Qo6 QeM QeO Qfm QiJ Qij Qde Qh3 Qdh QpG Qcm QAc Qzy QBq QAl QAg QBm Qyv QjF Qlk QzY Qdr Qid QfJ Qef Qb6 Qar Qet QcA QaJ QaX Qb4 QbY QbM Qaj QQ QbP Qkz Qai QJ Qac Qfy QAL QwE Qie Qia QhH Qs6 QxL QeN Qmc QaR QN QG Qd8 QnI QtX Qav QmR Qas QyB Qee QlF Qly Qus QdX QdH Qk6 QaV Qzq QyO Qf5 Quq Qb8 QiE QbF QdF QEu QId QD7.
Open Scope N_scope.
Import Qff Qgn QZx Qdan Qdaq Qdar QaJ QcaA Q2k QdaJ Qdau QdZw.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem quiet_round_pairs b input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
YqU start x bs pl rows n bo arr tx log buf msg fence first floor ->
(forall ev rec tail,YaK x ev rec tail ->YkZ bs tx msg fence first x ev) ->
reached QG.entry_call start YA s ->Yl s=Yl x ->
late_run lower YA s ->fst(evaluate(YA,s))=None ->
(forall ev,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Ydy s ev/\spendable s ev<=30000002) ->eval s Yaq=Some(ValWord(n2w(quiet_op b))) ->
reached YA s(Yh(Yaz(quiet_op b)))h ->Yl h=Yl s ->pairs_ok(Yh(Yaz(quiet_op b)))h.
Proof.
intros D start U Prior Open;pose proof Open as(Geo&Bank&Keys& (Full&Stack&Owned&Order) &Journal0&Store);intros Target Site Begin Late Done Meter Fetch Hit Eq.
pose proof Bank as(ev&rec&tail&root&stack&Exec&Nest&Spill&_&_&Bf&_).
pose proof Journal0 as(Runtime0&_&Before&After& (e&rr&aa&ak&_&_&_&L0) &Core0&Links0&Names0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
assert(Eg:globals s=globals x)by exact(f_equal(@globals 64 _)Begin).
assert(Em:memory s=memory x)by exact(f_equal(@memory 64 _)Begin).
pose proof L0 as(Start0&Runtime1& (hq&Rows0) &Child0).
pose proof(proj1 Exec)as(Ev&Cur&_).
assert(e=ev)as ->by(pose proof(proj1 Start0)as E0;unfold YF in E0,Ev;rewrite E0 in Ev;now injection Ev).
assert(rr=rec)as ->by(pose proof(proj1(proj2 Start0))as E0;rewrite E0 in Cur;now injection Cur).
assert(Chain:YaK x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(Yhg x s root stack ev rec tail l Nest(f_equal(@Yy _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:Yad s ev)by(change(Yad(Yl s)ev);rewrite Begin;exact Bf).
pose proof(Yh2 bs pl rows n bo arr tx log buf msg fence first x s _ Begin(Store ev rec tail Chain))as Old.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YfT bs tx msg fence first x s ev Begin(Target ev rec tail Chain))as Ta.
pose proof(Yia start x bs tx msg fence first Full Stack Owned)as(AllRes&Logs).
pose proof(Yko x s bs tx msg fence first _ Em Eg(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.
 
assert(Runtime:Yam s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(YpJ s bs pl rows n bo arr tx log buf msg fence first _ Old). }
assert(Core:YoK s)by exact(Yqz x s Begin Core0).
assert(Links:Yaw s)by exact(Yce x s Begin Links0).
pose proof Runtime as(hp&old&fresh&warm&Ptr&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(Yk5 input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D Site(Yh7 s _ _ _ _ _ _ _ _ _ _ _ _ Runtime Core))as Layout.
assert(Ca:YaK s ev rec tail).
{ unfold YaK;rewrite Eg;exact(conj Ev(conj Cur(Yip x s ev rec _ Em Spill))). }
assert(Reads:YbW s bs tx).
{ destruct Core as(b1&t1&B1&T1&_&Rd);rewrite Bs in B1;injection B1 as<-;rewrite Ts in T1;injection T1 as<-;exact Rd. }
destruct(Links bs tx Bs Ts)as(Tf&Tl&_).
assert(Indexed:Ybu s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(conj Runtime(conj Reads(conj Tf Tl))).
assert(Jn:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite Eg;exact(proj1 Names0)).
assert(Ls:YgT s ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak).
{ exact(Yil x s ev rec _ _ _ _ _ _ _ _ _ _ _ _ _ _ Begin L0). }
 
destruct(Yjt input ctxt s0 k s D Site)as(block&kb&_&_&_&Key&_).
destruct(YmF input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)
as(_&ws&prior&_&Work&_&_&_&Cache&_).
destruct(evaluate(YA,s))as[ow u]eqn:Run;cbn[fst]in Done;subst ow.
destruct(Meter ev(eq_trans(f_equal(fun m=>FLOOKUP m(strlit "ev"))Eg)Ev))as(Al&Cap).
pose proof(Late _ _ Run)as Low.
pose proof(evaluate_clock _ _ _ _ Run)as Less.
assert(Base:base_addr start=n2w sourceBase)by(unfold start;cbn[base_addr set_clock];rewrite(Yae _ _ _ D);reflexivity).
pose proof(YyG start s lower M Base U Prior Site ltac:(lia))as Arena.
pose proof Runtime as(_&_&_&_&_&_&_&Fit0&_).
pose proof(Yy4 input ctxt s0 k s bs tx log D M Site Bs Ts Jn Fit0)as KeyGap.
pose proof Ls as(_&_&Child&Wl).
pose proof(Ybp s ev 168)as C1;pose proof(Ybp s msg 152)as C2.
destruct(Child)as(floor0&Access).
destruct(YCf s floor0 ev aa ak msg Access Wl)as(W1&W2).
refine(quiet_round_inputs b input ctxt s0 k lower x s h bs pl rows n bo arr tx log buf msg fence first floor D U Prior Open Site Begin Late Hit Eq _).
intros c y args p ls rt L Here En.
assert(Kind:quiet_op b=244 \/quiet_op b=250)by(destruct b;[left|right];reflexivity).
pose proof(Yer x s ev rec(f_equal(@Yy _)Begin)Exec)as Ex.
exact(quiet_inputs(quiet_op b)start s h ev rec c y args p ls rt Kind M(Yn _ _ _ _ _ _ Site Hit)(path_mapped _ _ _ _ M Site)Eq Fr Gap Ex Buf Arena Al Cap
(YifI input ctxt s0 k lower s u(quiet_op b)ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D U Prior Site Run Low Kind Fetch Fr Gap Ex Buf Arena Runtime Layout Wl W1 W2 h Hit Eq)L Here En).
Qed.
End Qdav.

Module Qdaw.
Import byte.
Import QjA QOL QOk Qiz Qag QoY QMb QDo QuE QvG QLy QhT QaV QpP QdP Qax Qbq Qbg QEh QeC QDX QPG QKq QgZ Qau QaT Qa9 QxE Qca Qbk QaU Qa8 Qc8 QdW QdG QzM Qs5 QN8 QaR Qaq Qaz Qby QmR Qk6 Qas QmE QOE QGf QPw QNc QMc QcA QcZ QiU Qgp QoQ QiT Qkg Qxm QjU QxW QQP Qbp Qux Qdr QOM QPq QON QQ0 QI0 Qtz Qar Qda Qjt QbF QaC QbI QAU Qcd QPv QC1 QRz Qni QRA QRB QRw QRC QhH QaW Quf QNa QOo Qbo QRO QRj Qah Qci QcR QxJ QJk Qaf Qmi Qa3 Qmp Qao QaK QaG Qa2 Qqy Qvu QB2 QFa Qav QyW QSm QjF Qlk Q2q Qqa Qk4 QO1 Q2R.
Import Qs3 QaN QcI MessageFields Qaw Qbn Qa7 QeJ Qa6 Qat QaE QpC Qgl.
Import Qak Qa1.
Import asm.
Import Classical.
Import HostMemory.
Import QME Qhh Qya QQQ QBd QRy QPc QN7 QBY Qef Qb6 QeE QY Qke QQG QIG QEF QQA QSh QyR Qb3 Qan QaJ Qbh QaF Qaj Qu4 Qm5 Qkb QbT Qab QA1 Qai QJ Qac QC7 Qaa QmS QkE QdF QG Qad Qbi Qae.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panProps.
Import Ast.
Import QT QN QU QaD QbL QTP Qvk QTX QUe QTY QTZ.
Import Base.
Import words alignment.
Import lemmas.
Import panSem.
Import SourceSemantics Parameters.
Import Qap QQ QZ QRW Qog Ql5 Qkl QaP QkQ Qup QnE QjV Qjh QtD QqM QMT Qq7 QFn QxI QAe Qgu QkY QoA QPp QM6 QoU Qj3 QHM.

Import QtD QqM QMT Qq7 QFn QxI QAe Qgu QkY QoA QPp QM6 QoU Qj3 Q37 QdVm Qbsb Qbsa Qa59 QHM QD7 Qdan Qdao Qdap.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QaM Qiq Qau QfM QjX Qbr Qax Qcz QTH QGC Qke QyR QBd QRy QyW QdT3 Qdaq QdW1 QdZw.
 
Local Abbreviation creation_calls:=(YnZ[strlit "increment_nonce";strlit "start_child"]).
Definition message_mark(p:prog 64):bool:=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "child_message")|_=>false end.
Example message_cut:prefix_target message_mark[]YcR=Some Y4T/\
excludes_site(YnZ[strlit "start_child"])(fun _=>true)(before_mark message_mark YcR)=true.
Proof. vm_compute;split;reflexivity. Qed.
Example message_arenas:forallb(YaG message_mark YlV)(functions guestAst)=true/\
forallb(YaG message_mark Yje)(functions guestAst)=true/\excludes_site message_mark Yje YfX=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma second_rest(g x:S)c args:lreach YbB g c x ->YN c(strlit "start_child")args ->
exists m,reached YbB g YcR m/\lreach YcR m c x.
Proof.
intros L Here.
pose proof(Yw4[strlit "increment_nonce";strlit "start_child"]_ _ _ Here eq_refl)as Want.
pose proof(Yw4[strlit "start_child"]_ _ _ Here eq_refl)as Child.
destruct generic_shape as(F1&Rej&F2&Fc&_&_&_&_&End1&End2&_).
destruct gc_cut1 as(C1&S1);destruct gc_cut2 as(C2&S2).
destruct(cut_state creation_calls gc_m1 ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)YbB gc_t1 g c x C1 F1 Want L)as(v&pre&In&_&Rv&_).
rewrite S1 in In,Rv.
destruct(YeD _ _ _ _ _ In)as[(-> &_)|[Bad|(m&Test&Tail)]].
{ discriminate Want. }
{ exfalso;destruct(YXi _ _ _ _ Bad)as[(-> &_)|(b&w&Down&Later)];[discriminate Want|].
inversion Down;subst;destruct(negb _)in Later;[exact(free_site _ _ _ _ _ Rej Later Want)|].
exact(free_site creation_calls panLang.Skip _ _ _ eq_refl Later Want). }
pose proof(passed_skip _ _ _ _ End1 Test)as ->.
pose proof(reached_child _ _ _ _ _ _ Rv(seq_right_run _ _ _ _ Test))as R1.
destruct(cut_state creation_calls gc_m2 ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)YgH gc_t2 v c x C2 F2 Want Tail)as(w&pre2&In2&_&Rw&_).
rewrite S2 in In2,Rw.
pose proof(Yn _ _ _ _ _ _ R1 Rw)as R2.
destruct(YeD _ _ _ _ _ In2)as[(-> &_)|[Bad|(z&Test2&Tail2)]].
{ discriminate Want. }
{ exfalso;destruct(YXi _ _ _ _ Bad)as[(-> &_)|(b&y&Down&Later)];[discriminate Want|].
inversion Down;subst;destruct(negb _)in Later;[exact(free_site _ _ _ _ _ Fc Later Child)|].
exact(free_site creation_calls panLang.Skip _ _ _ eq_refl Later Want). }
pose proof(passed_skip _ _ _ _ End2 Test2)as ->.
exists w;exact(conj(reached_child _ _ _ _ _ _ R2(seq_right_run _ _ _ _ Test2))Tail2).
Qed.
Lemma zero_code_formal(x:S)vs ls rt:extra.OPT_MMAP(eval x)Yghi=Some vs ->
lookup_code Yi(strlit "child_message")vs=Some(Yh guestFn_child_message,(ls,rt)) ->
Ya(set_locals ls(dec_clock x))(strlit "code_address")(n2w 0).
Proof.
intros Args Look;cbn[Yghi extra.OPT_MMAP eval]in Args.
repeat match type of Args with context[FLOOKUP ?loc ?k]=>destruct(FLOOKUP loc k)in Args;[|cbn in Args;discriminate Args]end.
injection Args as<-;unfold lookup_code in Look;rewrite child_message_lookup in Look;destruct(_&&_)%bool in Look;[injection Look as<- _|discriminate Look].
reflexivity.
Qed.
Theorem creation_code_zero lower(start g0 x:S)c args:mapped start ->base_addr start=n2w sourceBase ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YbB g0 ->lower<=clock x ->
lreach YbB g0 c x ->YN c(strlit "start_child")args ->
exists m,Ya x(strlit "cm")m/\Yj x m 104=panSem.Word(n2w 0).
Proof.
intros M0 B U P At0 Time L0 Here.
destruct(second_rest g0 x c args L0 Here)as(g&Rg&L).
pose proof(Yn _ _ _ _ _ _ At0 Rg)as At.
pose proof(path_mapped _ _ _ _ M0 At)as M.
destruct message_cut as(Cut&Free).
destruct(cut_state(YnZ[strlit "start_child"])message_mark ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)YcR _ g c x Cut Free
(Yw4[strlit "start_child"]_ _ _ Here eq_refl)L)as(v&pre&Lv&Path&Rv&_).
pose proof(path_mapped _ _ _ _ M Rv)as Mv.
unfold Y4T in Lv.
destruct(YgU _ _ _ _ _ _ _ _ Lv)as[(-> &_)|(b&ls&rt&val&t&Entry&Body&Shape&Ty&Tail)].
{ cbn in Here;destruct Here as[E0 _];discriminate E0. }
pose proof Entry as(vs&Args&Fn&_);rewrite(proj1 Mv)in Fn.
destruct(YJa(dec_clock v)vs b ls rt Fn)as(-> &gas&bank&Typed).
pose proof(zero_code_formal v vs ls rt Args Fn)as Zero.
set(en:=set_locals ls(dec_clock v))in*.
assert(Lt:lower<=clock v).
{ pose proof(evaluate_clock _ _ _ _ Body)as C1;change(clock en)with(clock v-1)in C1.
pose proof(YaE _ _ _ _(Yac _ _ _ _ Tail))as C2;cbn[clock set_var set_locals]in C2;lia. }
destruct message_arenas as(T1&T2&T3).
assert(Ar:Y8 v).
{ refine(YkR message_mark start v Y4T lower T1 T2 eq_refl eq_refl T3 _ _ M0 B U P eq_refl(Yn _ _ _ _ _ _ At Rv)Lt).
- intro tag;destruct tag;reflexivity.
- intros tag tail;destruct tag;vm_compute;reflexivity. }
destruct Ar as(hp&fp&sp& (_&Fp&Sp) & (_&_&_&Ord&_)).
pose proof Typed as(_&_&_&_&tr&st&ds&Tr&_).
destruct(YlCf en t fp sp gas bank(n2w 0)tr val(proj1 Mv)Sp Fp Ord Typed Zero Tr Body)as(m& -> &C104&_).
assert(Eq:x=set_var(strlit "cm")(ValWord m)(set_locals(locals v)t)).
{ unfold YUp in Tail.
destruct(YeD _ _ _ _ _ Tail)as[(-> &_)|[In|(z&_&In)]].
- contradiction Here.
- destruct(plain_call(Some(None,None)) (strlit "start_child")_ _ _ _ Logic.I In)as(_&E);first[exact E|exact(eq_sym E)].
- exfalso;refine(YgA(strlit "start_child")_ _ _ _ _ In Here _);reflexivity. }
exists m;rewrite Eq;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact C104].
Qed.
End Qdaw.

Module Qdax.
Import byte.
Import QjA QOL QOk Qiz Qag QoY QMb QDo QuE QvG QLy QhT QaV QpP QdP Qax Qbq Qbg QEh QeC QDX QPG QKq QgZ Qau QaT Qa9 QxE Qca Qbk QaU Qa8 Qbn Qc8 QdW QdG QzM Qs5 QN8 QaR Qaq Qaz Qby QmR Qk6 Qas QmE QOE QGf QPw QNc QMc QcA QcZ QiU Qgp QoQ QiT Qkg Qxm QjU QxW QQP QoA Qbp Qux Qdr.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QOM QPq QON QQ0 QI0 Qtz Qar Qda Qjt QbF QaC QbI QAU Qcd QPv QC1 QRz Qni QRA QRB QRw QRC QhH QaW.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QME Qhh Qya QQQ QBd QRy QPc QN7 QBY Qef QeE QY QT QU Qke QQG QIG QEF QQA QSh QyR Qb3 Qan QaJ QZ Qap Qbh QaF Qaj Qu4 Qm5 Qkb QQ Qab QA1 Qai QJ Qac QC7 Qaa QmS QN QkE QdF QG Qad Qbi Qae Quf QNa QOo Qbo QRO QRj Qah Qci QcR QxJ Qb6 QJk Qaf Qgu QAe Qmi QM6 Qa3 Qmp Qao Qjh QjV Qak QaK QaG Qa2 Qqy Qvu QB2 QFa Qav Qj3 QbT.

Import QyW QRW QSm QjF Qlk.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation YjW:=(Yh guestFn_frame_start).
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem.
Import Ast.
Import Qbg QT QU Qax Qdv QdG Qag Qaf Qao QJ QN Qam.

Import QHM Qa6i Qa6r Qa2j QaAK Qgw QacM Qbw Qbl Qbx.
Local Opaque evaluate Yi guestAst.
Import Qdan QkT Qj4 QaU QacM Qbw Qbg Qag.
Local Opaque evaluate Yi guestAst.
Import Qdao QU Qak QyW QjF QdVr QaN Qbr Q9U Qq7 QaP Qaw QdZw.
Local Opaque evaluate Yi guestAst.
 
Definition dispatch_site(p:prog 64):bool:=match p with Dec k _ _ _=>bool_decide(k=strlit "ca") &&hasc(strlit "run_precompile")p|_=>false end.
Definition after_msg:prog 64:=Seq YuK Ykh.
Definition ca_body:=match Ykh with Dec _ _ _ b=>b|_=>panLang.Skip end.
Definition ca_arm:=match ca_body with Seq(If _ a _)_=>a|_=>panLang.Skip end.
Definition ca_rest:=match ca_body with Seq _ r=>r|_=>panLang.Skip end.
Local Abbreviation run_only:=(YnZ[strlit "run_precompile"]).
Example zero_shapes:prologue=Seq panLang.Skip(Dec(strlit "msg")One(Yba(strlit "ev")112)after_msg) /\
Ykh=Dec(strlit "ca")One(panLang.Load One(increment(strlit "msg")(n2w 104)))ca_body/\
ca_body=Seq(If(Cmp asm.NotEqual(Var Local(strlit "ca"))(panLang.Const(n2w 0)))ca_arm panLang.Skip)ca_rest/\hasc(strlit "run_precompile")ca_rest=false/\
prefix_target dispatch_site[strlit "msg"]after_msg=Some Ykh/\excludes_site run_only(fun _=>true)(before_mark dispatch_site after_msg)=true/\
forallb(YaG dispatch_site below)(functions guestAst)=true/\
reached_prefix_check dispatch_site below(arithmetic_read_only(arithmetic_reader 3))entry_callee prologue=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem dispatch_cells {F}(en x:state 64 F)site(K:word 64->Prop):code en=Yi ->(forall a,K a ->transfer_keeps en a) ->
reached prologue en site x ->dispatch_site site=true ->forall a,K a ->memory x a=memory en a.
Proof.
intros C Keep At Mark.
destruct zero_shapes as(_&_&_&_&_&_&Closed&Prefix).
refine(reached_prefix_sound dispatch_site below(arithmetic_read_only(arithmetic_reader 3))entry_callee prologue en
(fun s=>forall a,K a ->memory s a=memory en a)_ _ _ Closed prologue Prefix en site x C(reached_root _ _)(fun _ _=>eq_refl)At Mark).
- intros s t Same Prior a Ka;rewrite<-(Prior a Ka);exact(f_equal(fun d=>fst d a)Same).
- intros p Pure u r t Now Prior Run _ a Ka;rewrite<-(Prior a Ka).
exact(f_equal(fun d=>fst d a)(Ydk _(@YbQ F 3)p Pure u t r(YP _ _ C _ _ Now)Run)).
- intros p f args0 Ok Called u b ls rt r t Now Prior Enter Run Flow a Ka;rewrite<-(Prior a Ka).
unfold entry_callee in Ok;rewrite !orb_true_iff in Ok;destruct Ok as[[Pure|M]|M].
+destruct Enter as(vs&Args&Look&Tick);pose proof(YP _ _ C _ _ Now)as Cu;rewrite Cu in Look.
exact(f_equal(fun d=>fst d a)(YbQ 3 f Pure vs b ls rt Look(set_locals ls(dec_clock u))t r Cu Run)).
+apply bool_decide_spec in M;exact(Keep a Ka p f u args0 b ls rt r t(or_introl M)Now Called Enter Run Flow).
+apply bool_decide_spec in M;exact(Keep a Ka p f u args0 b ls rt r t(or_intror M)Now Called Enter Run Flow).
Qed.

Lemma loaded_word {F}(s:state 64 F)e a w v:eval s(panLang.Load One e)=Some v ->eval s e=Some(ValWord a) ->memory s a=panSem.Word w ->v=ValWord w.
Proof.
intros E A W;cbn[eval]in E;rewrite A in E;cbn in E.
match type of E with context[if ?c then _ else _]=>destruct c;[|discriminate E]end.
rewrite W in E;injection E as<-;reflexivity.
Qed.
Theorem zero_prologue {F}(en:state 64 F)ev msg:code en=Yi ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->Yj en ev 112=panSem.Word msg ->
Yj en msg 104=panSem.Word(n2w 0) ->transfer_keeps en(msg+n2w 104)%w ->pairs_ok prologue en.
Proof.
intros C Ev Msg Zero Keep.
refine(pairs_lexical[strlit "run_precompile"]prologue en C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt Na L Here En e _;exfalso.
unfold named in Na;cbn[existsb]in Na;apply orb_true_iff in Na as[Na|Na];[|discriminate Na];apply bool_decide_spec in Na;subst f.
destruct zero_shapes as(S1&S2&S3&No&Cut&Free&_&_).
rewrite S1 in L.
destruct(YeD _ _ _ _ _ L)as[(-> &_)|[In|(y&Skip&L1)]].
{ contradiction Here. }
{ exact(YgA _ _ _ _ _ _ In Here eq_refl). }
pose proof(reached_child _ _ _ _ _ _(reached_root prologue en)(seq_right_run _ _ _ _ Skip:child_run prologue en _ y))as R1.
rewrite evaluate_eqn in Skip;injection Skip as<-.
destruct(YlP _ _ _ _ _ _ _ L1)as[(-> &_)|(v0&Got&Sh&L2)];[contradiction Here|].
pose proof(Ydx en(strlit "ev")ev 112 Ev)as Eq0.
pose proof(loaded_word _ _ _ _ _ Got Eq0 Msg)as ->.
pose proof(reached_child _ _ _ _ _ _ R1(dec_run _ _ _ _ _ _ Got Sh))as R2.
set(s:=set_var(strlit "msg")(ValWord msg)en)in*.
pose proof(Yw4[strlit "run_precompile"]_ _ _ Here eq_refl)as Q.
destruct(cut_state run_only dispatch_site ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)after_msg Ykh s c x
ltac:(vm_compute;reflexivity)Free Q L2)as(v&pre&Lv&Path&Rv&_).
destruct(YlCG _ _ _ _ _ _ Path _ Cut)as(_&Slots).
assert(Mv:Ya v(strlit "msg")msg).
{ unfold Ya;rewrite(Slots(strlit "msg")(or_introl eq_refl));unfold s;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Cell:memory v(msg+n2w 104)%w=panSem.Word(n2w 0)).
{ rewrite<-Zero;refine(dispatch_cells en v Ykh(eq(msg+n2w 104)%w)C _(Yn _ _ _ _ _ _ R2 Rv)ltac:(vm_compute;reflexivity)_ eq_refl);intros a<-;exact Keep. }
change(lreach(Dec(strlit "ca")One(panLang.Load One(increment(strlit "msg")(n2w 104)))ca_body)v c x)in Lv.
destruct(YlP _ _ _ _ _ _ _ Lv)as[(-> &_)|(ca&Lca&_&L3)];[contradiction Here|].
pose proof(Ybd v(strlit "msg")msg(n2w 104)Mv)as Eq1.
pose proof(loaded_word _ _ _ _ _ Lca Eq1 Cell)as ->.
rewrite S3 in L3.
destruct(YeD _ _ _ _ _ L3)as[(-> &_)|[In|(z&_&In)]].
- contradiction Here.
- destruct(YFo _ _ _ _ _ _ In)as[(-> &_)|(w&Guard&In')];[contradiction Here|].
cbn[eval set_var set_locals locals]in Guard;rewrite FLOOKUP_UPDATE in Guard;cbn in Guard;injection Guard as<-.
exact(YgA _ _ _ _ _ _ In' Here ltac:(vm_compute;reflexivity)).
- exact(YgA _ _ _ _ _ _ In Here No).
Qed.
End Qdax.

Module Qday.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import lemmas.
Import Ast.
Import alignment.
Import SourceSemantics Parameters.
Import Qak QaZ Qbeg QkY Qb3 QcOS QFn QxI Qag Qbo QcN1.

Import QFa QOM QPq QON QQ0 QI0 Qef Qb6 Qtz QT Qah Qda Qci Qjt Qan QbF Qbh QaF QbI QbT QAU Qaf QRz Qni QRA QRB QRw QRC QhH Qvu QdF Qad Qbi QaW.

Import Qdr Qux Qhh Qya Qbew QKx QeE Qar QY Qgu QU QcLE QIG QcLW QyR QaJ QZ Qap Qaj QaC Qsu Quo QQ QcOT Qab Qai QAe QJ Qcd Qac QPv QcR8 QcR9 QC1 Q7G QcXk QcOU QC7 Qaa QN QkE QG QM6 Qaz Qav QmR Qk6 Qas QcXl QbeS QbeT Qa2 Qjh QjV Qax Qao QdG Qsz QyW QdT3 QRW QdT5 QdT6 QSm QdT7 QdT8 QdT9 QdTA QdTB QXb Q21 QjF Qlk Quf QJk QcR QB2 Qqy QRj.
Open Scope N_scope.
Import ListNotations.
Import QbfM QdTC Qdan Qdao Qdap Qdax QdZw.
Local Opaque evaluate Yi guestAst.
Local Abbreviation root:=(Yh guestFn_start_child).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Section TrackCache.
Context(cacheTag:Ygu).
Theorem start_child_pairs {ow} sel ws kb input ctxt s0 k lower(a u w e:S)ev rec bs pl rows n bo arr tx log buf msg fence first p ls rt:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Ya9 start ws ->w2n(YE bs)+64<=w2n log ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a YhO w ->
evaluate(YA,a)=(ow,u) ->lower<=clock u ->
YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
Yq9 cacheTag a e e ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel w ->
Yvu w msg ->QJ.entry_call w(strlit "start_child")YfzJ p ls rt ->
(exists m,Ya w(strlit "cm")m/\Yj w m 104=panSem.Word(n2w 0)) ->
pairs_ok p(set_locals ls(dec_clock w)).
Proof.
intros D start builder Work HighLog Before After U P Root Rd Body Cut Fr Gap Journal((Bank&Quiet&Words&Ix&Pack) &SeedB&Previous)Launch Entry(mz&Cmz0&Zero0).
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Root Rd))as Mw.
set(en0:=set_locals ls(dec_clock w)).
assert(At0:reached YhO w p en0).
{ eapply reached_child;[apply reached_root|exact(called_run _ _ _ _ _ _ _ Entry)]. }
pose proof Launch as(b0&q0&rows0&n0&bo0&arr0&t0&log0&bu0&f0&i0&m0&ca0&sender0&sp0&fp0&_&_&_&Cm0&_&_&_&_&Ms0&Fs0&_&_&_).
destruct Entry as(vs&A&L&_).
pose proof(Yb6H w vs p ls rt(proj1 Mw)L)as Sc.
change(extra.OPT_MMAP(eval w)Qbeg.create_args=Some vs)in A.
cbn[Qbeg.create_args extra.OPT_MMAP eval]in A;rewrite Cm0,Ms0,Fs0 in A.
destruct(FLOOKUP(locals w)(strlit "new_account_charged"))in A;[|discriminate A].
destruct(FLOOKUP(locals w)(strlit "contract_address"))in A;[|discriminate A].
injection A as<-.
unfold lookup_code in L;rewrite(proj1 Mw)in L.
assert(Fn:FLOOKUP Yi(strlit "start_child")=Some(List.map(fun key=>(strlit key,One))
["cm";"kind";"child_mark";"child_mem_mark";"new_account_charged";"out_start";"out_size";"contract_address"],(Yh guestFn_start_child,One)))by(vm_compute;reflexivity).
rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- Hls _|discriminate L].
assert(Cme:Ya en0(strlit "cm")m0)by(unfold en0;rewrite<-Hls;reflexivity).
assert(Kie:Ya en0(strlit "kind")(n2w 2))by(unfold en0;rewrite<-Hls;reflexivity).
assert(Mse:Ya en0(strlit "child_mark")sp0)by(unfold en0;rewrite<-Hls;reflexivity).
assert(Fse:Ya en0(strlit "child_mem_mark")fp0)by(unfold en0;rewrite<-Hls;reflexivity).
clear Hls.
set(s:=Yju en0).
assert(Frame:Yl s=Yl w)by reflexivity.
assert(Seed:Yi9K s).
{ destruct Launch as(b1&q1&rows1&n1&bo1&arr1&t1&log1&bu1&f1&i1&m1&ca1&sender1&sp1&fp1&T1&J1&Floor1&Cm1&Cell1&K1&From1&Read1&Ms1&Fs1&Room1&Sp1&Fp1).
assert(m1=m0)as ->by(pose proof(eq_trans(eq_sym Cm0)Cm1)as Q0;injection Q0 as Q0;exact(eq_sym Q0)).
assert(sp1=sp0)as ->by(pose proof(eq_trans(eq_sym Ms0)Ms1)as Q0;injection Q0 as Q0;exact(eq_sym Q0)).
assert(fp1=fp0)as ->by(pose proof(eq_trans(eq_sym Fs0)Fs1)as Q0;injection Q0 as Q0;exact(eq_sym Q0)).
exists b1,q1,rows1,n1,bo1,arr1,t1,log1,bu1,msg,f1,i1,m0,ca1,sender1,sp0,fp0.
destruct(Ynz w s b1 q1 rows1 n1 bo1 arr1 t1 log1 bu1 msg f1 i1 ca1 Frame T1 K1)as(Ts&Ks).
assert(Loc:forall key,key<>strlit "csnap" ->FLOOKUP(locals s)key=FLOOKUP(locals en0)key).
{ intros key Ne;unfold s,Yju;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[congruence|reflexivity]. }
refine(conj Ts(conj J1(conj Floor1(conj _(conj Cell1(conj Ks(conj From1(conj _(conj _(conj _(conj Room1(conj Sp1 Fp1)))))))))))).
- unfold Ya;rewrite Loc by discriminate;exact Cme.
- destruct Read1 as[Sep|R];[now left|right;exact(Yb9 w s _ _ _ _ _ _(Ya1 w s b1 t1 msg f1 i1 Frame)R)].
- unfold Ya;rewrite Loc by discriminate;exact Mse.
- unfold Ya;rewrite Loc by discriminate;exact Fse. }
assert(Kind:Ya s(strlit "kind")(n2w 2)).
{ unfold s,Yju,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Kie. }
pose proof(Yn _ _ _ _ _ _ Rd At0)as Rb.
pose proof(path_mapped _ _ _ _ Mw At0)as Men.
pose proof(YiDL w s msg Frame Seed Launch)as Start.
destruct(YUH s bs pl rows n bo arr tx log builder msg fence first Start
(Yfo w s _ _ _ _ _ _ _ _ _ _ _ _ Frame Ix))
as(T&Floor&m&ca&sender&sp&fp&Cm&Cell&K&From&Read&MarkS&Fs&Room&Sp&Fp).
pose proof(pinned_frame cacheTag w s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame SeedB)as Bs.
refine(pairs_lexical[strlit "frame_start"](Yh guestFn_start_child)en0(proj1 Men)ltac:(vm_compute;reflexivity)_).
intros f c x args b ls1 rt1 N Lx Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
assert(Want:start_calls c=true)by(refine(Yw4 _ c _ args Here _);vm_compute;reflexivity).
destruct(start_walk en0 x c Lx Want)as[(Lp&Rp)|(z&Pre&Rp&Rz&Lz)].
- exfalso;exact(YgA _ _ _ _ _ _ Lp Here ltac:(vm_compute;reflexivity)).
-  
clear Want Lx.
pose proof(Yn _ _ _ _ _ _ Rb Rp)as Path.
change(reached YA a Yge s)in Path.
pose proof(path_mapped _ _ _ _ Men Rp)as Ms.
pose proof(Yn _ _ _ _ _ _ Rb Rz)as Visit.
pose proof(path_mapped _ _ _ _ Men Rz)as Mz.
assert(J:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by
exact(eq_trans(dispatch_journal input ctxt s0 k a _ s _ D Root Path(proj1 journal_globals_fixed))Journal).
assert(Names:Y6Q en0 z).
{ apply Ygho;[exact Kie|].
pose proof Pre as Step1;change(evaluate(Yge,set_var(strlit "csnap")(ValWord(n2w 0))en0)=(None,z))in Step1.
rewrite evaluate_eqn in Step1;cbn[Yge Yh guestFn_start_child body evaluate_body eval set_var set_locals locals]in Step1.
rewrite FLOOKUP_UPDATE,Kie in Step1;exact Step1. }
destruct Names as(Snap0&Names).
assert(Keys:YiP z(strlit "csnap"::YfD)).
{ intros key[<-|I0];[exact Snap0|].
destruct(Sc key I0)as(v9&H);exists v9;unfold Ya;rewrite Names by auto;exact H. }
assert(NamesS:forall key,key=strlit "cm" \/List.In key YfD ->FLOOKUP(locals z)key=FLOOKUP(locals s)key).
{ intros key I0;rewrite Names by tauto;unfold s,Yju;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide _)as[E|_];[exfalso;subst key;destruct I0 as[E0|[E0|[E0|[E0|[E0|[E0|[E0|[]]]]]]]];discriminate E0|reflexivity]. }
assert(Base:Yi4Q s).
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,m,ca.
exact(conj T(conj J(conj Floor(conj Cm(conj Kind(conj Cell K)))))). }
pose proof(proj1(Yl4a input ctxt s0 k lower a u s z e ev rec D U P Root Path Body Cut Fr Gap Ms
Base(YgV e w s ev rec Frame Bank)Pre))as Iz.
pose proof(Yl4b bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z
D U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre)as Step.
destruct(Yl4d bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z
D U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre)as(_&Tz&Kz&All&Close&Above).
destruct(YeV s ev rec(proj1(proj1(YgV e w s ev rec Frame Bank))))as(top&H&Bound0&Cap).
rewrite Sp in H;injection H as<-.
destruct(Yl4c cacheTag sel ws kb bs pl rows n bo arr tx log buf msg fence first m ca input ctxt s0 k lower a u s z
D Work HighLog U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre Bs)as(Pin&Snap).
assert(Time:lower<=clock(snd(evaluate(YA,a))))by(now rewrite Body).
pose proof(YXb input ctxt s0 k lower _ a z D U P Root Visit Time)as Arena.
assert(Cells:forall i,i<176 ->Yj z m i=Yj s m i).
{ intros i L0;pose proof(w2n_lt sp)as Limit.
assert(Off:w2n(m+n2w i)%w=w2n m+i)by(rewrite Yq by lia;reflexivity).
unfold Yj;apply Above;lia. }
pose proof(proj1(proj1 Iz))as Exec.
pose proof Exec as((Ez&Cz&_) &_).
change(FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev))in Ez.
pose proof(proj1(proj2(proj2(proj1(proj1(proj1 Iz))))))as Empty.
assert(Cmz:Ya z(strlit "cm")m)by(unfold Ya;rewrite NamesS by auto;exact Cm).
assert(Kz0:Ya z(strlit "kind")(n2w 2))by(unfold Ya;rewrite Names by auto;exact Kie).
assert(Ptr:FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Close by(cbn;tauto);exact Sp).
destruct(open_walk z x m(n2w 2)ev rec c args Mz Cmz Kz0 Keys Ez Cz Lz Here)
as(op&opened&child&cr&PathO&E&Msg&Tag&Open&Mx&G&Ar&Act&C&_&Link0&Other).
pose proof(Yn _ _ _ _ _ _ Visit(Yac _ _ _ _ Lz))as At.
pose proof(YbK _ _ _ _ _ _ _ _ _(Yac _ _ _ _ Lz)Here En)as AtB.
assert(b=Yh guestFn_frame_start)as ->.
{ rewrite(Qci.entry_body x _ _ _ _ _(proj1 Mx)En);reflexivity. }
set(entry:=set_locals ls1(dec_clock x))in*.
assert(Bound:w2n m+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
assert(BeforeEv:w2n m<=w2n ev)by lia.
assert(Mop:mapped op)by(change(mapped(Yl op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(YUr op opened entry m ca ev rec child cr Mop
ltac:(change(Y8(Yl op));now rewrite E)
ltac:(unfold Ybh;rewrite Ge;exact Empty)Fr
ltac:(rewrite Ge;exact Ez)ltac:(rewrite Ge;exact Cz)ltac:(rewrite Ge;exact Ptr)
Bound BeforeEv ltac:(unfold Yj;rewrite Me;exact(eq_trans(Cells 32 ltac:(lia))Cell))Msg Tag Open G C Other)
as(Fc&Bottom&GapC&CutC&Link&To2&Upper&Lower&Hp&Order&Fresh).
rewrite Me in Upper,Lower;unfold Yo in Hp;rewrite Ge in Hp.
destruct(Ynz z op bs pl rows n bo arr tx log builder msg fence first ca E Tz Kz)as(Tp&Kp).
assert(De:memaddrs entry=memaddrs z)by exact(eq_trans(proj2 Mx)(eq_sym(proj2 Mz))).
assert(Be0:be entry=be z)by exact(reached_byte_order _ _ _ _(Yac _ _ _ _ Lz)).
pose proof(YUq op opened entry child bs pl rows n bo arr tx log builder msg fence first ca Mop
(eq_trans De(f_equal(@memaddrs 64 _)(eq_sym E))) (eq_trans Be0(f_equal(@be 64 _)(eq_sym E)))Open G
ltac:(rewrite Me;exact Lower)Tp Kp)as(Switch&Te&Ke&J2).
rewrite Ge in J2.
assert(JournalE:FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log)).
{ rewrite J2,(dispatch_journal input ctxt s0 k a _ z _ D Root Visit(proj1 journal_globals_fixed));exact Journal. }
assert(Sent:Yj entry m 16=panSem.Word sender).
{ unfold Yj;rewrite Upper;[exact(eq_trans(Cells 16 ltac:(lia))From)|rewrite Yq by lia;lia]. }
assert(ReadZ:Ycv bs tx msg fence first z sender).
{ destruct Read as[Sep|Cr];[now left|right;exact(Yb9 s z _ _ _ _ _ _ All Cr)]. }
assert(SenderEntry:Ycv bs tx msg fence first entry sender).
{ exact(YgK z entry _ _ _ _ _ sender
(YeL z op entry _ _ _ _ _(Ya1 z op _ _ _ _ _ E)(proj1 Switch))ReadZ). }
pose proof(proj1 Tz)as(hp&old&fresh&warm&H&Al&Lim&_).
assert(Placed:Ydp cacheTag entry bs pl rows n bo arr tx log buf msg fence first ws kb sel).
{ refine(YKo cacheTag z entry hp hp bs pl rows n bo arr tx log buf msg fence first ws kb sel H(Hp hp H)Al
(conj(N.le_refl _)Lim)De Be0 _ Before After _ Pin).
- intros key I0.
pose proof(proj1(forallb_forall _ _)Y4U key I0)as Pass;apply andb_true_iff in Pass as[Cl B0].
change(globals entry)with(globals x);rewrite G,(Yap _ _ Cl(Yh guestFn_frame_open,op) (proj1 Mop)B0 _ _ Open).
cbn[snd];now rewrite Ge.
- intros q _ Bound1;change(w2n hp<=scratchStart)in Lim;apply Lower;lia. }
assert(Mm:mz=m).
{ pose proof(eq_trans(eq_sym Cmz0)Cm0)as Q1;injection Q1 as ->.
assert(Cs:Ya s(strlit "cm")m0)by(unfold s,Yju,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Cme).
pose proof(eq_trans(eq_sym Cs)Cm)as Q2;injection Q2 as Q2;exact Q2. }
subst mz.
assert(Zero:Yj entry m 104=panSem.Word(n2w 0)).
{ unfold Yj;rewrite Upper by(rewrite Yq by lia;lia).
refine(eq_trans(Cells 104 ltac:(lia))_);unfold Yj;rewrite(f_equal(@memory 64 _)Frame:memory s=memory w);exact Zero0. }
refine(start_pairs entry(proj1 Mx)_).
intros en1 Pro Eq1.
assert(Cells1:forall q i,Yj en1 q i=Yj entry q i)by(intros;unfold Yj;now rewrite(f_equal memory Eq1:memory en1=memory entry)).
assert(G1:globals en1=globals entry)by exact(f_equal globals Eq1).
pose proof(Yn _ _ _ _ _ _ Visit AtB)as Ventry.
assert(LateE:late_run lower(Yh guestFn_frame_start)entry).
{ intros r8 t8 Run8;pose proof(Ya6 _ _ _ _ _ _ _ _ Ventry Body Run8)as Low1;lia. }
assert(Mode:Yyq entry child cr m).
{ split;[|exact(conj Order Fresh)].
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,ca.
exact(conj Te(conj JournalE(conj Sent(conj To2(conj SenderEntry(or_intror Ke)))))). }
refine(zero_prologue en1 child m(eq_trans(f_equal(@code 64 _)Eq1)(proj1 Mx))ltac:(rewrite G1;exact Act)(eq_trans(Cells1 _ _)Link)(eq_trans(Cells1 _ _)Zero)_).
pose proof(proj1(proj2 Fc))as Roof;change(w2n child+280<=2965299200)in Roof.
refine(transfer_cells input ctxt s0 k lower entry en1 cr child m D U P(Yn _ _ _ _ _ _ Root Ventry)LateE Act Fc Link Bottom GapC Mode Pro Eq1 _ _).
rewrite Yq by lia;lia.
Qed.
End TrackCache.
End Qday.

Module Qdaz.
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
Import HostMemory.
Import extra.
Import SourceSemantics.
Import SourceSemantics Parameters.
Import Qux QZ1 Qhh QBd QH6 QNC QY QU QcMT QVy QDW QaU QgF QQ1 Qbq Qsu Quo Qrk Qcg Qcd QcOg QcR5 QcXd Q7G QcXg Qni QcQx Qk6 Qas QuE Qe7 QpV Qto QfY Qkv Qfb Qb3 Qan QnZ Qbe Qap QaF QaC QbB Qa4 QaL Qab QjZ QqG Qag QvG QoY Qxh Qwq Qwp Qv4 Qwv QBi Qjf Qiv Qe4 QlZ Qaa Qpu QjT Qj1 QkC Qmh QT QaI Qzx Qwi Qct Qgd QeI QdF QdX QBH QzY Qid Quq QfJ Qef Qb6 Qar Qet QcA QaJ QaX Qb4 QbY QbM Qaj QQ QbP Qkz Qai QJ Qac Qfy QAL QwE Qie Qia QhH Qs6 QxL QeN Qmc QaR QN QG Qd8 QnI QtX Qav Qee Qaf Qao QKx QC1 Qdr QmR QlF QaW Qly Qus QpW QcOH Qkb Qke QyR QC7 Q6A Qaz Quf Qax Qa2 QcR QdSW QdSZ QdSh QyW QdT4 QdTC Qo6 QXb Q21 QjF Qlk.
Open Scope N_scope.
Import ListNotations.
Import QbT QyO Qdan Qdaw Qday Qau QdZw.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Section TrackCache.
Context(cacheTag:Ygu).
Theorem creation_pairs {ow} sel ws kb root stack tail l input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first buf d:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Ya9 start ws ->w2n(YE bs)+64<=w2n log ->
w2n YG<=w2n ws ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->
reached YA a(Yff d)e ->Yl e=Yl a ->
evaluate(YA,a)=(ow,u) ->lower<=clock u ->
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Y8 a ->Yad a ev ->
YfY a bs pl rows n bo arr tx log builder msg fence first ->
YcB bs tx msg fence first a ev ->
Ycp a bs tx msg fence first((ev,rec)::tail) ->
Yj a ev 168=Yj a msg 152 ->YjK a msg 152 ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
YbY a tx ->
(forall spec,List.In spec tx_rows ->YfW a tx spec) ->
Ydp cacheTag a bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
pairs_ok(Yff d)e.
Proof.
intros D start builder Work High Front Before After U P Site Handler Ea Body Low Nest X Arena Pb Layout Target Chain Link Init Journal Fields Links Bundle.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site Handler))as Me.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
refine(pairs_lexical[strlit "generic_create"](Yff d)e(proj1 Me)ltac:(destruct d;vm_compute;reflexivity)_).
intros f c caller args b ls rt N L Here Enter.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
pose proof(Yac _ _ _ _ L)as Rc.
assert(b=YbB)as ->.
{ rewrite(Qci.entry_body caller _ _ _ _ _(YP _ _(proj1 Me)_ _ Rc)Enter);reflexivity. }
pose proof(YbK _ _ _ _ _ _ _ _ _ Rc Here Enter)as At.
set(en:=set_locals ls(dec_clock caller))in*.
destruct(YXl d e en(proj1 Me)At)as(pre&Pre&Eq).
pose proof(Yl43 root stack tail l input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d
D U P Site Handler Body Low Ea Nest X Arena Pb Layout Target Chain pre None Pre Logic.I)as(Flds&Cells&Words&Ix&Pass).
destruct(Yl4C input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low(proj1 X)Fr Gap Pb Arena(proj1(proj2(proj2 Layout)))Target Link Init Journal Fields Links d e Handler Ea)as(Keep&Sender).
destruct(Keep pre None Pre Logic.I)as((Banks&Buffer&_) &_).
destruct(Yl3z cacheTag sel ws kb root stack tail l input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first buf d
D Work Front Before After Bundle U P Site Handler Body Low Ea Nest X Arena Pb Layout Target pre None Pre Logic.I)as(Bpre&Spre).
assert(Reg:Yq9 cacheTag a e e ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel en).
{ split;[|exact(conj(pinned_frame cacheTag pre en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Bpre)(YdZ a pre en bs tx Eq Spre))].
refine(conj(YgV e pre en ev rec Eq(conj Banks Buffer))(conj _(conj _(conj(Yfo pre en _ _ _ _ _ _ _ _ _ _ _ _ Eq Ix)
(Yib a pre en _ _ _ _ _ _ Pass(Yof pre en _ _ _ _ _ _ Eq)))))).
- intros c0 q Fr0 Gap0 Cl Hand _ Cell.
exact(cellP_data pre en _ _ _ _(f_equal(@Yy HostMemory.HostMemory)Eq)(Cells c0 q Fr0 Gap0 Cl Hand Cell)).
- intros i Hi;unfold Yj;rewrite(f_equal memory Eq:memory en=memory pre);exact(Words i Hi). }
destruct(Sender en At)as(Seed&ca&Arg&Key&Slot).
pose proof(path_mapped _ _ _ _ Me At)as Men.
pose proof(Yn _ _ _ _ _ _ Handler At)as Rh.
refine(pairs_lexical[strlit "start_child"]YbB en(proj1 Men)ltac:(vm_compute;reflexivity)_).
intros f c1 x args1 b ls1 rt1 N1 L1 Here1 Enter1.
unfold named in N1;cbn[existsb]in N1;apply orb_true_iff in N1 as[N1|N1];[|discriminate N1];apply bool_decide_spec in N1;subst f.
assert(Time:lower<=clock x).
{ destruct(evaluate(c1,x))as[r9 t9]eqn:E9.
pose proof(Ya6 _ _ _ _ _ _ _ _(Yn _ _ _ _ _ _ Rh(Yac _ _ _ _ L1))Body E9)as T1.
pose proof(evaluate_clock _ _ _ _ E9)as T2;lia. }
pose proof(creation_code_zero lower start en x c1 args1 M(Qau.Yae _ _ _ D)U P(Yn _ _ _ _ _ _ Site Rh)Time L1 Here1)as Zero.
destruct(creation_child_site cacheTag sel ws kb ow input ctxt s0 k lower a u en e e ev rec bs pl rows n bo arr tx log buf msg fence first ca
D Work High Before After U P Site Rh Body Low Men Gap Seed Arg Key Slot Journal Reg c1 x args1 L1 Here1)as(-> &Qx&Launch&Sc).
assert(args1=YfzJ)as ->by exact(eq_sym(proj2 Here1)).
exact(start_child_pairs cacheTag sel ws kb input ctxt s0 k lower a u x e ev rec bs pl rows n bo arr tx log buf msg fence first b ls1 rt1
D Work High Before After U P Site(Yn _ _ _ _ _ _ Rh Sc)Body Low Fr Gap Journal Qx Launch Enter1 Zero).
Qed.
End TrackCache.
End Qdaz.

Module Qdb0.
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
Import SourceSemantics.
Import ffi.
Import Base.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import pan_commonProps.


Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QuE Qdr QpV Qto Qef Qb6 Qkv Qfb Qb3 Qet QnZ Qap QbY QbM QbP QjZ Qkz QqG Qfy QvG QoY Qxh Qwq Qwp Qv4 Qwv QBi QlZ QhH QnI Qpu QjT Qmh.


Import Qzx Qwi.

Import Qgd QeI QdF QdX Qlk QjF Qo6 QBH Qv8 QlD QrG QfT Qm7 Qia QrH.
Import BBCopy QaM.
Import Qaa Qac Qe7 Qvd Qr3 QuN QrT Qfn QaA QeC QfY QiF Qdg Qar Qb8 QhB Qd1 QU QdC Qh0 Qan QaJ QaX Qbe QaF QoH Qa4 QQ QaL Qcm Qai Qcu Qer Qew QdK QJ Qag QtQ QuG Qra Qov Qmq Qp7 Qjf Qiv Qso Qlg QqW QuQ Qu8 Qtx Qj1 QkC QkK QcJ Qcf Qcy QaR QN QhQ QG Qba Qaz Qct QtO Qe4 Qsv QfA Qq6 QdD Qie QrS Qlq QuV QrB Qae Qaj QjL Qga Qhl QbB Qab QT QaI Qrz QqX Qvj QuK Qvi QpS QuH QrU QaC Qr9 Qvm QcO Qkt QkO.




Import Qae Qap QiP QfN Qu6 Qma Qj6 Qji.


Import Qa2 QgC QeC Qa0 Qeg Qcx Qd1 QaD QkG QbH QaY QkB QbC Qk8 Qix Qnm QlQ Qh0 Qct QmT Qpk QmO QcJ Qkq Qqc QuU QdD Qwu Qwx Qq9 Qy1 QyT QoM QlB Qpj Qw6 QyF QAj QwA Qlg Qv0 Qlq QsR QkO QuI Quv Qur Qut QxM QaM Qaz Qrf Qtq QsA Qtg QaC Qtp Qtu QsY Qsf Qtk QoP Qtj.

Import Qtt.

Import QU.



Import Qbm.

Import Qbe Qnt Qcz QcO QlT Qo3 Qlc QkM Qi7 QiR Qnz Qlx QdL QgF Qcg QdB Qng QpA Qad Qme Qrn Qbj QoC Qpz Qan QrK Qi4 QiF QfY Qba Qqj Qfv Qse Qcu Qok QbB Qc4 Qa4 Qak Qi5 Qju Qne QcL Qcd QcE Qbk Qa9 QaB Qmz QcQ Qdm QaT Qkv QfV Qtd QjL Qga.

Import QrL QY QT Qah QbZ Qda Qci QdO Qd9 Qd3 Qce Qjt QZ QlN QjU QaF QmU QqQ Qiy QoB Qq5 QbI QaU QbT QaL Qns Qdk Qk1 Qab QaE Qbn QgI Qpo Qer Qj4 QdG QpQ Qew QqT Qeh Qj3 Qaf QdK Ql9 Qiu Qb7 QmD Qcy Qaa Qat QkT Qp3 QlL Qgy Qjy Qq0 Qam Qay QjH Qe7 Qk0 Qjj QtI Qdg Qau Qb3 Qs2 Qua QjM QvK Qu7 QpI Qil Qjk Quk Qvh Qvc QtU QvM QvO QvR Qrt.
Import QrQ Qe4 QtJ QoF QnX QhA QoI BBPc QrY BBJump BBSwap Qr8 Qsa Qsb Qrv Qqk BBCopy QqV QfA Qff Qcf Qh9 QkA QvY QvZ.
Import Qxc Qzp Qv5 Qwa Qv1 Qm8 QkR Qny Qt5 Qnp Qn2 Qhl Qyt Qcn Qmh QwU Qik Qln QnW Qax QcR Qo6 QeM QeO Qfm QiJ Qij Qde Qh3 Qdh QpG Qcm QAc Qzy QBq QAl QAg QBm Qyv QjF Qlk QzY Qdr Qid Quq QfJ Qef Qb6 Qar Qet QcA QaJ QaX Qb4 QbY QbM Qaj QQ QbP Qkz Qai QJ Qac Qfy QAL QwE Qie Qia QhH Qs6 QxL QeN Qmc QaR QN QG Qd8 QnI QtX Qav QmR Qas QyB Qee QlF Qly Qus QdX QdH Qk6 QaV Qzq QyO.
Open Scope N_scope.
Import Qdan Qdaz QdZw.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem creation_round_pairs d input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
YqU start x bs pl rows n bo arr tx log buf msg fence first floor ->
(forall ev rec tail,YaK x ev rec tail ->YkZ bs tx msg fence first x ev) ->
reached QG.entry_call start YA s ->Yl s=Yl x ->
late_run lower YA s ->
reached YA s(Yff d)h ->Yl h=Yl s ->pairs_ok(Yff d)h.
Proof.
intros D start U Prior(Geo&Bank&Keys& (Full&Stack&Owned&Order) &Journal0&Store)Target Site Begin Late Hit Eq.
pose proof Bank as(ev&rec&tail&root&stack&Exec&Nest&Spill&_&_&Bf&_).
pose proof Journal0 as(Runtime0&_&Before&After& (e&rr&aa&ak&_&_&_&L0) &Core0&Links0&Names0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
assert(Eg:globals s=globals x)by exact(f_equal(@globals 64 _)Begin).
assert(Em:memory s=memory x)by exact(f_equal(@memory 64 _)Begin).
pose proof L0 as(Start0&Runtime1& (hq&Rows0) &Child0).
pose proof(proj1 Exec)as(Ev&Cur&_).
assert(e=ev)as ->by(pose proof(proj1 Start0)as E0;unfold YF in E0,Ev;rewrite E0 in Ev;now injection Ev).
assert(rr=rec)as ->by(pose proof(proj1(proj2 Start0))as E0;rewrite E0 in Cur;now injection Cur).
assert(Chain:YaK x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(Yhg x s root stack ev rec tail l Nest(f_equal(@Yy _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:Yad s ev)by(change(Yad(Yl s)ev);rewrite Begin;exact Bf).
pose proof(Yh2 bs pl rows n bo arr tx log buf msg fence first x s _ Begin(Store ev rec tail Chain))as Old.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YfT bs tx msg fence first x s ev Begin(Target ev rec tail Chain))as Ta.
pose proof(Yia start x bs tx msg fence first Full Stack Owned)as(AllRes&Logs).
pose proof(Yko x s bs tx msg fence first _ Em Eg(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.
 
assert(Runtime:Yam s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(YpJ s bs pl rows n bo arr tx log buf msg fence first _ Old). }
assert(Core:YoK s)by exact(Yqz x s Begin Core0).
assert(Links:Yaw s)by exact(Yce x s Begin Links0).
pose proof Runtime as(hp&old&fresh&warm&Ptr&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(Yk5 input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D Site(Yh7 s _ _ _ _ _ _ _ _ _ _ _ _ Runtime Core))as Layout.
assert(Ca:YaK s ev rec tail).
{ unfold YaK;rewrite Eg;exact(conj Ev(conj Cur(Yip x s ev rec _ Em Spill))). }
assert(Reads:YbW s bs tx).
{ destruct Core as(b1&t1&B1&T1&_&Rd);rewrite Bs in B1;injection B1 as<-;rewrite Ts in T1;injection T1 as<-;exact Rd. }
destruct(Links bs tx Bs Ts)as(Tf&Tl&_).
assert(Indexed:Ybu s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(conj Runtime(conj Reads(conj Tf Tl))).
assert(Jn:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite Eg;exact(proj1 Names0)).
assert(Ls:YgT s ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak).
{ exact(Yil x s ev rec _ _ _ _ _ _ _ _ _ _ _ _ _ _ Begin L0). }
 
destruct(Yjt input ctxt s0 k s D Site)as(block&kb&_&_&_&Key&_).
destruct(YmF input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)
as(_&ws&prior&_&Work&_&_&_&Cache&_).
assert(OwnerS:exists own,Y7 s bs tx msg fence first own/\
forall p r,List.In(p,r)(cons(ev,rec)tail) ->forall b len,YcI s p b len ->own b len/\w2n msg+176<=w2n b).
{ destruct Owned as(regions&Owner&All).
exists regions;split;[exact(Ya1 x s bs tx msg fence first Begin regions Owner)|].
intros p r I b len Item.
change(YcI(Yl s)p b len)in Item;rewrite Begin in Item.
exact(conj(All ev rec tail Chain p r I b len Item)(Stack ev rec tail Chain p r I b len Item)). }
destruct(YIT s bs pl rows n bo arr tx log buf msg fence first _ ws prior kb Old OwnerS Res ltac:(lia)Cache)
as(Reg0&item&address&inner&Place&Gaps&Loc&High&Rows&Sep).
destruct(evaluate(YA,s))as[ow u]eqn:Run.
pose proof(Late _ _ Run)as Low.
pose proof(evaluate_clock _ _ _ _ Run)as Less.
assert(Base:base_addr start=n2w sourceBase)by(unfold start;cbn[base_addr set_clock];rewrite(Yae _ _ _ D);reflexivity).
pose proof(YyG start s lower M Base U Prior Site ltac:(lia))as Arena.
pose proof Runtime as(_&_&_&_&_&_&_&Fit0&_).
pose proof(Yy4 input ctxt s0 k s bs tx log D M Site Bs Ts Jn Fit0)as KeyGap.
pose proof Ls as(_&_&Child&Wl).
pose proof(Ybp s ev 168)as C1;pose proof(Ybp s msg 152)as C2.
assert(Same:Yj s ev 168=Yj s msg 152)by(rewrite C1,C2;exact(f_equal panSem.Word(proj1 Wl))).
assert(Slot:YjK s msg 152).
{ destruct OwnerS as(own&R&_).
destruct Child as(floor0&Access).
intros h0 Ptr0.
destruct(YxN s bs tx h0 msg fence first own ev floor0 aa ak R Ptr0 Access(proj1 Wl)(proj2 Wl))as(A&_&_&_&Ra&_).
exists aa;split;[rewrite C2,<-(proj1 Wl),A;reflexivity|exact Ra]. }
refine(creation_pairs(item,(0,address))(YnQ s((ev,rec)::tail))ws kb root stack tail l input ctxt s0 k lower s u h ev rec bs pl rows n bo arr tx log msg fence first buf d
D Work KeyGap(proj1 Work)Before After U Prior Site Hit Eq Run Low Nest X Arena Buf Layout Ta Res Same Slot Jn Tf Tl _).
split;[exact Reg0|].
exists item,address,inner.
refine(conj Place(conj Gaps(conj Loc(conj High(conj _(conj Sep(conj eq_refl eq_refl))))))).
unfold Yse;cbn[fst snd];rewrite N.max_0_r;exact Rows.
Qed.
End Qdb0.

Module Qdb1.
Import byte.
Import QjA QOL QOk Qiz Qag QoY QMb QDo QuE QvG QLy QhT QaV QpP QdP Qax Qbq Qbg QEh QeC QDX QPG QKq QgZ Qau QaT Qa9 QxE Qca Qbk QaU Qa8 Qbn Qc8 QdW QdG QzM Qs5 QN8 QaR Qaq Qaz Qby QmR Qk6 Qas QmE QOE QGf QPw QNc QMc QcA QcZ QiU Qgp QoQ QiT Qkg Qxm QjU QxW QQP QoA Qbp Qux Qdr.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QOM QPq QON QQ0 QI0 Qtz Qar Qda Qjt QbF QaC QbI QAU Qcd QPv QC1 QRz Qni QRA QRB QRw QRC QhH QaW.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QME Qhh Qya QQQ QBd QRy QPc QN7 QBY Qef QeE QY QT QU Qke QQG QIG QEF QQA QSh QyR Qb3 Qan QaJ QZ Qap Qbh QaF Qaj Qu4 Qm5 Qkb QQ Qab QA1 Qai QJ Qac QC7 Qaa QmS QN QkE QdF QG Qad Qbi Qae Quf QNa QOo Qbo QRO QRj Qah Qci QcR QxJ Qb6 QJk Qaf Qgu QAe Qmi QM6 Qa3 Qmp Qao Qjh QjV Qak QaK QaG Qa2 Qqy Qvu QB2 QFa Qav Qj3 QbT.

Import QyW QRW QSm QjF Qlk.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation YjW:=(Yh guestFn_frame_start).
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem.
Import Ast.
Import Qbg QT QU Qax Qdv QdG Qag Qaf Qao QJ QN Qam.

Import QHM Qa6i Qa6r Qa2j QaAK Qgw QacM Qbw Qbl Qbx.
Local Opaque evaluate Yi guestAst.
Import QdZx QkT Qj4 QaU QacM Qbw Qbg Qag QdZw.
Local Opaque evaluate Yi guestAst.
 
Definition transfer_name f:=(f=strlit "move_ether" \/f=strlit "emit_transfer_log").
Definition transfer_keeps {F}(en:state 64 F)(a:word 64):=forall site f caller args b ls rt o t,transfer_name f ->
reached prologue en site caller ->YN site f args ->QJ.entry_call caller f args b ls rt ->
evaluate(b,set_locals ls(dec_clock caller))=(o,t) ->Yaf o ->memory t a=memory caller a.
Definition run_site(p:prog 64):bool:=match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "run_precompile")|_=>false end.
Definition entry_callee f:=arithmetic_reader 3 f||bool_decide(f=strlit "move_ether") ||bool_decide(f=strlit "emit_transfer_log").
Definition below f:=apart f||bool_decide(f=strlit "run_precompile") ||bool_decide(f=strlit "pre_bls_pairing").
Example Yksx:forallb(YaG run_site below)(functions guestAst)=true/\
reached_prefix_check run_site below(arithmetic_read_only(arithmetic_reader 3))entry_callee prologue=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem prologue_cells {F}(en x:state 64 F)site args(K:word 64->Prop):code en=Yi ->(forall a,K a ->transfer_keeps en a) ->
reached prologue en site x ->YN site(strlit "run_precompile")args ->forall a,K a ->memory x a=memory en a.
Proof.
intros C Keep At Here.
assert(Mark:run_site site=true)by(destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity).
destruct Yksx as(Closed&Prefix).
refine(reached_prefix_sound run_site below(arithmetic_read_only(arithmetic_reader 3))entry_callee prologue en
(fun s=>forall a,K a ->memory s a=memory en a)_ _ _ Closed prologue Prefix en site x C(reached_root _ _)(fun _ _=>eq_refl)At Mark).
- intros s t Same Prior a Ka;rewrite<-(Prior a Ka);exact(f_equal(fun d=>fst d a)Same).
- intros p Pure u r t Now Prior Run _ a Ka;rewrite<-(Prior a Ka).
exact(f_equal(fun d=>fst d a)(Ydk _(@YbQ F 3)p Pure u t r(YP _ _ C _ _ Now)Run)).
- intros p f args0 Ok Called u b ls rt r t Now Prior Enter Run Flow a Ka;rewrite<-(Prior a Ka).
unfold entry_callee in Ok;rewrite !orb_true_iff in Ok;destruct Ok as[[Pure|M]|M].
+destruct Enter as(vs&Args&Look&Tick);pose proof(YP _ _ C _ _ Now)as Cu;rewrite Cu in Look.
exact(f_equal(fun d=>fst d a)(YbQ 3 f Pure vs b ls rt Look(set_locals ls(dec_clock u))t r Cu Run)).
+apply bool_decide_spec in M;exact(Keep a Ka p f u args0 b ls rt r t(or_introl M)Now Called Enter Run Flow).
+apply bool_decide_spec in M;exact(Keep a Ka p f u args0 b ls rt r t(or_intror M)Now Called Enter Run Flow).
Qed.
Definition frame_cells(ev msg a:word 64):=a=(ev+n2w 112)%w \/a=(ev+n2w 64)%w \/a=(msg+n2w 96)%w.
Theorem prologue_pairs {F}(en:state 64 F)ev msg n gas:code en=Yi ->
FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->Yj en ev 112=panSem.Word msg ->Yj en msg 96=panSem.Word n ->
Yj en ev 64=panSem.Word gas ->w2n n<=2^32 ->w2n gas<=30002500 ->(forall a,frame_cells ev msg a ->transfer_keeps en a) ->pairs_ok prologue en.
Proof.
intros C Ev Msg N G Size Cap Keep.
refine(pairs_lexical[strlit "run_precompile"]prologue en C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt Na L Here En.
unfold named in Na;cbn[existsb]in Na;apply orb_true_iff in Na as[Na|Na];[|discriminate Na];apply bool_decide_spec in Na;subst f.
pose proof(Yac _ _ _ _ L)as At;pose proof(YP _ _ C _ _ At)as Cx.
assert(b=YNK)as ->by(rewrite(Qci.entry_body x _ _ _ _ _ Cx En);reflexivity).
pose proof(prologue_cells en x c args(frame_cells ev msg)C Keep At Here)as Same.
apply route_pairs;[exact Cx|apply(frame_values_preserved x _ eq_refl)].
exists ev,msg,n,gas;unfold Yj in*;rewrite !Same by(unfold frame_cells;auto).
rewrite(proj2(Yak _ _(proj1 closed_active_frame)_ _ _ _ C(proj1 prologue_keeps_active)At));auto 8.
Qed.
Theorem start_pairs(entry:S):code entry=Yi ->
(forall p,reached YjW entry prologue p ->Yl p=Yl entry ->pairs_ok prologue p) ->pairs_ok YjW entry.
Proof.
intros C All.
refine(pairs_lexical[strlit "frame_prologue"]YjW entry C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(prologue_walk entry x c args L Here)as(E& ->).
pose proof(Yac _ _ _ _ L)as Rx.
pose proof(YbK _ _ _ _ _ _ _ _ _ Rx Here En)as Ry.
assert(B:b=prologue)by(rewrite(Qci.entry_body x _ _ _ _ _(YP _ _ C _ _ Rx)En);reflexivity).
subst b;exact(All _ Ry E).
Qed.
End Qdb1.

Module Qdb2.
Import byte.
Import QjA QOL QOk Qiz Qag QoY QMb QDo QuE QvG QLy QhT QaV QpP QdP Qax Qbq Qbg QEh QeC QDX QPG QKq QgZ Qau QaT Qa9 QxE Qca Qbk QaU Qa8 Qbn Qc8 QdW QdG QzM Qs5 QN8 QaR Qaq Qaz Qby QmR Qk6 Qas QmE QOE QGf QPw QNc QMc QcA QcZ QiU Qgp QoQ QiT Qkg Qxm QjU QxW QQP QoA Qbp Qux Qdr.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QOM QPq QON QQ0 QI0 Qtz Qar Qda Qjt QbF QaC QbI QAU Qcd QPv QC1 QRz Qni QRA QRB QRw QRC QhH QaW.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QME Qhh Qya QQQ QBd QRy QPc QN7 QBY Qef QeE QY QT QU Qke QQG QIG QEF QQA QSh QyR Qb3 Qan QaJ QZ Qap Qbh QaF Qaj Qu4 Qm5 Qkb QQ Qab QA1 Qai QJ Qac QC7 Qaa QmS QN QkE QdF QG Qad Qbi Qae Quf QNa QOo Qbo QRO QRj Qah Qci QcR QxJ Qb6 QJk Qaf Qgu QAe Qmi QM6 Qa3 Qmp Qao Qjh QjV Qak QaK QaG Qa2 Qqy Qvu QB2 QFa Qav Qj3 QbT.

Import QyW QRW QSm QjF Qlk.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation YjW:=(Yh guestFn_frame_start).
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem.
Import Ast.
Import Qbg QT QU Qax Qdv QdG Qag Qaf Qao QJ QN Qam.

Import QHM Qa6i Qa6r Qa2j QaAK Qgw QacM Qbw Qbl Qbx.
Local Opaque evaluate Yi guestAst.
Import QdZx QkT Qj4 QaU QacM Qbw Qbg Qag.
Local Opaque evaluate Yi guestAst.
Import Qdb1 QR1 QbfM QbfN Qvq Q1g QX7 Qef QdZw.
Local Opaque evaluate Yi guestAst.
 
Theorem transfer_cells input ctxt s0 k lower(entry en:S)cr child msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YjW entry ->late_run lower YjW entry ->
YF entry child ->YH child ->Yj entry child 112=panSem.Word msg ->
scratchStart<=w2n cr ->w2n cr+104<=w2n child ->Yyq entry child cr msg ->
reached YjW entry prologue en ->Yl en=Yl entry ->
forall a,w2n child<=w2n a ->transfer_keeps en a.
Proof.
intros D start U P At Late Ev Fr Ptr Lo Gap Mode R F a High.
assert(Time:lower<=clock(snd(evaluate(YjW,entry)))).
{ destruct(evaluate(YjW,entry))as[r0 t0]eqn:E0;exact(Late _ _ E0). }
pose proof(YZM input ctxt s0 k lower entry en cr child msg D U P At Time Ev Fr Ptr Lo Mode R F)as Move.
pose proof(Yn _ _ _ _ _ _ At R)as Pro.
assert(C0:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Ev1:YF en child)by(change(YF(Yl en)child);now rewrite F).
assert(Room:w2n child+280<=2965299200)by exact(proj1(proj2 Fr)).
assert(Tag:w2n(cr+n2w 103)%w=w2n cr+103)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Fresh:YgM en child(cr+n2w 103)%w).
{ apply(Ytv entry en _ _ Fr(proj2(proj2 Mode)));intros cell _;exact(f_equal(fun st=>memory st cell)F). }
pose proof(late_reached _ _ _ _ _ Late R)as Late1.
assert(Emit:forall site x args,reached prologue en site x ->YN site(strlit "emit_transfer_log")args ->YgM x child(cr+n2w 103)%w).
{ intros site x args Ax Call;apply(Ytv en x _ _ Fr Fresh);intros w Later;rewrite Tag in Later.
refine(YWB input ctxt s0 k en x site w lower D Pro _ _ Ax(ex_intro _ args Call)).
- destruct(evaluate(prologue,en))as[r0 t0]eqn:E0;exact(Late1 _ _ E0).
- intros p u args0 b ls rt r z Au Cu Eu Ru Fu _;exact(Move w ltac:(lia)p u args0 b ls rt Au Cu Eu r z Ru Fu). }
intros site f caller args b ls rt o t Name Ac Call Enter Run Flow;destruct Name as[->| ->].
- exact(Move a ltac:(lia)site caller args b ls rt Ac Call Enter o t Run Flow).
- exact(YfTH input ctxt s0 k en site caller args b ls rt child(cr+n2w 103)%w a D C0 Pro Ev1 Fr ltac:(lia)High
Emit Ac Call Enter o t Run Flow).
Qed.
 
Definition open_more(z p:S)m child:=exists entry cr,reached YfE z YjW entry/\reached YjW entry prologue p/\Yl p=Yl entry/\
scratchStart<=w2n cr/\w2n cr+104<=w2n child/\w2n child+280<=w2n m/\Yd7(w2n cr)(globals entry) /\YgM entry child(cr+n2w 103)%w/\
Yj p child 64=Yj z m 40.
Theorem open_pairs(z:S)m kd ev rec:mapped z ->Ya z(strlit "cm")m ->Ya z(strlit "kind")kd ->YiP z(strlit "csnap"::YfD) ->
FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->
Y8 z ->Ybh z ->YH ev ->FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->w2n m<=w2n ev ->
(forall p child,reached YfE z prologue p ->open_facts z p m child ->open_more z p m child ->pairs_ok prologue p) ->pairs_ok YfE z.
Proof.
intros M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Before All.
refine(pairs_lexical[strlit "frame_start"]YfE z(proj1 M)ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(open_walk z x m kd ev rec c args M Cm Kind Sc Ev Cur L Here)
as(op&opened&child&cr&Path&E&Msg&Tag&Open&Mx&G& -> &Act&C&_&_&Keep).
assert(Mop:mapped op)by(change(mapped(Yl op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(open_geometry op opened x m kd ev rec child cr Mop
ltac:(change(Y8(Yl op));now rewrite E)
ltac:(unfold Ybh;rewrite Ge;exact Em)Fr
ltac:(rewrite Ge;exact Ev)ltac:(rewrite Ge;exact Cur)ltac:(rewrite Ge;exact Ptr)
Room Before Msg Tag Open G C Keep)
as(Fc&Lo&Gap&Cut&Link&Upper&Lower&Hp&Order&Fresh).
rewrite Me in Upper,Lower;unfold Yo in Hp;rewrite Ge in Hp.
pose proof(Yac _ _ _ _ L)as Rx.
pose proof(YbK _ _ _ _ _ _ _ _ _ Rx Here En)as Ry.
assert(B:b=YjW)by(rewrite(Qci.entry_body x _ _ _ _ _(proj1 Mx)En);reflexivity).
subst b;apply start_pairs;[exact(proj1 Mx)|].
intros p Rp Ep.
change(Yl p=Yl x)in Ep.
 
assert(Gas:Yj x child 64=Yj z m 40).
{ pose proof Ar as(hp0&fp&sp& (_&Fp&Sp) &Ord);change(FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord sp))in Sp;rewrite Ptr in Sp;injection Sp as<-.
pose proof Ord as(_&_&_&Low0&_).
assert(Evo:FLOOKUP(globals op)(strlit "ev")=Some(ValWord ev))by(rewrite Ge;exact Ev).
assert(Fpo:FLOOKUP(globals op)(strlit "frame_mem_ptr")=Some(ValWord fp))by(rewrite Ge;exact Fp).
assert(Spo:FLOOKUP(globals op)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Ge;exact Ptr).
assert(Cont:Yqb op)by(exists rec;rewrite Ge;exact Cur).
pose proof(YGi op opened ev m fp m _ _ Mop Evo Msg Fpo Spo Low0(or_intror(N.le_refl _))Room(Ybp op m 120)Open)as Length.
destruct(Yawj op opened ev kd m fp m _ _ _ _ Mop Evo Cont Tag Msg Fpo Spo Low0(N.le_refl _)Room
(Ybp op m 120)Length(Ybp op m 40)(Ybp op m 48)Open)as(c1&_&Same&_&_&_&G64&_).
injection Same as<-.
assert(W:w2n(child+n2w 64)%w=w2n child+64).
{ pose proof(proj1(proj2 Fc))as Top;change(w2n child+280<=2965299200)in Top.
apply Yq;change(dimword 64)with 18446744073709551616;lia. }
unfold Yj at 1;rewrite Keep.
- change(Yj opened child 64=Yj z m 40);rewrite G64,<-(Ybp op m 40);unfold Yj;now rewrite Me.
- intros(i&I&Bad);apply(f_equal w2n)in Bad;rewrite W in Bad;rewrite Yq in Bad by(pose proof(w2n_lt child);lia);lia. }
refine(All p child(Yn _ _ _ _ _ _ Ry Rp)_ _).
- pose proof(f_equal globals Ep:globals p=globals x)as Gp.
pose proof(f_equal memory Ep:memory p=memory x)as Mp.
split;[change(mapped(Yl p));rewrite Ep;exact Mx|].
split;[unfold YF;rewrite Gp;exact Act|split;[exact Fc|]].
split;[unfold Yj;rewrite Mp;exact Link|].
split;[rewrite Mp;exact Upper|split;[rewrite Mp;exact Lower|]].
split;[unfold Yo;rewrite Gp;exact Hp|].
exists op,opened;repeat split;try assumption;try exact(proj1 Mop);try exact(proj2 Mop);now rewrite Gp.
- exists(set_locals ls(dec_clock x)),cr;split;[exact Ry|split;[exact Rp|split;[exact Ep|]]].
split;[exact Lo|split;[exact Gap|split;[exact Cut|split;[exact Order|split;[|]]]]].
+apply(Ytv x _ _ _ Fc Fresh);intros cell _;reflexivity.
+unfold Yj at 1;rewrite(f_equal memory Ep:memory p=memory x);exact Gas.
Qed.
Section Pins.
Context(cacheTag:Ygu).
Theorem open_site_pairs ws kb X input ctxt s0 k lower(z:S)m kd ev rec bs pl rows n bo arr tx log buf msg fence first sender recipient size gas:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YfE z ->late_run lower YfE z ->
Ya9 start ws ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Ya z(strlit "cm")m ->Ya z(strlit "kind")kd ->YiP z(strlit "csnap"::YfD) ->
FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->
Y8 z ->Ybh z ->YH ev ->FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->w2n m<=w2n ev ->
Ydp cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb X ->
Ybu z bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals z)(strlit "journal")=Some(ValWord log) ->
Yj z m 16=panSem.Word sender ->Yj z m 32=panSem.Word recipient ->
Ycv bs tx msg fence first z sender ->Ycv bs tx msg fence first z recipient ->
Yj z m 96=panSem.Word size ->Yj z m 40=panSem.Word gas ->w2n size<=2^32 ->w2n gas<=30002500 ->
pairs_ok YfE z.
Proof.
intros D start builder U P Site Late Work Before After Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Low Bundle Tbl Journal From To Sender Recipient Size Gas Fit Cap.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Site)as M.
refine(open_pairs z m kd ev rec M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Low _).
intros p child R(Mp&Act&Fc&Link&Upper&Lower&Hp&op&opened&E&Mop&Open&G) (entry&cr&Re&Rp&Ep&Lo&Gap&Cut&Order&Fresh&G64).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
assert(De:memaddrs p=memaddrs z)by exact(YbD _ _ _ _ R).
assert(Be:be p=be z)by exact(reached_byte_order _ _ _ _ R).
assert(Dop:memaddrs op=memaddrs z)by exact(f_equal memaddrs E).
assert(Bop:be op=be z)by exact(f_equal be E).
assert(Top:Ybu op bs pl rows n bo arr tx log builder msg fence first).
{ refine(Yel z op _ _ _ _ _ _ _ _ _ _ _ _ _ Dop Bop Tbl);unfold Yy;now rewrite Ge,Me. }
destruct(entry_tables op opened p child bs pl rows n bo arr tx log builder msg fence first Mop
(eq_trans De(eq_sym Dop))(eq_trans Be(eq_sym Bop))Open G ltac:(rewrite Me;exact Lower)Top)as(Switch&Te&J).
assert(Pass:Yb6 z p bs tx msg fence first).
{ exact(YeL z op p _ _ _ _ _(Ya1 z op _ _ _ _ _ E)(proj1 Switch)). }
pose proof(proj1 Tbl)as(hp&old&fresh&warm&H&Al&Lim&_).
change(w2n hp<=scratchStart)in Lim.
assert(Placed:Ydp cacheTag p bs pl rows n bo arr tx log buf msg fence first ws kb X).
{ refine(YKo cacheTag z p hp hp bs pl rows n bo arr tx log buf msg fence first ws kb X H(Hp hp H)Al
(conj(N.le_refl _)Lim)De Be _ Before After _ Bundle).
- intros key I0.
pose proof(proj1(forallb_forall _ _)Y4U key I0)as Pq;apply andb_true_iff in Pq as[Cl B].
rewrite G,(Yap _ _ Cl(Yh guestFn_frame_open,op) (proj1 Mop)B _ _ Open).
cbn[snd];now rewrite Ge.
- intros q _ Bound0;apply Lower;lia. }
assert(Cells:forall i,i<176 ->Yj p m i=Yj z m i).
{ intros i I;unfold Yj;apply Upper;rewrite Yq by lia;lia. }
refine(prologue_pairs p child m size gas(proj1 Mp)Act Link(eq_trans(Cells 96 ltac:(lia))Size)(eq_trans G64 Gas)Fit Cap _).
assert(Eg:globals p=globals entry)by exact(f_equal globals Ep).
assert(Eme:memory p=memory entry)by exact(f_equal memory Ep).
pose proof(Yn _ _ _ _ _ _ Site Re)as Top0.
assert(Mode:Yyq entry child cr m).
{ split;[|exact(conj Order Fresh)].
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,recipient.
split;[exact(Yel p entry _ _ _ _ _ _ _ _ _ _ _ _(eq_sym(f_equal(@Yy _)Ep))(eq_sym(f_equal memaddrs Ep))(eq_sym(f_equal be Ep))Te)|].
split;[rewrite<-Eg,J,Ge;exact Journal|].
split;[unfold Yj;rewrite<-Eme;exact(eq_trans(Cells 16 ltac:(lia))From)|].
split;[unfold Yj;rewrite<-Eme;exact(eq_trans(Cells 32 ltac:(lia))To)|].
assert(Back:forall key,Ycv bs tx msg fence first z key ->Ycv bs tx msg fence first entry key).
{ intros key K0;apply(YgK p entry);[intros Ow;apply Yg7;exact(eq_sym Ep)|exact(YgK z p _ _ _ _ _ key Pass K0)]. }
exact(conj(Back _ Sender)(Back _ Recipient)). }
pose proof(transfer_cells input ctxt s0 k lower entry p cr child m D U P Top0(late_reached _ _ _ _ _ Late Re)
ltac:(unfold YF;rewrite<-Eg;exact Act)Fc ltac:(unfold Yj;rewrite<-Eme;exact Link)Lo Gap Mode Rp Ep)as Keep.
pose proof(proj1(proj2 Fc))as Roof;change(w2n child+280<=2965299200)in Roof.
intros a[->|[->| ->]];apply Keep;rewrite Yq by(change(dimword 64)with 18446744073709551616 in*;lia);lia.
Qed.
End Pins.
End Qdb2.

Module Qdb3.
Import byte.
Import QjA QOL QOk Qiz Qag QoY QMb QDo QuE QvG QLy QhT QaV QpP QdP Qax Qbq Qbg QEh QeC QDX QPG QKq QgZ Qau QaT Qa9 QxE Qca Qbk QaU Qa8 Qc8 QdW QdG QzM Qs5 QN8 QaR Qaq Qaz Qby QmR Qk6 Qas QmE QOE QGf QPw QNc QMc QcA QcZ QiU Qgp QoQ QiT Qkg Qxm QjU QxW QQP Qbp Qux Qdr QOM QPq QON QQ0 QI0 Qtz Qar Qda Qjt QbF QaC QbI QAU Qcd QPv QC1 QRz Qni QRA QRB QRw QRC QhH QaW Quf QNa QOo Qbo QRO QRj Qah Qci QcR QxJ QJk Qaf Qmi Qa3 Qmp Qao QaK QaG Qa2 Qqy Qvu QB2 QFa Qav QyW QSm QjF Qlk Q2q Qqa Qk4 QO1 Q2R.
Import Qs3 QaN QcI MessageFields Qaw Qbn Qa7 QeJ Qa6 Qat QaE QpC Qgl.
Import Qak Qa1.
Import asm.
Import Classical.
Import HostMemory.
Import QME Qhh Qya QQQ QBd QRy QPc QN7 QBY Qef Qb6 QeE QY Qke QQG QIG QEF QQA QSh QyR Qb3 Qan QaJ Qbh QaF Qaj Qu4 Qm5 Qkb QbT Qab QA1 Qai QJ Qac QC7 Qaa QmS QkE QdF QG Qad Qbi Qae.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panProps.
Import Ast.
Import QT QN QU QaD QbL QTP Qvk QTX QUe QTY QTZ.
Import Base.
Import words alignment.
Import lemmas.
Import panSem.
Import SourceSemantics Parameters.
Import Qap QQ QZ QRW Qog Ql5 Qkl QaP QkQ Qup QnE QjV Qjh QtD QqM QMT Qq7 QFn QxI QAe Qgu QkY QoA QPp QM6 QoU Qj3 QHM.

Import QtD QqM QMT Qq7 QFn QxI QAe Qgu QkY QoA QPp QM6 QoU Qj3 Q37 QdVm Qbsb Qbsa Qa59 QHM QD7 QdZx Qdb1 Qdb2 QdZw.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Definition call_keys:list mlstring:=[strlit "gas";strlit "in_size"].
Local Abbreviation child_body:=(Yh guestFn_start_child).
Local Abbreviation message_site:=Qs3.child_msg_site.
Theorem generic_slots(s x:S)c a ev empty:code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
lreach Ybn s c x ->YN c(strlit "start_child")a ->
exists v,reached Ybn s message_site v/\lreach message_site v c x/\YAS call_keys s v/\globals v=globals s/\
(forall q,(forall off,List.In off[144;152;216] ->q<>(ev+n2w off)%w) ->memory v q=memory s q).
Proof.
intros Code Ev Empty L Here.
destruct message_shape as(S1&S2&N1&N2).
pose proof(reached_root Ybn s)as Root;rewrite begin_generic_shape in L;change(reached Ybn s(Dec(strlit "empty")One(Var Global(strlit "evm_empty")) (Seq YEG(Dec(strlit "msg")One(Yba(strlit "ev")112)YaoX)))s)in Root.
destruct(YlP _ _ _ _ _ _ _ L)as[(-> &_)|(e&Read&_&L1)];[contradiction Here|].
change(FLOOKUP(globals s)(strlit "evm_empty")=Some e)in Read;rewrite Empty in Read;injection Read as<-.
set(y0:=set_var(strlit "empty")(ValWord empty)s)in*.
assert(At:=reached_child _ _ _ _ _ _ Root(dec_run(strlit "empty")One(Var Global(strlit "evm_empty"))_ s(ValWord empty)Empty eq_refl)).
destruct(YeD _ _ _ _ _ L1)as[(-> &_)|[Bad|(y&Clear&L2)]];[contradiction Here|exfalso;exact(YgA _ _ _ _ _ _ Bad Here N2)|].
assert(Local:Ya y0(strlit "empty")empty)by(unfold y0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YcMp y0 y ev empty Code Local Ev Empty Clear)as(G&Foot).
assert(AtY:=reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Clear)).
destruct(YlP _ _ _ _ _ _ _ L2)as[(-> &_)|(vm&V&_&L3)];[contradiction Here|].
destruct(QiG.YQU _ _ _ V)as([msg] & ->).
set(u:=set_var(strlit "msg")(ValWord msg)y)in*.
pose proof(reached_child _ _ _ _ _ _ AtY(dec_run(strlit "msg")One(Yba(strlit "ev")112)_ y(ValWord msg)V eq_refl))as Du.
change(lreach(Seq YUt(snd YxF))u c x)in L3.
destruct(YeD _ _ _ _ _ L3)as[(-> &_)|[Bad|(mid&Guard&L4)]];[contradiction Here|exfalso;exact(YgA _ _ _ _ _ _ Bad Here N1)|].
destruct(Yaoz _ _ Guard)as(-> &_).
pose proof(reached_child _ _ _ _ _ _ Du(seq_right_run _ _ _ _ Guard))as Dr.
change(reached Ybn s(snd YxF)u)in Dr;rewrite S1 in L4,Dr.
destruct(YlP _ _ _ _ _ _ _ L4)as[(-> &_)|(cd&Vc&Sc&L5)];[contradiction Here|].
pose proof(reached_child _ _ _ _ _ _ Dr(dec_run _ _ _ _ _ _ Vc Sc))as Dt.
rewrite S2 in L5,Dt.
set(w0:=set_var(strlit "call_data")cd u)in*.
assert(C0:code w0=Yi)by exact(YP _ _ Code _ _ Dt).
destruct(lexical_marker w0 x(strlit "child_mark")(strlit "scratch_mark")(strlit "scratch_ptr")_ c a(strlit "start_child")C0 ltac:(vm_compute;reflexivity)ltac:(intro Bad;discriminate Bad)L5 Here)as(v1&w1&_&E1&L6&R6).
assert(C1:code w1=Yi)by(rewrite E1;exact C0).
destruct(lexical_marker w1 x(strlit "child_mem_mark")(strlit "frame_mem_mark")(strlit "frame_mem_ptr")_ c a(strlit "start_child")C1 ltac:(vm_compute;reflexivity)ltac:(intro Bad;discriminate Bad)L6 Here)as(v2&w2&_&E2&L7&R7).
exists w2;split;[exact(Yn _ _ _ _ _ _ Dt(Yn _ _ _ _ _ _ R6 R7))|split;[exact L7|]].
split;[|split].
- intros key Member.
assert(Other:framed key YEG=true/\key<>strlit "msg" /\key<>strlit "empty" /\key<>strlit "call_data" /\key<>strlit "child_mark" /\key<>strlit "child_mem_mark").
{ destruct Member as[<-|[<-|[]]];repeat split;discriminate||reflexivity. }
destruct Other as(Fk&K1&K2&K3&K4&K5).
rewrite E2,E1;unfold w0,u;cbn[set_var set_locals locals dec_clock set_clock];rewrite !FLOOKUP_UPDATE.
do 4(destruct(decide _)as[Bad|];[congruence|]).
rewrite(Ybk key YEG Fk y0 y None Clear Logic.I).
unfold y0;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- rewrite E2,E1;exact G.
- intros q Away;rewrite E2,E1;exact(Foot q Away).
Qed.
Theorem message_sizes(v x:S)c a ev sp fp:
mapped v ->FLOOKUP(globals v)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals v)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals v)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
w2n fp<=w2n sp ->w2n sp<=w2n ev ->YH ev ->
lreach message_site v c x ->YN c(strlit "start_child")a ->
forall g0 n0,Ya v(strlit "gas")g0 ->Ya v(strlit "in_size")n0 ->
exists m,Ya x(strlit "cm")m/\Yj x m 40=panSem.Word g0/\Yj x m 96=panSem.Word n0.
Proof.
intros M E Sp Fp Ord Side Fr L Here g0 n0 G0 N0.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
pose proof(Yac _ _ _ _ L)as Visit.
unfold Qs3.child_msg_site,Ybn in L;rewrite Yaox in L.
destruct(YgU _ _ _ _ _ _ _ _ L)as[(-> &_)|(b&ls&rt&val&t&Entry&Body&Shape&Ty&Tail)].
{ cbn in Here;destruct Here as[E0 _];discriminate E0. }
pose proof Entry as(vs&Args&Fn&_);rewrite(proj1 M)in Fn.
destruct(YJa(dec_clock v)vs b ls rt Fn)as(-> &gas&bank&Typed).
set(en:=set_locals ls(dec_clock v))in*.
destruct(YP7 en t fp sp val(proj1 M)Sp Fp Ord Body)as(m& -> &Low&High&Globals).
unfold launch_tail in Tail.
destruct(YeD _ _ _ _ _ Tail)as[(-> &_)|[In|(z&_&In)]].
{ contradiction Here. }
2:{ exfalso;refine(YgA(strlit "start_child")_ _ _ _ _ In Here _);reflexivity. }
destruct(plain_call(Some(None,None)) (strlit "start_child")_ _ _ _ Logic.I In)as(-> & ->).
exists m;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
pose proof(YhAW v vs ls rt g0 G0 Args Fn)as G1.
pose proof(YlCA v vs ls rt n0 N0 Args Fn)as N1.
pose proof(proj1(proj2 Typed))as Value;unfold Ya in G1,Value;fold en in G1;rewrite G1 in Value;injection Value as<-.
destruct(YhAV en t fp sp g0 bank(ValWord m)(proj1 M)Sp Fp Ord Typed Body)as(m1& [= <-] &C40&_).
pose proof Typed as(_&_&_&_&tr&st&ds&Tr&_).
destruct(Yaou en t fp sp g0 bank n0 tr(ValWord m)(proj1 M)Sp Fp Ord Typed N1 Tr Body)as(m2& [= <-] &C96&_).
exact(conj C40 C96).
Qed.
Lemma start_one_pairs(e:S):code e=Yi ->Ya e(strlit "kind")(n2w 1) ->
(reached child_body e YfE(Yju e) ->pairs_ok YfE(Yju e)) ->pairs_ok child_body e.
Proof.
intros C K All.
refine(pairs_lexical[strlit "frame_start"]child_body e C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
assert(St:start_calls c=true).
{ refine(Yw4 _ _ _ _ Here _);unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f;vm_compute;reflexivity. }
destruct(start_walk e x c L St)as[(In&_)|(z&Run&_&Rz&In)].
{ contradiction(prelude_no_call e x c f args K In Here). }
rewrite(proj1(Yap2 e K))in Run;injection Run as<-.
pose proof(YbK _ _ _ _ _ _ _ _ _(Yac _ _ _ _ In)Here En)as Rb.
intros d Rd;exact(All Rz d(Yn _ _ _ _ _ _ Rb Rd)).
Qed.
Theorem generic_pairs(g:S)ev rec sp size gas:mapped g ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->
Ybh g ->Y8 g ->YH ev ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->
Ya g(strlit "gas")gas ->Ya g(strlit "in_size")size ->
(forall z m,reached Ybn g YfE z ->generic_open g z m ev rec ->Yj z m 40=panSem.Word gas ->Yj z m 96=panSem.Word size ->pairs_ok YfE z) ->
pairs_ok Ybn g.
Proof.
intros M Ev Cur Em Ar Fr Sp Side Gas Size All.
pose proof Em as(empty&Empty).
pose proof Ar as(hp&fp&sp0& (Hp&Fp&Sp0) &Ord).
rewrite Sp in Sp0;injection Sp0 as<-.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
pose proof(proj1 Fr)as Floor.
refine(pairs_lexical[strlit "start_child"]Ybn g(proj1 M)ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(generic_walk g x c args ev empty(proj1 M)Ev Empty L Here)as(v&Rv&Lv&Slots&Gv&Foot).
pose proof(path_mapped _ _ _ _ M Rv)as Mv.
 
destruct(generic_slots g x c args ev empty(proj1 M)Ev Empty L Here)as(v2&Rv2&Lv2&Slots2&Gv2&_).
destruct(message_sizes v2 x c args ev sp fp(path_mapped _ _ _ _ M Rv2)ltac:(rewrite Gv2;exact Ev)ltac:(rewrite Gv2;exact Sp)ltac:(rewrite Gv2;exact Fp)ltac:(exact(proj1(proj2(proj2(proj2 Ord)))))Side Fr Lv2 Here gas size
ltac:(unfold Ya;rewrite Slots2 by(left;reflexivity);exact Gas)ltac:(unfold Ya;rewrite Slots2 by(right;left;reflexivity);exact Size))as(m' &Cm' &C40&C96).
pose proof Ord as(_&Fl&Lo&Hi&_).
destruct(message_walk v x c args ev sp fp Mv ltac:(rewrite Gv;exact Ev)ltac:(rewrite Gv;exact Sp)ltac:(rewrite Gv;exact Fp)Hi Side Fr Lv Here)
as(m&Rx&_&Ea&Cm&Low&High&Gx&Addr&Quiet& (Dm0&Dm) &Keep).
unfold Ya in Cm',Cm;rewrite Cm in Cm';injection Cm' as<-.
pose proof(path_mapped _ _ _ _ Mv Rx)as Mx.
destruct(child_binding_call x args b ls rt m Mx Cm Ea En)as(-> &Ce&Ke&Se).
set(e:=set_locals ls(dec_clock x))in*.
pose proof(Yn _ _ _ _ _ _ Rv(YbK _ _ _ _ _ _ _ _ _ Rx Here En))as Re.
apply start_one_pairs;[exact(proj1 Mx)|exact Ke|intro Rz].
refine(All _ m(Yn _ _ _ _ _ _ Re Rz)_ C40 C96).
assert(Loc:forall key,key<>strlit "csnap" ->FLOOKUP(locals(Yju e))key=FLOOKUP(locals e)key).
{ intros key Ne;unfold Yju;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[congruence|reflexivity]. }
assert(Glob:globals(Yju e)=globals g|+ (strlit "scratch_ptr",ValWord m))by(change(globals x=globals g|+ (strlit "scratch_ptr",ValWord m));rewrite Gx,Gv;reflexivity).
assert(Gother:forall key,key<>strlit "scratch_ptr" ->FLOOKUP(globals(Yju e))key=FLOOKUP(globals g)key).
{ intros key Ne;rewrite Glob,FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[congruence|reflexivity]. }
split;[exact Mx|].
split;[unfold Ya;rewrite Loc by discriminate;exact Ce|].
split;[unfold Ya;rewrite Loc by discriminate;exact Ke|].
split.
{ intros key I;destruct(classic(key=strlit "csnap"))as[->|Ne].
- exists(n2w 0);unfold Ya,Yju;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- destruct I as[<-|I];[congruence|destruct(Se key I)as(w&W);exists w;unfold Ya;rewrite(Loc key Ne);exact W]. }
split;[rewrite Gother by discriminate;exact Ev|].
split;[rewrite Gother by discriminate;exact Cur|].
split.
{ exists hp,fp,m;split.
- split;[rewrite Gother by discriminate;exact Hp|split;[rewrite Gother by discriminate;exact Fp|rewrite Glob,FLOOKUP_UPDATE;reflexivity]].
- destruct Ord as(B1&B2&B3&B4&B5&H&F&_).
assert(Align:aligned 3 m=true).
{ apply YLF;rewrite<-(proj2 Mx);exact Dm0. }
unfold YbI;repeat split;assumption||lia. }
split;[exists empty;rewrite Gother by discriminate;exact Empty|].
split;[rewrite Glob,FLOOKUP_UPDATE;reflexivity|].
split;[change(dimword 64)with 18446744073709551616;lia|split;[lia|]].
split;[exact Dm|].
split.
{ intro Q;exact(Quiet(YdF0 g v Q(fun k I=>Slots k(or_intror(or_intror I))))). }
split.
{ intros a0 b0 A B;apply Addr;unfold Ya;rewrite Slots by(unfold YgNN;cbn;auto);assumption. }
split;[exact Gother|].
intros q Small;change(memory x q=memory g q);rewrite Keep by(left;lia);apply Foot.
intros off I E;apply(f_equal w2n)in E;rewrite Yq in E by(change(dimword 64)with 18446744073709551616;cbn in I;intuition lia);lia.
Qed.
Section Pins.
Context(cacheTag:Ygu).
Theorem generic_paid_pairs ws kb X input ctxt s0 k lower(g:S)ev rec sp bs pl rows n bo arr tx log buf msg fence first sender recipient size gas:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start Ybn g ->late_run lower Ybn g ->
Ya9 start ws ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->
Ybh g ->Y8 g ->YH ev ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->
Ydp cacheTag g bs pl rows n bo arr tx log buf msg fence first ws kb X ->
Ybu g bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals g)(strlit "journal")=Some(ValWord log) ->
Ya g(strlit "caller")sender ->Ya g(strlit "to")recipient ->
Ycv bs tx msg fence first g sender ->Ycv bs tx msg fence first g recipient ->
Ya g(strlit "gas")gas ->Ya g(strlit "in_size")size ->w2n size<=2^32 ->w2n gas<=30002500 ->
pairs_ok Ybn g.
Proof.
intros D start builder U P Site Late Work Before After Ev Cur Em Ar Fr Sp Side Bundle Tbl Journal Caller To Sender Recipient Gas Size Fit Cap.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Site)as M.
refine(generic_pairs g ev rec sp size gas M Ev Cur Em Ar Fr Sp Side Gas Size _).
intros z m R(Mz&Cm&Kd&Sc&Ez&Cz&Az&Emz&Pz&Room&Low&Dm&_&Addr&Gother&Keep)C40 C96.
assert(Dz:memaddrs z=memaddrs g)by exact(YbD _ _ _ _ R).
assert(Bz:be z=be g)by exact(reached_byte_order _ _ _ _ R).
destruct(low_frame cacheTag g z bs pl rows n bo arr tx log buf msg fence first ws kb X Dz Bz Gother Keep Before After Tbl Bundle)as(Tz&Bdz&Pass).
destruct(Addr sender recipient Caller To)as(Cs&Cr).
exact(open_site_pairs cacheTag ws kb X input ctxt s0 k lower z m(n2w 1)ev rec bs pl rows n bo arr tx log buf msg fence first sender recipient size gas
D U P(Yn _ _ _ _ _ _ Site R)(late_reached _ _ _ _ _ Late R)Work Before After Cm Kd Sc Ez Cz Az Emz Fr Pz Room Low Bdz Tz
ltac:(rewrite Gother by discriminate;exact Journal)Cs Cr
(YgK g z _ _ _ _ _ sender Pass Sender)(YgK g z _ _ _ _ _ recipient Pass Recipient)C96 C40 Fit Cap).
Qed.
End Pins.
End Qdb3.

Module Qdb4.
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
Import alignment.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import Parameters SourceSemantics.
Import HostMemory.

Import Qxg QNP Qb8 QPN QOO QmS Qbi QiE QcXt QdTV.

Import Qmw QCx Q0T QSF Qa6.

Import QOu Qux Q5h QPx QxQ Qh7 QbU Qbh Qf5 QjE Qcu Qbw QcXo QDv Qvu Qi8 Qkl Qad Qae QdZ QC2 Q2y QOr QaD QlW Qch Qsk QzX QjP Qka QkQ Qqa Qkd Qau QCd QaN QfW QcRP QRT QnE QcV3 QQ2 QaA QUv Qbbf QcLh QcLf QcLg Qnk QgL QcRI QcRA QcV5 QcV6 QRU QkE.

Import QcXb QbJ QYG Qya QeE QEF QcMh Qsz QbT Qe8 QcRN QcV8 QcOa QhT Qas QcXc QdT0 QdSz QdSv QdSw QdSt QdSo QdSy QdSx QyK QcOK Q8J QcLQ Qk6 Qbr QcV7 QcOL QcOO QcOb QcNR QcMY QBY QdT1 QdT2 QZ1 Qhh QBd QH6 QNC QY QU QcMT QVy QDW QaU QgF QQ1 Qbq Qsu Quo Qrk Qcg Qcd QcOg QcR5 QcXd Q7G QcXg Qni QcQx QuE Qe7 QpV Qto QfY Qkv Qfb Qb3 Qan QnZ Qbe Qap QaF QaC QbB Qa4 QaL Qab QjZ QqG Qag QvG QoY Qxh Qwq Qwp Qv4 Qwv QBi Qjf Qiv Qe4 QlZ Qaa Qpu QjT Qj1 QkC Qmh QT QaI Qzx Qwi Qct Qgd QeI.

Import QdX QBH QzY Qid Quq QfJ Qef Qb6 Qar Qet QcA QaJ QaX Qb4 QbY QbM Qaj QQ QbP Qkz Qai QJ Qac Qfy QAL QwE Qie Qia QhH Qs6 QxL QeN Qmc QaR QN QG Qd8 QnI QtX Qav Qee Qaf Qao QKx QC1 Qdr QlF QaW Qly Qus QpW QcOH Qkb Qke QyR QC7 Q6A Qaz Quf Qax Qa2 QcR QdSW QdSZ QdSh QdT4 Qo6 QXb Q21 QjF Qlk QbF QdT3 QdTC QdTZ QdTa QdF Q4c QmR Q7r QM1 QJd QD5 QjV Qjh Qel Qbg Qwn QyW QyO QEu QU4.
Open Scope N_scope.
Import ListNotations.
Import Q5w QcaL QcaD QbsD Qxg Qff Qgn QId QdZx QdaJ QdZw.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Section TrackCache.
Context(cacheTag:Ygu).
Theorem paid_pairs input ctxt s0 k lower(s u h:S)op ev rec tail root stack l bs pl rows n bo arr tx log buf msg fence first ws kb X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->reached YA s(Yh(Yaz op))h ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(YA,s)=(None,u) ->lower<=clock u ->(op=241 \/op=242) ->Yl h=Yl s ->
Ya9 start ws ->w2n(YE bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
mapped s ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->
let Layout:=fun x=>Ydp cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in
Layout s ->Yad s ev ->Y8 s ->
let builder:=BuilderKeyBuffer buf in
YfY s bs pl rows n bo arr tx log builder msg fence first ->Ybg s ev msg ->
YbT s msg 152 ->YbT s msg 160 ->
YcB bs tx msg fence first s ev ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->YDS s tx ->
Ydy s ev ->spendable s ev<=30000002 ->
(forall g sp sender recipient size gas,
reached QG.entry_call start Ybn g ->(forall r t,evaluate(Ybn,g)=(r,t) ->lower<=clock t) ->
FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->
Ybh g ->Y8 g ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->
Layout g ->Ybu g bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals g)(strlit "journal")=Some(ValWord log) ->
Ya g(strlit "caller")sender ->Ya g(strlit "to")recipient ->
Ycv bs tx msg fence first g sender ->Ycv bs tx msg fence first g recipient ->
Ya g(strlit "gas")gas ->Ya g(strlit "in_size")size ->w2n size<=2^32 ->w2n gas<=30002500 ->
pairs_ok Ybn g) ->
pairs_ok(Yh(Yaz op))h.
Proof.
intros D start Site Hit U P Body Low Op Eq Work KeyGap Before After Ms N Inv Layout Seed Buf Arena builder Lay Links W1 W2 Targ Journal Lk Al Cap Leaf.
pose proof(proj1 Inv)as Ex.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
pose proof(f_equal(@Yy HostMemory.HostMemory)Eq:Yy h=Yy s)as MG.
pose proof(YUT cacheTag s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Seed)as RM.
set(f0:=Yaz op)in*.
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)
by(unfold f0;destruct Op as[->| ->];[left|right];reflexivity).
refine(pairs_lexical[strlit "generic_call"](Yh f0)h(proj1 Mh)_ _).
{ destruct Kind as[->| ->];vm_compute;reflexivity. }
intros f c caller args b ls rt Nm L Here Enter.
unfold named in Nm;cbn[existsb]in Nm;apply orb_true_iff in Nm as[Nm|Nm];[|discriminate Nm];apply bool_decide_spec in Nm;subst f.
destruct(paid_inputs op start s h ev rec c caller args b ls rt Op(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D))(Yn _ _ _ _ _ _ Site Hit)Eq Fr Gap Ex Buf Arena Al Cap
(Yifa input ctxt s0 k lower s u h op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Hit Body Low Op Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ)
(fun o node a0 Here0=>YiYg o input ctxt s0 k lower s u h op ev rec bs pl rows n bo arr tx log builder msg fence first node(strlit "get_account")a0
D U P Site Hit Body Low Op Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ(or_intror(or_introl eq_refl))ltac:(discriminate 1)Here0)
L Here Enter)as(size&gas&Gas&Size&Fit&Few).
destruct(paid_site op h c caller args b ls rt Op Mh L Here Enter)as(-> &tgt&v&pre&Path&Prefix&Data&Same0&Args).
set(en:=set_locals ls(dec_clock caller))in*.
assert(Reach:reached(Yh f0)h Ybn en)by exact(YbK _ _ _ _ _ _ _ _ _(Yac _ _ _ _ L)Here Enter).
pose proof(Yn _ _ _ _ _ _ Hit Reach)as At.
assert(Pfx:forall h1 pre1,reached YA s(Yh f0)h1 ->Yl h1=Yl s ->evaluate(before_mark YbX(Yh f0),h1)=(None,pre1) ->
rjbL h1 ev rec pre1/\Layout pre1/\Ybu pre1 bs pl rows n bo arr tx log builder msg fence first).
{ intros h1 pre1 Hit1 Eq1 Run1.
pose proof(f_equal(@Yy HostMemory.HostMemory)Eq1:Yy h1=Yy s)as MG1.
assert(Ah:Y8 h1)by(unfold Y8,YaL;rewrite(f_equal snd MG1:globals h1=globals s);exact Arena).
pose proof(prefix_call cacheTag input ctxt s0 k lower s u h1 op ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X
D Site Hit1 U P Body Low Op Eq1 Work KeyGap Before After Ms Fr Gap Ex Seed Buf Arena RM Lay Links W1 W2 Targ)as Wr.
destruct(paid_links_prefix cacheTag h1 ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X f0 pre1 None Kind
(path_mapped _ _ _ _ Ms Hit1)Fr Gap(Yer s h1 ev rec MG1 Ex)Before After
(Yen s h1 ev MG1 Buf)Ah
(pinned_frame cacheTag s h1 bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Eq1 Seed)
Wr(Yl4f s h1 tx Lk MG1(f_equal(@memaddrs 64 _)Eq1)(f_equal(@be 64 _)Eq1))Run1 Logic.I)as(Live&Q&_&_&LkP).
destruct(Yl5A input ctxt s0 k lower s u h1 op ev rec bs pl rows n bo arr tx log builder msg fence first pre1
D U P Site Hit1 Body Low Op(path_mapped _ _ _ _ Ms Hit1)Eq1 Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ Journal Run1)as(_&Ix1&_).
exact(conj Live(conj Q(Yl4i cacheTag pre1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q Ix1 LkP))). }
destruct(Pfx h pre Hit Eq Prefix)as(Live&Q&_).
assert(Time:lower<=clock pre).
{ destruct(evaluate(tgt,v))as[flag last]eqn:E.
pose proof(Ya6 _ _ _ _ _ _ _ _(Yn _ _ _ _ _ _ Hit(cut_path_reaches _ _ _ _ _ Path))Body E)as T.
pose proof(evaluate_clock _ _ _ _ E)as Final.
destruct(YAY _ _ _ _ _ Path)as(w&RunW&Lw).
rewrite Prefix in RunW;injection RunW as<-;lia. }
destruct(Yl5B input ctxt s0 k lower s u op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Op Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ Journal
(fun h1 Hit1 Eq1 pre1 Run1 _=>ex_intro _ bs(ex_intro _ pl(ex_intro _ rows(ex_intro _ n(ex_intro _ bo(ex_intro _ arr(ex_intro _ tx(ex_intro _ log
(ex_intro _ builder(ex_intro _ msg(ex_intro _ fence(ex_intro _ first(proj2(proj2(Pfx h1 pre1 Hit1 Eq1 Run1)))))))))))))))
h Hit Eq pre Prefix Time)as(Tables&Log&Key).
pose proof(eq_trans Same0(eq_sym Data):Yy en=Yy pre)as Same.

assert(Ev:YF h ev)by(unfold YF;rewrite(f_equal(@globals _ _)Eq:globals h=globals s);exact(proj1(proj1 Ex))).
destruct(YXM h pre v en ev f0 tgt bs tx msg fence first Kind Mh Fr Ev Path Data Args Key)
as(sender&recipient&From&Toward&Sender&Recipient).
destruct(evaluate_invariants _ _ _ _ Prefix)as(D0&_&B&_).
assert(Dom:memaddrs en=memaddrs pre)by(rewrite D0;exact(YbD _ _ _ _ Reach)).
assert(Byte:be en=be pre)by(rewrite B;exact(reached_byte_order _ _ _ _ Reach)).
assert(Pass:forall addr,Ycv bs tx msg fence first pre addr ->Ycv bs tx msg fence first en addr).
{ intros addr[K|K];[now left|right].
refine(Yb9 pre en bs tx msg fence first addr _ K).
intros owns R.
refine(YiS pre en bs tx msg fence first owns R _ _ _ _).
- exact Dom.
- exact Byte.
- intros key _;now rewrite(f_equal snd Same:globals en=globals pre).
- intros q _;now rewrite(f_equal fst Same:memory en=memory pre). }
pose proof Live as((Exp&_) &_&Ga).
pose proof(Yer pre en ev rec Same Exp)as St.
pose proof St as((Aev&Cur&Em&Pl) &_).
destruct Pl as(b0&sp0&cap&fp&top&_&_&_&_&_&_&_&Sp&_&_&_&Top).
refine(Leaf en top sender recipient size gas(Yn _ _ _ _ _ _ Site At)_ Aev Cur Em _ Sp Top _
(Yel pre en _ _ _ _ _ _ _ _ _ _ _ _ Same Dom Byte Tables)_ From Toward(Pass _ Sender)(Pass _ Recipient)Gas Size Fit Few).
- intros r z Rn;exact(N.le_trans _ _ _ Low(Ya6 _ _ _ _ _ _ _ _ At Body Rn)).
- unfold Y8,YaL;rewrite(f_equal snd Same:globals en=globals pre);exact Ga.
- refine(Yyp cacheTag pre en bs pl rows n bo arr tx log buf msg fence first ws kb X Before After _ Q).
refine(conj(f_equal snd Same)(conj Dom(conj Byte _)));intros;now rewrite(f_equal fst Same:memory en=memory pre).
- now rewrite(f_equal snd Same:globals en=globals pre).
Qed.
End TrackCache.
End Qdb4.

Module Qdb5.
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
Import SourceSemantics.
Import ffi.
Import Base.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import pan_commonProps.


Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QuE Qdr QpV Qto Qef Qb6 Qkv Qfb Qb3 Qet QnZ Qap QbY QbM QbP QjZ Qkz QqG Qfy QvG QoY Qxh Qwq Qwp Qv4 Qwv QBi QlZ QhH QnI Qpu QjT Qmh.


Import Qzx Qwi.

Import Qgd QeI QdF QdX Qlk QjF Qo6 QBH Qv8 QlD QrG QfT Qm7 Qia QrH.
Import BBCopy QaM.
Import Qaa Qac Qe7 Qvd Qr3 QuN QrT Qfn QaA QeC QfY QiF Qdg Qar Qb8 QhB Qd1 QU QdC Qh0 Qan QaJ QaX Qbe QaF QoH Qa4 QQ QaL Qcm Qai Qcu Qer Qew QdK QJ Qag QtQ QuG Qra Qov Qmq Qp7 Qjf Qiv Qso Qlg QqW QuQ Qu8 Qtx Qj1 QkC QkK QcJ Qcf Qcy QaR QN QhQ QG Qba Qaz Qct QtO Qe4 Qsv QfA Qq6 QdD Qie QrS Qlq QuV QrB Qae Qaj QjL Qga Qhl QbB Qab QT QaI Qrz QqX Qvj QuK Qvi QpS QuH QrU QaC Qr9 Qvm QcO Qkt QkO.




Import Qae Qap QiP QfN Qu6 Qma Qj6 Qji.


Import Qa2 QgC QeC Qa0 Qeg Qcx Qd1 QaD QkG QbH QaY QkB QbC Qk8 Qix Qnm QlQ Qh0 Qct QmT Qpk QmO QcJ Qkq Qqc QuU QdD Qwu Qwx Qq9 Qy1 QyT QoM QlB Qpj Qw6 QyF QAj QwA Qlg Qv0 Qlq QsR QkO QuI Quv Qur Qut QxM QaM Qaz Qrf Qtq QsA Qtg QaC Qtp Qtu QsY Qsf Qtk QoP Qtj.

Import Qtt.

Import QU.



Import Qbm.

Import Qbe Qnt Qcz QcO QlT Qo3 Qlc QkM Qi7 QiR Qnz Qlx QdL QgF Qcg QdB Qng QpA Qad Qme Qrn Qbj QoC Qpz Qan QrK Qi4 QiF QfY Qba Qqj Qfv Qse Qcu Qok QbB Qc4 Qa4 Qak Qi5 Qju Qne QcL Qcd QcE Qbk Qa9 QaB Qmz QcQ Qdm QaT Qkv QfV Qtd QjL Qga.

Import QrL QY QT Qah QbZ Qda Qci QdO Qd9 Qd3 Qce Qjt QZ QlN QjU QaF QmU QqQ Qiy QoB Qq5 QbI QaU QbT QaL Qns Qdk Qk1 Qab QaE Qbn QgI Qpo Qer Qj4 QdG QpQ Qew QqT Qeh Qj3 Qaf QdK Ql9 Qiu Qb7 QmD Qcy Qaa Qat QkT Qp3 QlL Qgy Qjy Qq0 Qam Qay QjH Qe7 Qk0 Qjj QtI Qdg Qau Qb3 Qs2 Qua QjM QvK Qu7 QpI Qil Qjk Quk Qvh Qvc QtU QvM QvO QvR Qrt.
Import QrQ Qe4 QtJ QoF QnX QhA QoI BBPc QrY BBJump BBSwap Qr8 Qsa Qsb Qrv Qqk BBCopy QqV QfA Qff Qcf Qh9 QkA QvY QvZ.
Import Qxc Qzp Qv5 Qwa Qv1 Qm8 QkR Qny Qt5 Qnp Qn2 Qhl Qyt Qcn Qmh QwU Qik Qln QnW Qax QcR Qo6 QeM QeO Qfm QiJ Qij Qde Qh3 Qdh QpG Qcm QAc Qzy QBq QAl QAg QBm Qyv QjF Qlk QzY Qdr Qid QfJ Qef Qb6 Qar Qet QcA QaJ QaX Qb4 QbY QbM Qaj QQ QbP Qkz Qai QJ Qac Qfy QAL QwE Qie Qia QhH Qs6 QxL QeN Qmc QaR QN QG Qd8 QnI QtX Qav QmR Qas QyB Qee QlF Qly Qus QdX QdH Qk6 QaV Qzq QyO Qf5 Quq Qb8 QiE QbF QdF QEu QId QD7.
Open Scope N_scope.
Import Qff Qgn QZx QdZx Qdb3 Qdb4 QdZw.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem paid_round_pairs op input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
YqU start x bs pl rows n bo arr tx log buf msg fence first floor ->
(forall ev rec tail,YaK x ev rec tail ->YkZ bs tx msg fence first x ev) ->
reached QG.entry_call start YA s ->Yl s=Yl x ->
late_run lower YA s ->fst(evaluate(YA,s))=None ->
(forall ev,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Ydy s ev/\spendable s ev<=30000002) ->(op=241 \/op=242) ->
reached YA s(Yh(Yaz op))h ->Yl h=Yl s ->pairs_ok(Yh(Yaz op))h.
Proof.
intros D start U Prior(Geo&Bank&Keys& (Full&Stack&Owned&Order) &Journal0&Store)Target Site Begin Late Done Meter Op Hit Eq.
pose proof Bank as(ev&rec&tail&root&stack&Exec&Nest&Spill&_&_&Bf&_).
pose proof Journal0 as(Runtime0&_&Before&After& (e&rr&aa&ak&_&_&_&L0) &Core0&Links0&Names0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
assert(Eg:globals s=globals x)by exact(f_equal(@globals 64 _)Begin).
assert(Em:memory s=memory x)by exact(f_equal(@memory 64 _)Begin).
pose proof L0 as(Start0&Runtime1& (hq&Rows0) &Child0).
pose proof(proj1 Exec)as(Ev&Cur&_).
assert(e=ev)as ->by(pose proof(proj1 Start0)as E0;unfold YF in E0,Ev;rewrite E0 in Ev;now injection Ev).
assert(rr=rec)as ->by(pose proof(proj1(proj2 Start0))as E0;rewrite E0 in Cur;now injection Cur).
assert(Chain:YaK x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(Yhg x s root stack ev rec tail l Nest(f_equal(@Yy _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:Yad s ev)by(change(Yad(Yl s)ev);rewrite Begin;exact Bf).
pose proof(Yh2 bs pl rows n bo arr tx log buf msg fence first x s _ Begin(Store ev rec tail Chain))as Old.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YfT bs tx msg fence first x s ev Begin(Target ev rec tail Chain))as Ta.
pose proof(Yia start x bs tx msg fence first Full Stack Owned)as(AllRes&Logs).
pose proof(Yko x s bs tx msg fence first _ Em Eg(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.
 
assert(Runtime:Yam s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(YpJ s bs pl rows n bo arr tx log buf msg fence first _ Old). }
assert(Core:YoK s)by exact(Yqz x s Begin Core0).
assert(Links:Yaw s)by exact(Yce x s Begin Links0).
pose proof Runtime as(hp&old&fresh&warm&Ptr&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(Yk5 input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D Site(Yh7 s _ _ _ _ _ _ _ _ _ _ _ _ Runtime Core))as Layout.
assert(Ca:YaK s ev rec tail).
{ unfold YaK;rewrite Eg;exact(conj Ev(conj Cur(Yip x s ev rec _ Em Spill))). }
assert(Reads:YbW s bs tx).
{ destruct Core as(b1&t1&B1&T1&_&Rd);rewrite Bs in B1;injection B1 as<-;rewrite Ts in T1;injection T1 as<-;exact Rd. }
destruct(Links bs tx Bs Ts)as(Tf&Tl&_).
assert(Indexed:Ybu s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(conj Runtime(conj Reads(conj Tf Tl))).
assert(Jn:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite Eg;exact(proj1 Names0)).
assert(Ls:YgT s ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak).
{ exact(Yil x s ev rec _ _ _ _ _ _ _ _ _ _ _ _ _ _ Begin L0). }
 
destruct(Yjt input ctxt s0 k s D Site)as(block&kb&_&_&_&Key&_).
destruct(YmF input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)
as(_&ws&prior&_&Work&_&_&_&Cache&_).
assert(OwnerS:exists own,Y7 s bs tx msg fence first own/\
forall p r,List.In(p,r)(cons(ev,rec)tail) ->forall b len,YcI s p b len ->own b len/\w2n msg+176<=w2n b).
{ destruct Owned as(regions&Owner&All).
exists regions;split;[exact(Ya1 x s bs tx msg fence first Begin regions Owner)|].
intros p r I b len Item.
change(YcI(Yl s)p b len)in Item;rewrite Begin in Item.
exact(conj(All ev rec tail Chain p r I b len Item)(Stack ev rec tail Chain p r I b len Item)). }
destruct(YIT s bs pl rows n bo arr tx log buf msg fence first _ ws prior kb Old OwnerS Res ltac:(lia)Cache)
as(Reg0&item&address&inner&Place&Gaps&Loc&High&Rows&Sep).
destruct(evaluate(YA,s))as[ow u]eqn:Run;cbn[fst]in Done;subst ow.
destruct(Meter ev(eq_trans(f_equal(fun m=>FLOOKUP m(strlit "ev"))Eg)Ev))as(Al&Cap).
pose proof(Late _ _ Run)as Low.
pose proof(evaluate_clock _ _ _ _ Run)as Less.
assert(Base:base_addr start=n2w sourceBase)by(unfold start;cbn[base_addr set_clock];rewrite(Yae _ _ _ D);reflexivity).
pose proof(YyG start s lower M Base U Prior Site ltac:(lia))as Arena.
pose proof Runtime as(_&_&_&_&_&_&_&Fit0&_).
pose proof(Yy4 input ctxt s0 k s bs tx log D M Site Bs Ts Jn Fit0)as KeyGap.
pose proof Ls as(_&_&Child&Wl).
pose proof(Ybp s ev 168)as C1;pose proof(Ybp s msg 152)as C2.
destruct(Child)as(floor0&Access).
destruct(YCf s floor0 ev aa ak msg Access Wl)as(W1&W2).
refine(paid_pairs(item,(0,address))input ctxt s0 k lower s u h op ev rec tail root stack l bs pl rows n bo arr tx log buf msg fence first ws kb(YnQ s((ev,rec)::tail))
D Site Hit U Prior Run Low Op Eq Work KeyGap Before After(path_mapped _ _ _ _ M Site)Nest X _ Buf Arena Layout Wl W1 W2 Ta Jn
(Yl4g s _ _ _ _ _ _ _ _ _ _ _ _ Indexed)Al Cap _).
2:{ intros g sp sender recipient size gas Rg Tg Ge Gc Gm Ga Gs Gt Gp Gi Gj Gf Gto K1 K2 Y1 Y2 Y3 Y4.
exact(generic_paid_pairs(item,(0,address))ws kb(YnQ s((ev,rec)::tail))input ctxt s0 k lower g ev rec sp bs pl rows n bo arr tx log buf msg fence first sender recipient size gas
D U Prior Rg Tg Work Before After Ge Gc Gm Ga(proj1(proj1(YaM _ _ _ Nest)))Gs Gt Gp Gi Gj Gf Gto K1 K2 Y1 Y2 Y3 Y4). }
split;[exact Reg0|].
exists item,address,inner.
refine(conj Place(conj Gaps(conj Loc(conj High(conj _(conj Sep(conj eq_refl eq_refl))))))).
unfold Yse;cbn[fst snd];rewrite N.max_0_r;exact Rows.
Qed.
End Qdb5.

Module Qdb6.
Import byte.
Import QjA QOL QOk Qiz Qag QoY QMb QDo QuE QvG QLy QhT QaV QpP QdP Qax Qbq Qbg QEh QeC QDX QPG QKq QgZ Qau QaT Qa9 QxE Qca Qbk QaU Qa8 Qc8 QdW QdG QzM Qs5 QN8 QaR Qaq Qaz Qby QmR Qk6 Qas QmE QOE QGf QPw QNc QMc QcA QcZ QiU Qgp QoQ QiT Qkg Qxm QjU QxW QQP Qbp Qux Qdr QOM QPq QON QQ0 QI0 Qtz Qar Qda Qjt QbF QaC QbI QAU Qcd QPv QC1 QRz Qni QRA QRB QRw QRC QhH QaW Quf QNa QOo Qbo QRO QRj Qah Qci QcR QxJ QJk Qaf Qmi Qa3 Qmp Qao QaK QaG Qa2 Qqy Qvu QB2 QFa Qav QyW QSm QjF Qlk Q2q Qqa Qk4 QO1 Q2R.
Import Qs3 QaN QcI MessageFields Qaw Qbn Qa7 QeJ Qa6 Qat QaE QpC Qgl.
Import Qak Qa1.
Import asm.
Import Classical.
Import HostMemory.
Import QME Qhh Qya QQQ QBd QRy QPc QN7 QBY Qef Qb6 QeE QY Qke QQG QIG QEF QQA QSh QyR Qb3 Qan QaJ Qbh QaF Qaj Qu4 Qm5 Qkb QbT Qab QA1 Qai QJ Qac QC7 Qaa QmS QkE QdF QG Qad Qbi Qae.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panProps.
Import Ast.
Import QT QN QU QaD QbL QTP Qvk QTX QUe QTY QTZ.
Import Base.
Import words alignment.
Import lemmas.
Import panSem.
Import SourceSemantics Parameters.
Import Qap QQ QZ QRW Qog Ql5 Qkl QaP QkQ Qup QnE QjV Qjh QtD QqM QMT Qq7 QFn QxI QAe Qgu QkY QoA QPp QM6 QoU Qj3 QHM.

Import QtD QqM QMT Qq7 QFn QxI QAe Qgu QkY QoA QPp QM6 QoU Qj3 Q37 QdVx Qdb3 QdVm Qbsb Qbsa Qa59 QHM QD7 QdZx Qdb1 Qdb2 QdZw.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Theorem quiet_prologue_pairs(en:S)ev msg n gas:code en=Yi ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->
memaddrs en(ev+n2w 112)%w ->Yj en ev 112=panSem.Word msg ->memaddrs en(msg+n2w 136)%w ->Yiw en msg ->
Yj en msg 96=panSem.Word n ->Yj en ev 64=panSem.Word gas ->w2n n<=2^32 ->w2n gas<=30002500 ->pairs_ok prologue en.
Proof.
intros C Ev D Cell Dm Quiet N G Fit Cap.
refine(prologue_pairs en ev msg n gas C Ev Cell N G Fit Cap _).
intros a _ site f caller args b ls rt o t Name At Here _ _ _;exfalso;destruct Name as[->| ->].
- exact(Yhsu en caller site args ev msg C Ev D Cell Dm Quiet At Here).
- exact(YlCc en caller site args ev msg C Ev D Cell Dm Quiet At Here).
Qed.
Theorem open_quiet_pairs(z:S)m kd ev rec size gas:mapped z ->Ya z(strlit "cm")m ->Ya z(strlit "kind")kd ->YiP z(strlit "csnap"::YfD) ->
FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->
Y8 z ->Ybh z ->YH ev ->FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->w2n m<=w2n ev ->
memaddrs z(m+n2w 136)%w ->Yiw z m ->
Yj z m 96=panSem.Word size ->Yj z m 40=panSem.Word gas ->w2n size<=2^32 ->w2n gas<=30002500 ->pairs_ok YfE z.
Proof.
intros M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Before Dm(flag&Flag&Q)Size Gas Fit Cap.
refine(open_pairs z m kd ev rec M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Before _).
intros p child R(Mp&Act&Fc&Link&Upper&_) (entry&cr&_&_&_&_&_&_&_&_&G64).
assert(D:memaddrs p=memaddrs z)by exact(YbD _ _ _ _ R).
assert(Cells:forall i,i<176 ->Yj p m i=Yj z m i).
{ intros i I;unfold Yj;apply Upper;rewrite Yq by lia;lia. }
refine(quiet_prologue_pairs p child m size gas(proj1 Mp)Act _ Link ltac:(rewrite D;exact Dm)_(eq_trans(Cells 96 ltac:(lia))Size)(eq_trans G64 Gas)Fit Cap).
{ exact(Yg1P p child Mp Fc 112 ltac:(lia)ltac:(reflexivity)). }
exists flag;split;[exact(eq_trans(Cells 136 ltac:(lia))Flag)|].
destruct Q as[->|Q];[now left|right].
rewrite D;refine(eq_trans(quad_same _ _ _ _ _ _ _)Q).
intros j J;rewrite<-WORD_ADD_ASSOC,word_add_n2w;apply Upper;rewrite Yq by lia;lia.
Qed.
Theorem generic_quiet_pairs(g:S)ev rec sp size gas:mapped g ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->
Ybh g ->Y8 g ->YH ev ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->Yl7 g ->
Ya g(strlit "gas")gas ->Ya g(strlit "in_size")size ->w2n size<=2^32 ->w2n gas<=30002500 ->pairs_ok Ybn g.
Proof.
intros M Ev Cur Em Ar Fr Sp Side Q Gas Size Fit Cap.
refine(generic_pairs g ev rec sp size gas M Ev Cur Em Ar Fr Sp Side Gas Size _).
intros z m _(Mz&Cm&Kd&Sc&Ez&Cz&Az&Emz&Pz&Room&Low&Dm&Qz&_)C40 C96.
exact(open_quiet_pairs z m(n2w 1)ev rec size gas Mz Cm Kd Sc Ez Cz Az Emz Fr Pz Room Low Dm(Qz Q)C96 C40 Fit Cap).
Qed.
End Qdb6.

Module Qdb7.
Import byte.
Import QjA QOL QOk Qiz QMb QDo QLy QhT QpP QdP Qbq Qbg QEh QDX QPG QKq QgZ QxE Qca Qa8 Qc8 QdW QzM Qs5 QN8 Qaq Qby QmE QOE QGf QPw QNc QMc QcZ QiU Qgp QoQ QiT Qkg Qxm QxW QQP Qbp QOM QPq QON QQ0 QI0 Qtz QbF QAU QPv QC1 QRz Qni QRA QRB QRw QRC QaW Quf QNa QOo Qbo QRO QRj QxJ QJk Qmi Qa3 Qmp Qao QaK QaG Qqy Qvu QB2.
Import QFa QSm Q2q Qqa Qk4 QO1 Q2R Qs3 QcI MessageFields.
Import Qaw Qa7 QeJ Qa6 QpC Qgl Qa1 QME Qya QQQ QBd QRy QPc QN7 QBY QeE Qke QQG QIG QEF QQA QSh QyR Qu4 Qm5 Qkb QA1 QC7 QbL QTP Qvk QTX QUe QTY QTZ QRW Qog Ql5 QaP QkQ Qup Qjh QtD QqM Qq7 QFn QxI QAe Qgu QkY QoA QPp QM6 QoU Q37 QbK Qiq QQ4 Qdo QfM QJ8 QQH QaN Qbr QbU QfI Qbu Qgs QaZ QuA Qbz QeY QNd QGw QhL QMT QnE Qux Qhh Qxg QNP QM1 Qka Qbh Qf5 Qrk QPN Qwn QDv QOO QmS Qkl Qbi QiE.
Import string.
Import mlstring.
Import panLang.
Import ffi.
Import Base.
Import extra.
Import GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import finite_map alist.
Import panProps.
Import words alignment.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SubmissionModel.
Import pan_commonProps.
Import Classical_Prop.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QuE QpV Qto Qfb QnZ QjZ QqG QvG QoY Qxh Qwq Qwp Qv4 Qwv QBi QlZ Qpu QjT Qzx Qwi Qgd QeI QdF QBH Qv8 QlD QrG QfT Qm7 QrH Qvd Qr3 QuN QrT Qfn QaA Qb8 QhB QdC QoH Qag QtQ QuG Qra Qov Qmq Qp7 Qjf Qiv Qso QqW QuQ Qu8 Qtx Qj1 QkC QkK QhQ QtO Qsv Qq6 QrS QuV QrB QaI Qrz QqX Qvj QuK Qvi QpS QuH QrU Qr9 Qvm Qkt Qae Qap QiP QfN Qu6 Qma Qj6 Qji Qa2 QgC QeC Qa0 Qeg Qcx Qd1 QaD QkG QbH QaY QkB QbC Qk8 Qix Qnm QlQ Qh0 Qct QmT Qpk QmO QcJ Qkq Qqc QuU QdD Qwu Qwx Qq9 Qy1 QyT QoM QlB Qpj Qw6 QyF QAj QwA Qlg Qv0 Qlq QsR QkO QuI Quv Qur Qut QxM QaM Qaz Qrf Qtq QsA Qtg QaC Qtp Qtu QsY Qsf Qtk QoP Qtj Qtt QU Qbm Qbe Qnt Qcz QcO QlT Qo3 Qlc QkM Qi7 QiR Qnz Qlx QdL QgF Qcg QdB Qng QpA Qad Qme Qrn Qbj QoC Qpz Qan QrK Qi4 QiF QfY Qba Qqj Qfv Qse Qcu Qok QbB Qc4 Qa4 Qak Qi5 Qju Qne QcL Qcd QcE Qbk Qa9 QaB Qmz QcQ Qdm QaT Qkv QfV Qtd QjL Qga QrL QY QT Qah QbZ Qda Qci QdO Qd9 Qd3 Qjt QZ QlN QjU QaF QmU QqQ Qiy QoB Qq5 QbI QaU QbT QaL Qns Qdk Qk1 Qab QaE Qbn QgI Qpo Qer Qj4 QdG QpQ Qew QqT Qeh Qj3 Qaf QdK Ql9 Qiu Qb7 QmD Qcy Qaa Qat QkT Qp3 QlL Qgy Qjy Qq0 Qam Qay QjH Qe7 Qk0 Qjj QtI Qdg Qau Qs2 Qua QjM QvK Qu7 QpI Qil Qjk Quk Qvh Qvc QtU QvM QvO QvR Qrt QrQ Qe4 QtJ QoF QnX.
Import QhA QoI BBPc QrY BBJump BBSwap Qr8 Qsa Qsb Qrv Qqk BBCopy QqV QfA Qff Qcf Qh9 QkA.
Import QvY QvZ Qxc Qzp Qv5 Qwa Qv1 Qm8 QkR Qny Qt5 Qnp Qn2 Qhl Qyt Qcn Qmh QwU Qik Qln QnW Qax QcR Qo6 QeM QeO Qfm QiJ Qij Qde Qh3 Qdh QpG Qcm QAc Qzy QBq QAg QBm Qyv QjF Qlk QzY Qdr Qid Quq QfJ Qef Qb6 Qar Qet QcA QaJ QaX Qb4 QbY QbM Qaj QQ QbP Qkz Qai QJ Qac Qfy QAL QwE Qie Qia QhH Qs6 QxL QeN Qmc QaR QN QG Qd8 QnI QtX Qav QmR Qas QyB Qee QlF Qly Qus QdX QdH Qk6 QaV QyO QTH QOr Qk5 QjE Qce QC2 QkE Qb3 QyW QjV QAl Qzq.

Import QHM QD7.
Open Scope N_scope.
Import ListNotations.
Import Q2k QdZx Qdb6 QdaJ QdZw.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation quiet_body b:=(Yh(Yaz(quiet_op b))).
 
Theorem quiet_round_inputs b input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
YqU start x bs pl rows n bo arr tx log buf msg fence first floor ->
reached QG.entry_call start YA s ->Yl s=Yl x ->
late_run lower YA s ->
reached YA s(quiet_body b)h ->Yl h=Yl s ->
(forall c y args p ls rt,lreach(quiet_body b)h c y ->YN c(strlit "generic_call")args ->QJ.entry_call y(strlit "generic_call")args p ls rt ->bounded_inputs(set_locals ls(dec_clock y))) ->
pairs_ok(quiet_body b)h.
Proof.
intros D start U Prior(_&Bank&_)Site Begin Late Hit Eq Inputs.
pose proof Bank as(ev&rec&tail&root&stack&Exec&Nest&_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Eh:Yl h=Yl x)by(rewrite Eq;exact Begin).
assert(Dh:Yy h=Yy x)by exact(f_equal(@Yy _)Eh).
pose proof(Yer x h ev rec Dh Exec)as Ex.
pose proof(Yn _ _ _ _ _ _ Site Hit)as Rh.
pose proof(path_mapped _ _ _ _ M Rh)as Mh.
destruct(YeV h ev rec Ex)as(sp&Sp&_&Side).
pose proof(proj1(proj1 Ex))as Ev.
pose proof(proj1(proj2(proj1 Ex)))as Cur.
destruct(Yl5F b)as(_&_&_&Ok&Kc).
refine(pairs_lexical[strlit "generic_call"](quiet_body b)h(proj1 Mh)_ _).
{ destruct b;vm_compute;reflexivity. }
intros f c y args p ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(Inputs c y args p ls rt L Here En)as(size0&gas0&Gas0&Size0&Fit0&Few0).
destruct(quiet_site b h y c args L Here)as(Ea&pre&Run&Same).
pose proof(Yac _ _ _ _ L)as Ry.
pose proof(YbK _ _ _ _ _ _ _ _ _ Ry Here En)as Rg.
pose proof(path_mapped _ _ _ _ Mh Ry)as My.
assert(p=Ybn)as ->.
{ rewrite(Qci.entry_body y _ _ _ _ _(proj1 My)En);reflexivity. }
set(g:=set_locals ls(dec_clock y))in*.
pose proof(Yn _ _ _ _ _ _ Rh Rg)as Rsg.
assert(Lg:late_run lower Ybn g)by exact(late_reached _ _ _ _ _ Late(Yn _ _ _ _ _ _ Hit Rg)).
assert(Time:lower<=clock g).
{ destruct(evaluate(Ybn,g))as[o u]eqn:E;exact(N.le_trans _ _ _(Lg _ _ E)(evaluate_clock _ _ _ _ E)). }
pose proof(Yv4 input ctxt s0 k lower g D U Prior Rsg Time)as Ar.
assert(Kind:Yaz(quiet_op b)=guestFn_op_staticcall \/Yaz(quiet_op b)=guestFn_op_delegatecall)by(destruct b;[right|left];reflexivity).
destruct(prefix_room(Yaz(quiet_op b))h pre g ev rec Kind Mh Ev(ex_intro _ sp(conj Sp Side))Run Same Ar)
as(fp&sp1&Eg&_&Sg&_&Sr).
assert(Cg:FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec)).
{ rewrite<-(f_equal snd Same:globals pre=globals g),(Yap _ _(proj2 active_writer_table)(YdK(quiet_body b),h)(proj1 Mh)Kc _ _ Run);exact Cur. }
assert(Q:Yl7 g).
{ pose proof En as(vs&Args&Look&_);rewrite Ea in Args;rewrite(proj1 My)in Look.
destruct(YdFS(quiet_op b)y vs Ybn ls rt ltac:(destruct b;auto)Args Look)as(tr&addr&a0&c0&d&e&size&Tr&Ca&V&_&Z);exists tr,addr,a0,c0,d,e;auto 6. }
refine(generic_quiet_pairs g ev rec sp1 size0 gas0(path_mapped _ _ _ _ Mh Rg)Eg Cg _ Ar Fr Sg ltac:(lia)Q Gas0 Size0 Fit0 Few0).
exact(YeE input ctxt s0 k _ _ g(strlit "evm_empty")D Rsg(or_introl eq_refl)).
Qed.
End Qdb7.

Module Qdb8.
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
Import SourceSemantics.
Import ffi.
Import Base.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import pan_commonProps.


Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QuE Qdr QpV Qto Qef Qb6 Qkv Qfb Qb3 Qet QnZ Qap QbY QbM QbP QjZ Qkz QqG Qfy QvG QoY Qxh Qwq Qwp Qv4 Qwv QBi QlZ QhH QnI Qpu QjT Qmh.


Import Qzx Qwi.

Import Qgd QeI QdF QdX Qlk QjF Qo6 QBH Qv8 QlD QrG QfT Qm7 Qia QrH.
Import BBCopy QaM.
Import Qaa Qac Qe7 Qvd Qr3 QuN QrT Qfn QaA QeC QfY QiF Qdg Qar Qb8 QhB Qd1 QU QdC Qh0 Qan QaJ QaX Qbe QaF QoH Qa4 QQ QaL Qcm Qai Qcu Qer Qew QdK QJ Qag QtQ QuG Qra Qov Qmq Qp7 Qjf Qiv Qso Qlg QqW QuQ Qu8 Qtx Qj1 QkC QkK QcJ Qcf Qcy QaR QN QhQ QG Qba Qaz Qct QtO Qe4 Qsv QfA Qq6 QdD Qie QrS Qlq QuV QrB Qae Qaj QjL Qga Qhl QbB Qab QT QaI Qrz QqX Qvj QuK Qvi QpS QuH QrU QaC Qr9 Qvm QcO Qkt QkO.




Import Qae Qap QiP QfN Qu6 Qma Qj6 Qji.


Import Qa2 QgC QeC Qa0 Qeg Qcx Qd1 QaD QkG QbH QaY QkB QbC Qk8 Qix Qnm QlQ Qh0 Qct QmT Qpk QmO QcJ Qkq Qqc QuU QdD Qwu Qwx Qq9 Qy1 QyT QoM QlB Qpj Qw6 QyF QAj QwA Qlg Qv0 Qlq QsR QkO QuI Quv Qur Qut QxM QaM Qaz Qrf Qtq QsA Qtg QaC Qtp Qtu QsY Qsf Qtk QoP Qtj.

Import Qtt.

Import QU.



Import Qbm.

Import Qbe Qnt Qcz QcO QlT Qo3 Qlc QkM Qi7 QiR Qnz Qlx QdL QgF Qcg QdB Qng QpA Qad Qme Qrn Qbj QoC Qpz Qan QrK Qi4 QiF QfY Qba Qqj Qfv Qse Qcu Qok QbB Qc4 Qa4 Qak Qi5 Qju Qne QcL Qcd QcE Qbk Qa9 QaB Qmz QcQ Qdm QaT Qkv QfV Qtd QjL Qga.

Import QrL QY QT Qah QbZ Qda Qci QdO Qd9 Qd3 Qce Qjt QZ QlN QjU QaF QmU QqQ Qiy QoB Qq5 QbI QaU QbT QaL Qns Qdk Qk1 Qab QaE Qbn QgI Qpo Qer Qj4 QdG QpQ Qew QqT Qeh Qj3 Qaf QdK Ql9 Qiu Qb7 QmD Qcy Qaa Qat QkT Qp3 QlL Qgy Qjy Qq0 Qam Qay QjH Qe7 Qk0 Qjj QtI Qdg Qau Qb3 Qs2 Qua QjM QvK Qu7 QpI Qil Qjk Quk Qvh Qvc QtU QvM QvO QvR Qrt.
Import QrQ Qe4 QtJ QoF QnX QhA QoI BBPc QrY BBJump BBSwap Qr8 Qsa Qsb Qrv Qqk BBCopy QqV QfA Qff Qcf Qh9 QkA QvY QvZ.
Import Qxc Qzp Qv5 Qwa Qv1 Qm8 QkR Qny Qt5 Qnp Qn2 Qhl Qyt Qcn Qmh QwU Qik Qln QnW Qax QcR Qo6 QeM QeO Qfm QiJ Qij Qde Qh3 Qdh QpG Qcm QAc Qzy QBq QAl QAg QBm Qyv QjF Qlk QzY Qdr Qid QfJ Qef Qb6 Qar Qet QcA QaJ QaX Qb4 QbY QbM Qaj QQ QbP Qkz Qai QJ Qac Qfy QAL QwE Qie Qia QhH Qs6 QxL QeN Qmc QaR QN QG Qd8 QnI QtX Qav QmR Qas QyB Qee QlF Qly Qus QdX QdH Qk6 QaV Qzq QyO Qf5 Quq Qb8 QiE QbF QdF QEu QId QD7.
Open Scope N_scope.
Import Qff Qgn QZx QdZx Qdb3 Qdb4 QaJ QcaA Q2k QdaJ Qdb7 QdZw.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem quiet_round_pairs b input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
YqU start x bs pl rows n bo arr tx log buf msg fence first floor ->
(forall ev rec tail,YaK x ev rec tail ->YkZ bs tx msg fence first x ev) ->
reached QG.entry_call start YA s ->Yl s=Yl x ->
late_run lower YA s ->fst(evaluate(YA,s))=None ->
(forall ev,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Ydy s ev/\spendable s ev<=30000002) ->eval s Yaq=Some(ValWord(n2w(quiet_op b))) ->
reached YA s(Yh(Yaz(quiet_op b)))h ->Yl h=Yl s ->pairs_ok(Yh(Yaz(quiet_op b)))h.
Proof.
intros D start U Prior Open;pose proof Open as(Geo&Bank&Keys& (Full&Stack&Owned&Order) &Journal0&Store);intros Target Site Begin Late Done Meter Fetch Hit Eq.
pose proof Bank as(ev&rec&tail&root&stack&Exec&Nest&Spill&_&_&Bf&_).
pose proof Journal0 as(Runtime0&_&Before&After& (e&rr&aa&ak&_&_&_&L0) &Core0&Links0&Names0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
assert(Eg:globals s=globals x)by exact(f_equal(@globals 64 _)Begin).
assert(Em:memory s=memory x)by exact(f_equal(@memory 64 _)Begin).
pose proof L0 as(Start0&Runtime1& (hq&Rows0) &Child0).
pose proof(proj1 Exec)as(Ev&Cur&_).
assert(e=ev)as ->by(pose proof(proj1 Start0)as E0;unfold YF in E0,Ev;rewrite E0 in Ev;now injection Ev).
assert(rr=rec)as ->by(pose proof(proj1(proj2 Start0))as E0;rewrite E0 in Cur;now injection Cur).
assert(Chain:YaK x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(Yhg x s root stack ev rec tail l Nest(f_equal(@Yy _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:Yad s ev)by(change(Yad(Yl s)ev);rewrite Begin;exact Bf).
pose proof(Yh2 bs pl rows n bo arr tx log buf msg fence first x s _ Begin(Store ev rec tail Chain))as Old.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YfT bs tx msg fence first x s ev Begin(Target ev rec tail Chain))as Ta.
pose proof(Yia start x bs tx msg fence first Full Stack Owned)as(AllRes&Logs).
pose proof(Yko x s bs tx msg fence first _ Em Eg(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.
 
assert(Runtime:Yam s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(YpJ s bs pl rows n bo arr tx log buf msg fence first _ Old). }
assert(Core:YoK s)by exact(Yqz x s Begin Core0).
assert(Links:Yaw s)by exact(Yce x s Begin Links0).
pose proof Runtime as(hp&old&fresh&warm&Ptr&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(Yk5 input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D Site(Yh7 s _ _ _ _ _ _ _ _ _ _ _ _ Runtime Core))as Layout.
assert(Ca:YaK s ev rec tail).
{ unfold YaK;rewrite Eg;exact(conj Ev(conj Cur(Yip x s ev rec _ Em Spill))). }
assert(Reads:YbW s bs tx).
{ destruct Core as(b1&t1&B1&T1&_&Rd);rewrite Bs in B1;injection B1 as<-;rewrite Ts in T1;injection T1 as<-;exact Rd. }
destruct(Links bs tx Bs Ts)as(Tf&Tl&_).
assert(Indexed:Ybu s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(conj Runtime(conj Reads(conj Tf Tl))).
assert(Jn:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite Eg;exact(proj1 Names0)).
assert(Ls:YgT s ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak).
{ exact(Yil x s ev rec _ _ _ _ _ _ _ _ _ _ _ _ _ _ Begin L0). }
 
destruct(Yjt input ctxt s0 k s D Site)as(block&kb&_&_&_&Key&_).
destruct(YmF input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)
as(_&ws&prior&_&Work&_&_&_&Cache&_).
destruct(evaluate(YA,s))as[ow u]eqn:Run;cbn[fst]in Done;subst ow.
destruct(Meter ev(eq_trans(f_equal(fun m=>FLOOKUP m(strlit "ev"))Eg)Ev))as(Al&Cap).
pose proof(Late _ _ Run)as Low.
pose proof(evaluate_clock _ _ _ _ Run)as Less.
assert(Base:base_addr start=n2w sourceBase)by(unfold start;cbn[base_addr set_clock];rewrite(Yae _ _ _ D);reflexivity).
pose proof(YyG start s lower M Base U Prior Site ltac:(lia))as Arena.
pose proof Runtime as(_&_&_&_&_&_&_&Fit0&_).
pose proof(Yy4 input ctxt s0 k s bs tx log D M Site Bs Ts Jn Fit0)as KeyGap.
pose proof Ls as(_&_&Child&Wl).
pose proof(Ybp s ev 168)as C1;pose proof(Ybp s msg 152)as C2.
destruct(Child)as(floor0&Access).
destruct(YCf s floor0 ev aa ak msg Access Wl)as(W1&W2).
refine(quiet_round_inputs b input ctxt s0 k lower x s h bs pl rows n bo arr tx log buf msg fence first floor D U Prior Open Site Begin Late Hit Eq _).
intros c y args p ls rt L Here En.
assert(Kind:quiet_op b=244 \/quiet_op b=250)by(destruct b;[left|right];reflexivity).
pose proof(Yer x s ev rec(f_equal(@Yy _)Begin)Exec)as Ex.
exact(quiet_inputs(quiet_op b)start s h ev rec c y args p ls rt Kind M(Yn _ _ _ _ _ _ Site Hit)(path_mapped _ _ _ _ M Site)Eq Fr Gap Ex Buf Arena Al Cap
(YifI input ctxt s0 k lower s u(quiet_op b)ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D U Prior Site Run Low Kind Fetch Fr Gap Ex Buf Arena Runtime Layout Wl W1 W2 h Hit Eq)L Here En).
Qed.
End Qdb8.

Module Qdb9.
Import byte.
Import QjA QOL QOk Qiz Qag QoY QMb QDo QuE QvG QLy QhT QaV QpP QdP Qax Qbq Qbg QEh QeC QDX QPG QKq QgZ Qau QaT Qa9 QxE Qca Qbk QaU Qa8 Qc8 QdW QdG QzM Qs5 QN8 QaR Qaq Qaz Qby QmR Qk6 Qas QmE QOE QGf QPw QNc QMc QcA QcZ QiU Qgp QoQ QiT Qkg Qxm QjU QxW QQP Qbp Qux Qdr QOM QPq QON QQ0 QI0 Qtz Qar Qda Qjt QbF QaC QbI QAU Qcd QPv QC1 QRz Qni QRA QRB QRw QRC QhH QaW Quf QNa QOo Qbo QRO QRj Qah Qci QcR QxJ QJk Qaf Qmi Qa3 Qmp Qao QaK QaG Qa2 Qqy Qvu QB2 QFa Qav QyW QSm QjF Qlk Q2q Qqa Qk4 QO1 Q2R.
Import Qs3 QaN QcI MessageFields Qaw Qbn Qa7 QeJ Qa6 Qat QaE QpC Qgl.
Import Qak Qa1.
Import asm.
Import Classical.
Import HostMemory.
Import QME Qhh Qya QQQ QBd QRy QPc QN7 QBY Qef Qb6 QeE QY Qke QQG QIG QEF QQA QSh QyR Qb3 Qan QaJ Qbh QaF Qaj Qu4 Qm5 Qkb QbT Qab QA1 Qai QJ Qac QC7 Qaa QmS QkE QdF QG Qad Qbi Qae.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panProps.
Import Ast.
Import QT QN QU QaD QbL QTP Qvk QTX QUe QTY QTZ.
Import Base.
Import words alignment.
Import lemmas.
Import panSem.
Import SourceSemantics Parameters.
Import Qap QQ QZ QRW Qog Ql5 Qkl QaP QkQ Qup QnE QjV Qjh QtD QqM QMT Qq7 QFn QxI QAe Qgu QkY QoA QPp QM6 QoU Qj3 QHM.

Import QtD QqM QMT Qq7 QFn QxI QAe Qgu QkY QoA QPp QM6 QoU Qj3 Q37 QdVm Qbsb Qbsa Qa59 QHM QD7 QdZx Qdb1 Qdb2.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QaM Qiq Qau QfM QjX Qbr Qax Qcz QTH QGC Qke QyR QBd QRy QyW QdT3 Qdb3 QdW1 QdZw.
 
Local Abbreviation creation_calls:=(YnZ[strlit "increment_nonce";strlit "start_child"]).
Definition message_mark(p:prog 64):bool:=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "child_message")|_=>false end.
Example message_cut:prefix_target message_mark[]YcR=Some Y4T/\
excludes_site(YnZ[strlit "start_child"])(fun _=>true)(before_mark message_mark YcR)=true.
Proof. vm_compute;split;reflexivity. Qed.
Example message_arenas:forallb(YaG message_mark YlV)(functions guestAst)=true/\
forallb(YaG message_mark Yje)(functions guestAst)=true/\excludes_site message_mark Yje YfX=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma second_rest(g x:S)c args:lreach YbB g c x ->YN c(strlit "start_child")args ->
exists m,reached YbB g YcR m/\lreach YcR m c x.
Proof.
intros L Here.
pose proof(Yw4[strlit "increment_nonce";strlit "start_child"]_ _ _ Here eq_refl)as Want.
pose proof(Yw4[strlit "start_child"]_ _ _ Here eq_refl)as Child.
destruct generic_shape as(F1&Rej&F2&Fc&_&_&_&_&End1&End2&_).
destruct gc_cut1 as(C1&S1);destruct gc_cut2 as(C2&S2).
destruct(cut_state creation_calls gc_m1 ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)YbB gc_t1 g c x C1 F1 Want L)as(v&pre&In&_&Rv&_).
rewrite S1 in In,Rv.
destruct(YeD _ _ _ _ _ In)as[(-> &_)|[Bad|(m&Test&Tail)]].
{ discriminate Want. }
{ exfalso;destruct(YXi _ _ _ _ Bad)as[(-> &_)|(b&w&Down&Later)];[discriminate Want|].
inversion Down;subst;destruct(negb _)in Later;[exact(free_site _ _ _ _ _ Rej Later Want)|].
exact(free_site creation_calls panLang.Skip _ _ _ eq_refl Later Want). }
pose proof(passed_skip _ _ _ _ End1 Test)as ->.
pose proof(reached_child _ _ _ _ _ _ Rv(seq_right_run _ _ _ _ Test))as R1.
destruct(cut_state creation_calls gc_m2 ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)YgH gc_t2 v c x C2 F2 Want Tail)as(w&pre2&In2&_&Rw&_).
rewrite S2 in In2,Rw.
pose proof(Yn _ _ _ _ _ _ R1 Rw)as R2.
destruct(YeD _ _ _ _ _ In2)as[(-> &_)|[Bad|(z&Test2&Tail2)]].
{ discriminate Want. }
{ exfalso;destruct(YXi _ _ _ _ Bad)as[(-> &_)|(b&y&Down&Later)];[discriminate Want|].
inversion Down;subst;destruct(negb _)in Later;[exact(free_site _ _ _ _ _ Fc Later Child)|].
exact(free_site creation_calls panLang.Skip _ _ _ eq_refl Later Want). }
pose proof(passed_skip _ _ _ _ End2 Test2)as ->.
exists w;exact(conj(reached_child _ _ _ _ _ _ R2(seq_right_run _ _ _ _ Test2))Tail2).
Qed.
Lemma zero_code_formal(x:S)vs ls rt:extra.OPT_MMAP(eval x)Yghi=Some vs ->
lookup_code Yi(strlit "child_message")vs=Some(Yh guestFn_child_message,(ls,rt)) ->
Ya(set_locals ls(dec_clock x))(strlit "code_address")(n2w 0).
Proof.
intros Args Look;cbn[Yghi extra.OPT_MMAP eval]in Args.
repeat match type of Args with context[FLOOKUP ?loc ?k]=>destruct(FLOOKUP loc k)in Args;[|cbn in Args;discriminate Args]end.
injection Args as<-;unfold lookup_code in Look;rewrite child_message_lookup in Look;destruct(_&&_)%bool in Look;[injection Look as<- _|discriminate Look].
reflexivity.
Qed.
Theorem creation_code_zero lower(start g0 x:S)c args:mapped start ->base_addr start=n2w sourceBase ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YbB g0 ->lower<=clock x ->
lreach YbB g0 c x ->YN c(strlit "start_child")args ->
exists m,Ya x(strlit "cm")m/\Yj x m 104=panSem.Word(n2w 0).
Proof.
intros M0 B U P At0 Time L0 Here.
destruct(second_rest g0 x c args L0 Here)as(g&Rg&L).
pose proof(Yn _ _ _ _ _ _ At0 Rg)as At.
pose proof(path_mapped _ _ _ _ M0 At)as M.
destruct message_cut as(Cut&Free).
destruct(cut_state(YnZ[strlit "start_child"])message_mark ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)YcR _ g c x Cut Free
(Yw4[strlit "start_child"]_ _ _ Here eq_refl)L)as(v&pre&Lv&Path&Rv&_).
pose proof(path_mapped _ _ _ _ M Rv)as Mv.
unfold Y4T in Lv.
destruct(YgU _ _ _ _ _ _ _ _ Lv)as[(-> &_)|(b&ls&rt&val&t&Entry&Body&Shape&Ty&Tail)].
{ cbn in Here;destruct Here as[E0 _];discriminate E0. }
pose proof Entry as(vs&Args&Fn&_);rewrite(proj1 Mv)in Fn.
destruct(YJa(dec_clock v)vs b ls rt Fn)as(-> &gas&bank&Typed).
pose proof(zero_code_formal v vs ls rt Args Fn)as Zero.
set(en:=set_locals ls(dec_clock v))in*.
assert(Lt:lower<=clock v).
{ pose proof(evaluate_clock _ _ _ _ Body)as C1;change(clock en)with(clock v-1)in C1.
pose proof(YaE _ _ _ _(Yac _ _ _ _ Tail))as C2;cbn[clock set_var set_locals]in C2;lia. }
destruct message_arenas as(T1&T2&T3).
assert(Ar:Y8 v).
{ refine(YkR message_mark start v Y4T lower T1 T2 eq_refl eq_refl T3 _ _ M0 B U P eq_refl(Yn _ _ _ _ _ _ At Rv)Lt).
- intro tag;destruct tag;reflexivity.
- intros tag tail;destruct tag;vm_compute;reflexivity. }
destruct Ar as(hp&fp&sp& (_&Fp&Sp) & (_&_&_&Ord&_)).
pose proof Typed as(_&_&_&_&tr&st&ds&Tr&_).
destruct(YlCf en t fp sp gas bank(n2w 0)tr val(proj1 Mv)Sp Fp Ord Typed Zero Tr Body)as(m& -> &C104&_).
assert(Eq:x=set_var(strlit "cm")(ValWord m)(set_locals(locals v)t)).
{ unfold YUp in Tail.
destruct(YeD _ _ _ _ _ Tail)as[(-> &_)|[In|(z&_&In)]].
- contradiction Here.
- destruct(plain_call(Some(None,None)) (strlit "start_child")_ _ _ _ Logic.I In)as(_&E);first[exact E|exact(eq_sym E)].
- exfalso;refine(YgA(strlit "start_child")_ _ _ _ _ In Here _);reflexivity. }
exists m;rewrite Eq;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact C104].
Qed.
End Qdb9.

Module QdbA.
Import byte.
Import QjA QOL QOk Qiz Qag QoY QMb QDo QuE QvG QLy QhT QaV QpP QdP Qax Qbq Qbg QEh QeC QDX QPG QKq QgZ Qau QaT Qa9 QxE Qca Qbk QaU Qa8 Qbn Qc8 QdW QdG QzM Qs5 QN8 QaR Qaq Qaz Qby QmR Qk6 Qas QmE QOE QGf QPw QNc QMc QcA QcZ QiU Qgp QoQ QiT Qkg Qxm QjU QxW QQP QoA Qbp Qux Qdr.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QOM QPq QON QQ0 QI0 Qtz Qar Qda Qjt QbF QaC QbI QAU Qcd QPv QC1 QRz Qni QRA QRB QRw QRC QhH QaW.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QME Qhh Qya QQQ QBd QRy QPc QN7 QBY Qef QeE QY QT QU Qke QQG QIG QEF QQA QSh QyR Qb3 Qan QaJ QZ Qap Qbh QaF Qaj Qu4 Qm5 Qkb QQ Qab QA1 Qai QJ Qac QC7 Qaa QmS QN QkE QdF QG Qad Qbi Qae Quf QNa QOo Qbo QRO QRj Qah Qci QcR QxJ Qb6 QJk Qaf Qgu QAe Qmi QM6 Qa3 Qmp Qao Qjh QjV Qak QaK QaG Qa2 Qqy Qvu QB2 QFa Qav Qj3 QbT.

Import QyW QRW QSm QjF Qlk.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation YjW:=(Yh guestFn_frame_start).
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem.
Import Ast.
Import Qbg QT QU Qax Qdv QdG Qag Qaf Qao QJ QN Qam.

Import QHM Qa6i Qa6r Qa2j QaAK Qgw QacM Qbw Qbl Qbx.
Local Opaque evaluate Yi guestAst.
Import QdZx QkT Qj4 QaU QacM Qbw Qbg Qag.
Local Opaque evaluate Yi guestAst.
Import Qdb1 QU Qak QyW QjF QdVr QaN Qbr Q9U Qq7 QaP Qaw QdZw.
Local Opaque evaluate Yi guestAst.
 
Definition dispatch_site(p:prog 64):bool:=match p with Dec k _ _ _=>bool_decide(k=strlit "ca") &&hasc(strlit "run_precompile")p|_=>false end.
Definition after_msg:prog 64:=Seq YuK Ykh.
Definition ca_body:=match Ykh with Dec _ _ _ b=>b|_=>panLang.Skip end.
Definition ca_arm:=match ca_body with Seq(If _ a _)_=>a|_=>panLang.Skip end.
Definition ca_rest:=match ca_body with Seq _ r=>r|_=>panLang.Skip end.
Local Abbreviation run_only:=(YnZ[strlit "run_precompile"]).
Example zero_shapes:prologue=Seq panLang.Skip(Dec(strlit "msg")One(Yba(strlit "ev")112)after_msg) /\
Ykh=Dec(strlit "ca")One(panLang.Load One(increment(strlit "msg")(n2w 104)))ca_body/\
ca_body=Seq(If(Cmp asm.NotEqual(Var Local(strlit "ca"))(panLang.Const(n2w 0)))ca_arm panLang.Skip)ca_rest/\hasc(strlit "run_precompile")ca_rest=false/\
prefix_target dispatch_site[strlit "msg"]after_msg=Some Ykh/\excludes_site run_only(fun _=>true)(before_mark dispatch_site after_msg)=true/\
forallb(YaG dispatch_site below)(functions guestAst)=true/\
reached_prefix_check dispatch_site below(arithmetic_read_only(arithmetic_reader 3))entry_callee prologue=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem dispatch_cells {F}(en x:state 64 F)site(K:word 64->Prop):code en=Yi ->(forall a,K a ->transfer_keeps en a) ->
reached prologue en site x ->dispatch_site site=true ->forall a,K a ->memory x a=memory en a.
Proof.
intros C Keep At Mark.
destruct zero_shapes as(_&_&_&_&_&_&Closed&Prefix).
refine(reached_prefix_sound dispatch_site below(arithmetic_read_only(arithmetic_reader 3))entry_callee prologue en
(fun s=>forall a,K a ->memory s a=memory en a)_ _ _ Closed prologue Prefix en site x C(reached_root _ _)(fun _ _=>eq_refl)At Mark).
- intros s t Same Prior a Ka;rewrite<-(Prior a Ka);exact(f_equal(fun d=>fst d a)Same).
- intros p Pure u r t Now Prior Run _ a Ka;rewrite<-(Prior a Ka).
exact(f_equal(fun d=>fst d a)(Ydk _(@YbQ F 3)p Pure u t r(YP _ _ C _ _ Now)Run)).
- intros p f args0 Ok Called u b ls rt r t Now Prior Enter Run Flow a Ka;rewrite<-(Prior a Ka).
unfold entry_callee in Ok;rewrite !orb_true_iff in Ok;destruct Ok as[[Pure|M]|M].
+destruct Enter as(vs&Args&Look&Tick);pose proof(YP _ _ C _ _ Now)as Cu;rewrite Cu in Look.
exact(f_equal(fun d=>fst d a)(YbQ 3 f Pure vs b ls rt Look(set_locals ls(dec_clock u))t r Cu Run)).
+apply bool_decide_spec in M;exact(Keep a Ka p f u args0 b ls rt r t(or_introl M)Now Called Enter Run Flow).
+apply bool_decide_spec in M;exact(Keep a Ka p f u args0 b ls rt r t(or_intror M)Now Called Enter Run Flow).
Qed.

Lemma loaded_word {F}(s:state 64 F)e a w v:eval s(panLang.Load One e)=Some v ->eval s e=Some(ValWord a) ->memory s a=panSem.Word w ->v=ValWord w.
Proof.
intros E A W;cbn[eval]in E;rewrite A in E;cbn in E.
match type of E with context[if ?c then _ else _]=>destruct c;[|discriminate E]end.
rewrite W in E;injection E as<-;reflexivity.
Qed.
Theorem zero_prologue {F}(en:state 64 F)ev msg:code en=Yi ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->Yj en ev 112=panSem.Word msg ->
Yj en msg 104=panSem.Word(n2w 0) ->transfer_keeps en(msg+n2w 104)%w ->pairs_ok prologue en.
Proof.
intros C Ev Msg Zero Keep.
refine(pairs_lexical[strlit "run_precompile"]prologue en C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt Na L Here En e _;exfalso.
unfold named in Na;cbn[existsb]in Na;apply orb_true_iff in Na as[Na|Na];[|discriminate Na];apply bool_decide_spec in Na;subst f.
destruct zero_shapes as(S1&S2&S3&No&Cut&Free&_&_).
rewrite S1 in L.
destruct(YeD _ _ _ _ _ L)as[(-> &_)|[In|(y&Skip&L1)]].
{ contradiction Here. }
{ exact(YgA _ _ _ _ _ _ In Here eq_refl). }
pose proof(reached_child _ _ _ _ _ _(reached_root prologue en)(seq_right_run _ _ _ _ Skip:child_run prologue en _ y))as R1.
rewrite evaluate_eqn in Skip;injection Skip as<-.
destruct(YlP _ _ _ _ _ _ _ L1)as[(-> &_)|(v0&Got&Sh&L2)];[contradiction Here|].
pose proof(Ydx en(strlit "ev")ev 112 Ev)as Eq0.
pose proof(loaded_word _ _ _ _ _ Got Eq0 Msg)as ->.
pose proof(reached_child _ _ _ _ _ _ R1(dec_run _ _ _ _ _ _ Got Sh))as R2.
set(s:=set_var(strlit "msg")(ValWord msg)en)in*.
pose proof(Yw4[strlit "run_precompile"]_ _ _ Here eq_refl)as Q.
destruct(cut_state run_only dispatch_site ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)after_msg Ykh s c x
ltac:(vm_compute;reflexivity)Free Q L2)as(v&pre&Lv&Path&Rv&_).
destruct(YlCG _ _ _ _ _ _ Path _ Cut)as(_&Slots).
assert(Mv:Ya v(strlit "msg")msg).
{ unfold Ya;rewrite(Slots(strlit "msg")(or_introl eq_refl));unfold s;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Cell:memory v(msg+n2w 104)%w=panSem.Word(n2w 0)).
{ rewrite<-Zero;refine(dispatch_cells en v Ykh(eq(msg+n2w 104)%w)C _(Yn _ _ _ _ _ _ R2 Rv)ltac:(vm_compute;reflexivity)_ eq_refl);intros a<-;exact Keep. }
change(lreach(Dec(strlit "ca")One(panLang.Load One(increment(strlit "msg")(n2w 104)))ca_body)v c x)in Lv.
destruct(YlP _ _ _ _ _ _ _ Lv)as[(-> &_)|(ca&Lca&_&L3)];[contradiction Here|].
pose proof(Ybd v(strlit "msg")msg(n2w 104)Mv)as Eq1.
pose proof(loaded_word _ _ _ _ _ Lca Eq1 Cell)as ->.
rewrite S3 in L3.
destruct(YeD _ _ _ _ _ L3)as[(-> &_)|[In|(z&_&In)]].
- contradiction Here.
- destruct(YFo _ _ _ _ _ _ In)as[(-> &_)|(w&Guard&In')];[contradiction Here|].
cbn[eval set_var set_locals locals]in Guard;rewrite FLOOKUP_UPDATE in Guard;cbn in Guard;injection Guard as<-.
exact(YgA _ _ _ _ _ _ In' Here ltac:(vm_compute;reflexivity)).
- exact(YgA _ _ _ _ _ _ In Here No).
Qed.
End QdbA.

Module QdbB.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import lemmas.
Import Ast.
Import alignment.
Import SourceSemantics Parameters.
Import Qak QaZ Qbeg QkY Qb3 QcOS QFn QxI Qag Qbo QcN1.

Import QFa QOM QPq QON QQ0 QI0 Qef Qb6 Qtz QT Qah Qda Qci Qjt Qan QbF Qbh QaF QbI QbT QAU Qaf QRz Qni QRA QRB QRw QRC QhH Qvu QdF Qad Qbi QaW.

Import Qdr Qux Qhh Qya Qbew QKx QeE Qar QY Qgu QU QcLE QIG QcLW QyR QaJ QZ Qap Qaj QaC Qsu Quo QQ QcOT Qab Qai QAe QJ Qcd Qac QPv QcR8 QcR9 QC1 Q7G QcXk QcOU QC7 Qaa QN QkE QG QM6 Qaz Qav QmR Qk6 Qas QcXl QbeS QbeT Qa2 Qjh QjV Qax Qao QdG Qsz QyW QdT3 QRW QdT5 QdT6 QSm QdT7 QdT8 QdT9 QdTA QdTB QXb Q21 QjF Qlk Quf QJk QcR QB2 Qqy QRj.
Open Scope N_scope.
Import ListNotations.
Import QbfM QdTC QdZx Qdb1 Qdb2 QdbA QdZw.
Local Opaque evaluate Yi guestAst.
Local Abbreviation root:=(Yh guestFn_start_child).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Section TrackCache.
Context(cacheTag:Ygu).
Theorem start_child_pairs {ow} sel ws kb input ctxt s0 k lower(a u w e:S)ev rec bs pl rows n bo arr tx log buf msg fence first p ls rt:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Ya9 start ws ->w2n(YE bs)+64<=w2n log ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a YhO w ->
evaluate(YA,a)=(ow,u) ->lower<=clock u ->
YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
Yq9 cacheTag a e e ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel w ->
Yvu w msg ->QJ.entry_call w(strlit "start_child")YfzJ p ls rt ->
(exists m,Ya w(strlit "cm")m/\Yj w m 104=panSem.Word(n2w 0)) ->
pairs_ok p(set_locals ls(dec_clock w)).
Proof.
intros D start builder Work HighLog Before After U P Root Rd Body Cut Fr Gap Journal((Bank&Quiet&Words&Ix&Pack) &SeedB&Previous)Launch Entry(mz&Cmz0&Zero0).
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Root Rd))as Mw.
set(en0:=set_locals ls(dec_clock w)).
assert(At0:reached YhO w p en0).
{ eapply reached_child;[apply reached_root|exact(called_run _ _ _ _ _ _ _ Entry)]. }
pose proof Launch as(b0&q0&rows0&n0&bo0&arr0&t0&log0&bu0&f0&i0&m0&ca0&sender0&sp0&fp0&_&_&_&Cm0&_&_&_&_&Ms0&Fs0&_&_&_).
destruct Entry as(vs&A&L&_).
pose proof(Yb6H w vs p ls rt(proj1 Mw)L)as Sc.
change(extra.OPT_MMAP(eval w)Qbeg.create_args=Some vs)in A.
cbn[Qbeg.create_args extra.OPT_MMAP eval]in A;rewrite Cm0,Ms0,Fs0 in A.
destruct(FLOOKUP(locals w)(strlit "new_account_charged"))in A;[|discriminate A].
destruct(FLOOKUP(locals w)(strlit "contract_address"))in A;[|discriminate A].
injection A as<-.
unfold lookup_code in L;rewrite(proj1 Mw)in L.
assert(Fn:FLOOKUP Yi(strlit "start_child")=Some(List.map(fun key=>(strlit key,One))
["cm";"kind";"child_mark";"child_mem_mark";"new_account_charged";"out_start";"out_size";"contract_address"],(Yh guestFn_start_child,One)))by(vm_compute;reflexivity).
rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- Hls _|discriminate L].
assert(Cme:Ya en0(strlit "cm")m0)by(unfold en0;rewrite<-Hls;reflexivity).
assert(Kie:Ya en0(strlit "kind")(n2w 2))by(unfold en0;rewrite<-Hls;reflexivity).
assert(Mse:Ya en0(strlit "child_mark")sp0)by(unfold en0;rewrite<-Hls;reflexivity).
assert(Fse:Ya en0(strlit "child_mem_mark")fp0)by(unfold en0;rewrite<-Hls;reflexivity).
clear Hls.
set(s:=Yju en0).
assert(Frame:Yl s=Yl w)by reflexivity.
assert(Seed:Yi9K s).
{ destruct Launch as(b1&q1&rows1&n1&bo1&arr1&t1&log1&bu1&f1&i1&m1&ca1&sender1&sp1&fp1&T1&J1&Floor1&Cm1&Cell1&K1&From1&Read1&Ms1&Fs1&Room1&Sp1&Fp1).
assert(m1=m0)as ->by(pose proof(eq_trans(eq_sym Cm0)Cm1)as Q0;injection Q0 as Q0;exact(eq_sym Q0)).
assert(sp1=sp0)as ->by(pose proof(eq_trans(eq_sym Ms0)Ms1)as Q0;injection Q0 as Q0;exact(eq_sym Q0)).
assert(fp1=fp0)as ->by(pose proof(eq_trans(eq_sym Fs0)Fs1)as Q0;injection Q0 as Q0;exact(eq_sym Q0)).
exists b1,q1,rows1,n1,bo1,arr1,t1,log1,bu1,msg,f1,i1,m0,ca1,sender1,sp0,fp0.
destruct(Ynz w s b1 q1 rows1 n1 bo1 arr1 t1 log1 bu1 msg f1 i1 ca1 Frame T1 K1)as(Ts&Ks).
assert(Loc:forall key,key<>strlit "csnap" ->FLOOKUP(locals s)key=FLOOKUP(locals en0)key).
{ intros key Ne;unfold s,Yju;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[congruence|reflexivity]. }
refine(conj Ts(conj J1(conj Floor1(conj _(conj Cell1(conj Ks(conj From1(conj _(conj _(conj _(conj Room1(conj Sp1 Fp1)))))))))))).
- unfold Ya;rewrite Loc by discriminate;exact Cme.
- destruct Read1 as[Sep|R];[now left|right;exact(Yb9 w s _ _ _ _ _ _(Ya1 w s b1 t1 msg f1 i1 Frame)R)].
- unfold Ya;rewrite Loc by discriminate;exact Mse.
- unfold Ya;rewrite Loc by discriminate;exact Fse. }
assert(Kind:Ya s(strlit "kind")(n2w 2)).
{ unfold s,Yju,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Kie. }
pose proof(Yn _ _ _ _ _ _ Rd At0)as Rb.
pose proof(path_mapped _ _ _ _ Mw At0)as Men.
pose proof(YiDL w s msg Frame Seed Launch)as Start.
destruct(YUH s bs pl rows n bo arr tx log builder msg fence first Start
(Yfo w s _ _ _ _ _ _ _ _ _ _ _ _ Frame Ix))
as(T&Floor&m&ca&sender&sp&fp&Cm&Cell&K&From&Read&MarkS&Fs&Room&Sp&Fp).
pose proof(pinned_frame cacheTag w s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame SeedB)as Bs.
refine(pairs_lexical[strlit "frame_start"](Yh guestFn_start_child)en0(proj1 Men)ltac:(vm_compute;reflexivity)_).
intros f c x args b ls1 rt1 N Lx Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
assert(Want:start_calls c=true)by(refine(Yw4 _ c _ args Here _);vm_compute;reflexivity).
destruct(start_walk en0 x c Lx Want)as[(Lp&Rp)|(z&Pre&Rp&Rz&Lz)].
- exfalso;exact(YgA _ _ _ _ _ _ Lp Here ltac:(vm_compute;reflexivity)).
-  
clear Want Lx.
pose proof(Yn _ _ _ _ _ _ Rb Rp)as Path.
change(reached YA a Yge s)in Path.
pose proof(path_mapped _ _ _ _ Men Rp)as Ms.
pose proof(Yn _ _ _ _ _ _ Rb Rz)as Visit.
pose proof(path_mapped _ _ _ _ Men Rz)as Mz.
assert(J:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by
exact(eq_trans(dispatch_journal input ctxt s0 k a _ s _ D Root Path(proj1 journal_globals_fixed))Journal).
assert(Names:Y6Q en0 z).
{ apply Ygho;[exact Kie|].
pose proof Pre as Step1;change(evaluate(Yge,set_var(strlit "csnap")(ValWord(n2w 0))en0)=(None,z))in Step1.
rewrite evaluate_eqn in Step1;cbn[Yge Yh guestFn_start_child body evaluate_body eval set_var set_locals locals]in Step1.
rewrite FLOOKUP_UPDATE,Kie in Step1;exact Step1. }
destruct Names as(Snap0&Names).
assert(Keys:YiP z(strlit "csnap"::YfD)).
{ intros key[<-|I0];[exact Snap0|].
destruct(Sc key I0)as(v9&H);exists v9;unfold Ya;rewrite Names by auto;exact H. }
assert(NamesS:forall key,key=strlit "cm" \/List.In key YfD ->FLOOKUP(locals z)key=FLOOKUP(locals s)key).
{ intros key I0;rewrite Names by tauto;unfold s,Yju;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide _)as[E|_];[exfalso;subst key;destruct I0 as[E0|[E0|[E0|[E0|[E0|[E0|[E0|[]]]]]]]];discriminate E0|reflexivity]. }
assert(Base:Yi4Q s).
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,m,ca.
exact(conj T(conj J(conj Floor(conj Cm(conj Kind(conj Cell K)))))). }
pose proof(proj1(Yl4a input ctxt s0 k lower a u s z e ev rec D U P Root Path Body Cut Fr Gap Ms
Base(YgV e w s ev rec Frame Bank)Pre))as Iz.
pose proof(Yl4b bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z
D U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre)as Step.
destruct(Yl4d bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z
D U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre)as(_&Tz&Kz&All&Close&Above).
destruct(YeV s ev rec(proj1(proj1(YgV e w s ev rec Frame Bank))))as(top&H&Bound0&Cap).
rewrite Sp in H;injection H as<-.
destruct(Yl4c cacheTag sel ws kb bs pl rows n bo arr tx log buf msg fence first m ca input ctxt s0 k lower a u s z
D Work HighLog U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre Bs)as(Pin&Snap).
assert(Time:lower<=clock(snd(evaluate(YA,a))))by(now rewrite Body).
pose proof(YXb input ctxt s0 k lower _ a z D U P Root Visit Time)as Arena.
assert(Cells:forall i,i<176 ->Yj z m i=Yj s m i).
{ intros i L0;pose proof(w2n_lt sp)as Limit.
assert(Off:w2n(m+n2w i)%w=w2n m+i)by(rewrite Yq by lia;reflexivity).
unfold Yj;apply Above;lia. }
pose proof(proj1(proj1 Iz))as Exec.
pose proof Exec as((Ez&Cz&_) &_).
change(FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev))in Ez.
pose proof(proj1(proj2(proj2(proj1(proj1(proj1 Iz))))))as Empty.
assert(Cmz:Ya z(strlit "cm")m)by(unfold Ya;rewrite NamesS by auto;exact Cm).
assert(Kz0:Ya z(strlit "kind")(n2w 2))by(unfold Ya;rewrite Names by auto;exact Kie).
assert(Ptr:FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Close by(cbn;tauto);exact Sp).
destruct(open_walk z x m(n2w 2)ev rec c args Mz Cmz Kz0 Keys Ez Cz Lz Here)
as(op&opened&child&cr&PathO&E&Msg&Tag&Open&Mx&G&Ar&Act&C&_&Link0&Other).
pose proof(Yn _ _ _ _ _ _ Visit(Yac _ _ _ _ Lz))as At.
pose proof(YbK _ _ _ _ _ _ _ _ _(Yac _ _ _ _ Lz)Here En)as AtB.
assert(b=Yh guestFn_frame_start)as ->.
{ rewrite(Qci.entry_body x _ _ _ _ _(proj1 Mx)En);reflexivity. }
set(entry:=set_locals ls1(dec_clock x))in*.
assert(Bound:w2n m+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
assert(BeforeEv:w2n m<=w2n ev)by lia.
assert(Mop:mapped op)by(change(mapped(Yl op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(YUr op opened entry m ca ev rec child cr Mop
ltac:(change(Y8(Yl op));now rewrite E)
ltac:(unfold Ybh;rewrite Ge;exact Empty)Fr
ltac:(rewrite Ge;exact Ez)ltac:(rewrite Ge;exact Cz)ltac:(rewrite Ge;exact Ptr)
Bound BeforeEv ltac:(unfold Yj;rewrite Me;exact(eq_trans(Cells 32 ltac:(lia))Cell))Msg Tag Open G C Other)
as(Fc&Bottom&GapC&CutC&Link&To2&Upper&Lower&Hp&Order&Fresh).
rewrite Me in Upper,Lower;unfold Yo in Hp;rewrite Ge in Hp.
destruct(Ynz z op bs pl rows n bo arr tx log builder msg fence first ca E Tz Kz)as(Tp&Kp).
assert(De:memaddrs entry=memaddrs z)by exact(eq_trans(proj2 Mx)(eq_sym(proj2 Mz))).
assert(Be0:be entry=be z)by exact(reached_byte_order _ _ _ _(Yac _ _ _ _ Lz)).
pose proof(YUq op opened entry child bs pl rows n bo arr tx log builder msg fence first ca Mop
(eq_trans De(f_equal(@memaddrs 64 _)(eq_sym E))) (eq_trans Be0(f_equal(@be 64 _)(eq_sym E)))Open G
ltac:(rewrite Me;exact Lower)Tp Kp)as(Switch&Te&Ke&J2).
rewrite Ge in J2.
assert(JournalE:FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log)).
{ rewrite J2,(dispatch_journal input ctxt s0 k a _ z _ D Root Visit(proj1 journal_globals_fixed));exact Journal. }
assert(Sent:Yj entry m 16=panSem.Word sender).
{ unfold Yj;rewrite Upper;[exact(eq_trans(Cells 16 ltac:(lia))From)|rewrite Yq by lia;lia]. }
assert(ReadZ:Ycv bs tx msg fence first z sender).
{ destruct Read as[Sep|Cr];[now left|right;exact(Yb9 s z _ _ _ _ _ _ All Cr)]. }
assert(SenderEntry:Ycv bs tx msg fence first entry sender).
{ exact(YgK z entry _ _ _ _ _ sender
(YeL z op entry _ _ _ _ _(Ya1 z op _ _ _ _ _ E)(proj1 Switch))ReadZ). }
pose proof(proj1 Tz)as(hp&old&fresh&warm&H&Al&Lim&_).
assert(Placed:Ydp cacheTag entry bs pl rows n bo arr tx log buf msg fence first ws kb sel).
{ refine(YKo cacheTag z entry hp hp bs pl rows n bo arr tx log buf msg fence first ws kb sel H(Hp hp H)Al
(conj(N.le_refl _)Lim)De Be0 _ Before After _ Pin).
- intros key I0.
pose proof(proj1(forallb_forall _ _)Y4U key I0)as Pass;apply andb_true_iff in Pass as[Cl B0].
change(globals entry)with(globals x);rewrite G,(Yap _ _ Cl(Yh guestFn_frame_open,op) (proj1 Mop)B0 _ _ Open).
cbn[snd];now rewrite Ge.
- intros q _ Bound1;change(w2n hp<=scratchStart)in Lim;apply Lower;lia. }
assert(Mm:mz=m).
{ pose proof(eq_trans(eq_sym Cmz0)Cm0)as Q1;injection Q1 as ->.
assert(Cs:Ya s(strlit "cm")m0)by(unfold s,Yju,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Cme).
pose proof(eq_trans(eq_sym Cs)Cm)as Q2;injection Q2 as Q2;exact Q2. }
subst mz.
assert(Zero:Yj entry m 104=panSem.Word(n2w 0)).
{ unfold Yj;rewrite Upper by(rewrite Yq by lia;lia).
refine(eq_trans(Cells 104 ltac:(lia))_);unfold Yj;rewrite(f_equal(@memory 64 _)Frame:memory s=memory w);exact Zero0. }
refine(start_pairs entry(proj1 Mx)_).
intros en1 Pro Eq1.
assert(Cells1:forall q i,Yj en1 q i=Yj entry q i)by(intros;unfold Yj;now rewrite(f_equal memory Eq1:memory en1=memory entry)).
assert(G1:globals en1=globals entry)by exact(f_equal globals Eq1).
pose proof(Yn _ _ _ _ _ _ Visit AtB)as Ventry.
assert(LateE:late_run lower(Yh guestFn_frame_start)entry).
{ intros r8 t8 Run8;pose proof(Ya6 _ _ _ _ _ _ _ _ Ventry Body Run8)as Low1;lia. }
assert(Mode:Yyq entry child cr m).
{ split;[|exact(conj Order Fresh)].
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,ca.
exact(conj Te(conj JournalE(conj Sent(conj To2(conj SenderEntry(or_intror Ke)))))). }
refine(zero_prologue en1 child m(eq_trans(f_equal(@code 64 _)Eq1)(proj1 Mx))ltac:(rewrite G1;exact Act)(eq_trans(Cells1 _ _)Link)(eq_trans(Cells1 _ _)Zero)_).
pose proof(proj1(proj2 Fc))as Roof;change(w2n child+280<=2965299200)in Roof.
refine(transfer_cells input ctxt s0 k lower entry en1 cr child m D U P(Yn _ _ _ _ _ _ Root Ventry)LateE Act Fc Link Bottom GapC Mode Pro Eq1 _ _).
rewrite Yq by lia;lia.
Qed.
End TrackCache.
End QdbB.

Module QdbC.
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
Import HostMemory.
Import extra.
Import SourceSemantics.
Import SourceSemantics Parameters.
Import Qux QZ1 Qhh QBd QH6 QNC QY QU QcMT QVy QDW QaU QgF QQ1 Qbq Qsu Quo Qrk Qcg Qcd QcOg QcR5 QcXd Q7G QcXg Qni QcQx Qk6 Qas QuE Qe7 QpV Qto QfY Qkv Qfb Qb3 Qan QnZ Qbe Qap QaF QaC QbB Qa4 QaL Qab QjZ QqG Qag QvG QoY Qxh Qwq Qwp Qv4 Qwv QBi Qjf Qiv Qe4 QlZ Qaa Qpu QjT Qj1 QkC Qmh QT QaI Qzx Qwi Qct Qgd QeI QdF QdX QBH QzY Qid Quq QfJ Qef Qb6 Qar Qet QcA QaJ QaX Qb4 QbY QbM Qaj QQ QbP Qkz Qai QJ Qac Qfy QAL QwE Qie Qia QhH Qs6 QxL QeN Qmc QaR QN QG Qd8 QnI QtX Qav Qee Qaf Qao QKx QC1 Qdr QmR QlF QaW Qly Qus QpW QcOH Qkb Qke QyR QC7 Q6A Qaz Quf Qax Qa2 QcR QdSW QdSZ QdSh QyW QdT4 QdTC Qo6 QXb Q21 QjF Qlk.
Open Scope N_scope.
Import ListNotations.
Import QbT QyO QdZx Qdb9 QdbB Qau QdZw.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Section TrackCache.
Context(cacheTag:Ygu).
Theorem creation_pairs {ow} sel ws kb root stack tail l input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first buf d:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Ya9 start ws ->w2n(YE bs)+64<=w2n log ->
w2n YG<=w2n ws ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->
reached YA a(Yff d)e ->Yl e=Yl a ->
evaluate(YA,a)=(ow,u) ->lower<=clock u ->
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Y8 a ->Yad a ev ->
YfY a bs pl rows n bo arr tx log builder msg fence first ->
YcB bs tx msg fence first a ev ->
Ycp a bs tx msg fence first((ev,rec)::tail) ->
Yj a ev 168=Yj a msg 152 ->YjK a msg 152 ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
YbY a tx ->
(forall spec,List.In spec tx_rows ->YfW a tx spec) ->
Ydp cacheTag a bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
pairs_ok(Yff d)e.
Proof.
intros D start builder Work High Front Before After U P Site Handler Ea Body Low Nest X Arena Pb Layout Target Chain Link Init Journal Fields Links Bundle.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site Handler))as Me.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
refine(pairs_lexical[strlit "generic_create"](Yff d)e(proj1 Me)ltac:(destruct d;vm_compute;reflexivity)_).
intros f c caller args b ls rt N L Here Enter.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
pose proof(Yac _ _ _ _ L)as Rc.
assert(b=YbB)as ->.
{ rewrite(Qci.entry_body caller _ _ _ _ _(YP _ _(proj1 Me)_ _ Rc)Enter);reflexivity. }
pose proof(YbK _ _ _ _ _ _ _ _ _ Rc Here Enter)as At.
set(en:=set_locals ls(dec_clock caller))in*.
destruct(YXl d e en(proj1 Me)At)as(pre&Pre&Eq).
pose proof(Yl43 root stack tail l input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d
D U P Site Handler Body Low Ea Nest X Arena Pb Layout Target Chain pre None Pre Logic.I)as(Flds&Cells&Words&Ix&Pass).
destruct(Yl4C input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low(proj1 X)Fr Gap Pb Arena(proj1(proj2(proj2 Layout)))Target Link Init Journal Fields Links d e Handler Ea)as(Keep&Sender).
destruct(Keep pre None Pre Logic.I)as((Banks&Buffer&_) &_).
destruct(Yl3z cacheTag sel ws kb root stack tail l input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first buf d
D Work Front Before After Bundle U P Site Handler Body Low Ea Nest X Arena Pb Layout Target pre None Pre Logic.I)as(Bpre&Spre).
assert(Reg:Yq9 cacheTag a e e ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel en).
{ split;[|exact(conj(pinned_frame cacheTag pre en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Bpre)(YdZ a pre en bs tx Eq Spre))].
refine(conj(YgV e pre en ev rec Eq(conj Banks Buffer))(conj _(conj _(conj(Yfo pre en _ _ _ _ _ _ _ _ _ _ _ _ Eq Ix)
(Yib a pre en _ _ _ _ _ _ Pass(Yof pre en _ _ _ _ _ _ Eq)))))).
- intros c0 q Fr0 Gap0 Cl Hand _ Cell.
exact(cellP_data pre en _ _ _ _(f_equal(@Yy HostMemory.HostMemory)Eq)(Cells c0 q Fr0 Gap0 Cl Hand Cell)).
- intros i Hi;unfold Yj;rewrite(f_equal memory Eq:memory en=memory pre);exact(Words i Hi). }
destruct(Sender en At)as(Seed&ca&Arg&Key&Slot).
pose proof(path_mapped _ _ _ _ Me At)as Men.
pose proof(Yn _ _ _ _ _ _ Handler At)as Rh.
refine(pairs_lexical[strlit "start_child"]YbB en(proj1 Men)ltac:(vm_compute;reflexivity)_).
intros f c1 x args1 b ls1 rt1 N1 L1 Here1 Enter1.
unfold named in N1;cbn[existsb]in N1;apply orb_true_iff in N1 as[N1|N1];[|discriminate N1];apply bool_decide_spec in N1;subst f.
assert(Time:lower<=clock x).
{ destruct(evaluate(c1,x))as[r9 t9]eqn:E9.
pose proof(Ya6 _ _ _ _ _ _ _ _(Yn _ _ _ _ _ _ Rh(Yac _ _ _ _ L1))Body E9)as T1.
pose proof(evaluate_clock _ _ _ _ E9)as T2;lia. }
pose proof(creation_code_zero lower start en x c1 args1 M(Qau.Yae _ _ _ D)U P(Yn _ _ _ _ _ _ Site Rh)Time L1 Here1)as Zero.
destruct(creation_child_site cacheTag sel ws kb ow input ctxt s0 k lower a u en e e ev rec bs pl rows n bo arr tx log buf msg fence first ca
D Work High Before After U P Site Rh Body Low Men Gap Seed Arg Key Slot Journal Reg c1 x args1 L1 Here1)as(-> &Qx&Launch&Sc).
assert(args1=YfzJ)as ->by exact(eq_sym(proj2 Here1)).
exact(start_child_pairs cacheTag sel ws kb input ctxt s0 k lower a u x e ev rec bs pl rows n bo arr tx log buf msg fence first b ls1 rt1
D Work High Before After U P Site(Yn _ _ _ _ _ _ Rh Sc)Body Low Fr Gap Journal Qx Launch Enter1 Zero).
Qed.
End TrackCache.
End QdbC.

Module QdbD.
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
Import SourceSemantics.
Import ffi.
Import Base.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import pan_commonProps.


Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QuE Qdr QpV Qto Qef Qb6 Qkv Qfb Qb3 Qet QnZ Qap QbY QbM QbP QjZ Qkz QqG Qfy QvG QoY Qxh Qwq Qwp Qv4 Qwv QBi QlZ QhH QnI Qpu QjT Qmh.


Import Qzx Qwi.

Import Qgd QeI QdF QdX Qlk QjF Qo6 QBH Qv8 QlD QrG QfT Qm7 Qia QrH.
Import BBCopy QaM.
Import Qaa Qac Qe7 Qvd Qr3 QuN QrT Qfn QaA QeC QfY QiF Qdg Qar Qb8 QhB Qd1 QU QdC Qh0 Qan QaJ QaX Qbe QaF QoH Qa4 QQ QaL Qcm Qai Qcu Qer Qew QdK QJ Qag QtQ QuG Qra Qov Qmq Qp7 Qjf Qiv Qso Qlg QqW QuQ Qu8 Qtx Qj1 QkC QkK QcJ Qcf Qcy QaR QN QhQ QG Qba Qaz Qct QtO Qe4 Qsv QfA Qq6 QdD Qie QrS Qlq QuV QrB Qae Qaj QjL Qga Qhl QbB Qab QT QaI Qrz QqX Qvj QuK Qvi QpS QuH QrU QaC Qr9 Qvm QcO Qkt QkO.




Import Qae Qap QiP QfN Qu6 Qma Qj6 Qji.


Import Qa2 QgC QeC Qa0 Qeg Qcx Qd1 QaD QkG QbH QaY QkB QbC Qk8 Qix Qnm QlQ Qh0 Qct QmT Qpk QmO QcJ Qkq Qqc QuU QdD Qwu Qwx Qq9 Qy1 QyT QoM QlB Qpj Qw6 QyF QAj QwA Qlg Qv0 Qlq QsR QkO QuI Quv Qur Qut QxM QaM Qaz Qrf Qtq QsA Qtg QaC Qtp Qtu QsY Qsf Qtk QoP Qtj.

Import Qtt.

Import QU.



Import Qbm.

Import Qbe Qnt Qcz QcO QlT Qo3 Qlc QkM Qi7 QiR Qnz Qlx QdL QgF Qcg QdB Qng QpA Qad Qme Qrn Qbj QoC Qpz Qan QrK Qi4 QiF QfY Qba Qqj Qfv Qse Qcu Qok QbB Qc4 Qa4 Qak Qi5 Qju Qne QcL Qcd QcE Qbk Qa9 QaB Qmz QcQ Qdm QaT Qkv QfV Qtd QjL Qga.

Import QrL QY QT Qah QbZ Qda Qci QdO Qd9 Qd3 Qce Qjt QZ QlN QjU QaF QmU QqQ Qiy QoB Qq5 QbI QaU QbT QaL Qns Qdk Qk1 Qab QaE Qbn QgI Qpo Qer Qj4 QdG QpQ Qew QqT Qeh Qj3 Qaf QdK Ql9 Qiu Qb7 QmD Qcy Qaa Qat QkT Qp3 QlL Qgy Qjy Qq0 Qam Qay QjH Qe7 Qk0 Qjj QtI Qdg Qau Qb3 Qs2 Qua QjM QvK Qu7 QpI Qil Qjk Quk Qvh Qvc QtU QvM QvO QvR Qrt.
Import QrQ Qe4 QtJ QoF QnX QhA QoI BBPc QrY BBJump BBSwap Qr8 Qsa Qsb Qrv Qqk BBCopy QqV QfA Qff Qcf Qh9 QkA QvY QvZ.
Import Qxc Qzp Qv5 Qwa Qv1 Qm8 QkR Qny Qt5 Qnp Qn2 Qhl Qyt Qcn Qmh QwU Qik Qln QnW Qax QcR Qo6 QeM QeO Qfm QiJ Qij Qde Qh3 Qdh QpG Qcm QAc Qzy QBq QAl QAg QBm Qyv QjF Qlk QzY Qdr Qid Quq QfJ Qef Qb6 Qar Qet QcA QaJ QaX Qb4 QbY QbM Qaj QQ QbP Qkz Qai QJ Qac Qfy QAL QwE Qie Qia QhH Qs6 QxL QeN Qmc QaR QN QG Qd8 QnI QtX Qav QmR Qas QyB Qee QlF Qly Qus QdX QdH Qk6 QaV Qzq QyO.
Open Scope N_scope.
Import QdZx QdbC QdZw.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem creation_round_pairs d input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
YqU start x bs pl rows n bo arr tx log buf msg fence first floor ->
(forall ev rec tail,YaK x ev rec tail ->YkZ bs tx msg fence first x ev) ->
reached QG.entry_call start YA s ->Yl s=Yl x ->
late_run lower YA s ->
reached YA s(Yff d)h ->Yl h=Yl s ->pairs_ok(Yff d)h.
Proof.
intros D start U Prior(Geo&Bank&Keys& (Full&Stack&Owned&Order) &Journal0&Store)Target Site Begin Late Hit Eq.
pose proof Bank as(ev&rec&tail&root&stack&Exec&Nest&Spill&_&_&Bf&_).
pose proof Journal0 as(Runtime0&_&Before&After& (e&rr&aa&ak&_&_&_&L0) &Core0&Links0&Names0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
assert(Eg:globals s=globals x)by exact(f_equal(@globals 64 _)Begin).
assert(Em:memory s=memory x)by exact(f_equal(@memory 64 _)Begin).
pose proof L0 as(Start0&Runtime1& (hq&Rows0) &Child0).
pose proof(proj1 Exec)as(Ev&Cur&_).
assert(e=ev)as ->by(pose proof(proj1 Start0)as E0;unfold YF in E0,Ev;rewrite E0 in Ev;now injection Ev).
assert(rr=rec)as ->by(pose proof(proj1(proj2 Start0))as E0;rewrite E0 in Cur;now injection Cur).
assert(Chain:YaK x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(Yhg x s root stack ev rec tail l Nest(f_equal(@Yy _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:Yad s ev)by(change(Yad(Yl s)ev);rewrite Begin;exact Bf).
pose proof(Yh2 bs pl rows n bo arr tx log buf msg fence first x s _ Begin(Store ev rec tail Chain))as Old.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YfT bs tx msg fence first x s ev Begin(Target ev rec tail Chain))as Ta.
pose proof(Yia start x bs tx msg fence first Full Stack Owned)as(AllRes&Logs).
pose proof(Yko x s bs tx msg fence first _ Em Eg(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.
 
assert(Runtime:Yam s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(YpJ s bs pl rows n bo arr tx log buf msg fence first _ Old). }
assert(Core:YoK s)by exact(Yqz x s Begin Core0).
assert(Links:Yaw s)by exact(Yce x s Begin Links0).
pose proof Runtime as(hp&old&fresh&warm&Ptr&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(Yk5 input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D Site(Yh7 s _ _ _ _ _ _ _ _ _ _ _ _ Runtime Core))as Layout.
assert(Ca:YaK s ev rec tail).
{ unfold YaK;rewrite Eg;exact(conj Ev(conj Cur(Yip x s ev rec _ Em Spill))). }
assert(Reads:YbW s bs tx).
{ destruct Core as(b1&t1&B1&T1&_&Rd);rewrite Bs in B1;injection B1 as<-;rewrite Ts in T1;injection T1 as<-;exact Rd. }
destruct(Links bs tx Bs Ts)as(Tf&Tl&_).
assert(Indexed:Ybu s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(conj Runtime(conj Reads(conj Tf Tl))).
assert(Jn:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite Eg;exact(proj1 Names0)).
assert(Ls:YgT s ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak).
{ exact(Yil x s ev rec _ _ _ _ _ _ _ _ _ _ _ _ _ _ Begin L0). }
 
destruct(Yjt input ctxt s0 k s D Site)as(block&kb&_&_&_&Key&_).
destruct(YmF input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)
as(_&ws&prior&_&Work&_&_&_&Cache&_).
assert(OwnerS:exists own,Y7 s bs tx msg fence first own/\
forall p r,List.In(p,r)(cons(ev,rec)tail) ->forall b len,YcI s p b len ->own b len/\w2n msg+176<=w2n b).
{ destruct Owned as(regions&Owner&All).
exists regions;split;[exact(Ya1 x s bs tx msg fence first Begin regions Owner)|].
intros p r I b len Item.
change(YcI(Yl s)p b len)in Item;rewrite Begin in Item.
exact(conj(All ev rec tail Chain p r I b len Item)(Stack ev rec tail Chain p r I b len Item)). }
destruct(YIT s bs pl rows n bo arr tx log buf msg fence first _ ws prior kb Old OwnerS Res ltac:(lia)Cache)
as(Reg0&item&address&inner&Place&Gaps&Loc&High&Rows&Sep).
destruct(evaluate(YA,s))as[ow u]eqn:Run.
pose proof(Late _ _ Run)as Low.
pose proof(evaluate_clock _ _ _ _ Run)as Less.
assert(Base:base_addr start=n2w sourceBase)by(unfold start;cbn[base_addr set_clock];rewrite(Yae _ _ _ D);reflexivity).
pose proof(YyG start s lower M Base U Prior Site ltac:(lia))as Arena.
pose proof Runtime as(_&_&_&_&_&_&_&Fit0&_).
pose proof(Yy4 input ctxt s0 k s bs tx log D M Site Bs Ts Jn Fit0)as KeyGap.
pose proof Ls as(_&_&Child&Wl).
pose proof(Ybp s ev 168)as C1;pose proof(Ybp s msg 152)as C2.
assert(Same:Yj s ev 168=Yj s msg 152)by(rewrite C1,C2;exact(f_equal panSem.Word(proj1 Wl))).
assert(Slot:YjK s msg 152).
{ destruct OwnerS as(own&R&_).
destruct Child as(floor0&Access).
intros h0 Ptr0.
destruct(YxN s bs tx h0 msg fence first own ev floor0 aa ak R Ptr0 Access(proj1 Wl)(proj2 Wl))as(A&_&_&_&Ra&_).
exists aa;split;[rewrite C2,<-(proj1 Wl),A;reflexivity|exact Ra]. }
refine(creation_pairs(item,(0,address))(YnQ s((ev,rec)::tail))ws kb root stack tail l input ctxt s0 k lower s u h ev rec bs pl rows n bo arr tx log msg fence first buf d
D Work KeyGap(proj1 Work)Before After U Prior Site Hit Eq Run Low Nest X Arena Buf Layout Ta Res Same Slot Jn Tf Tl _).
split;[exact Reg0|].
exists item,address,inner.
refine(conj Place(conj Gaps(conj Loc(conj High(conj _(conj Sep(conj eq_refl eq_refl))))))).
unfold Yse;cbn[fst snd];rewrite N.max_0_r;exact Rows.
Qed.
End QdbD.

Module QdbE.
Import Qv8 QlD QrG QfT Qm7 Qia QrH.
Import BBCopy QaM.
Import Qaa Qac Qe7 Qvd Qr3 QuN QrT Qfn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QaA QeC QfY QiF Qdg Qar Qb8 QhB Qd1 QU QdC Qh0 Qan QaJ QaX Qbe QaF QoH Qa4 QQ QaL Qcm Qai Qcu Qer Qew QdK QJ Qag QtQ QuG Qra Qov Qmq Qp7 Qjf Qiv Qso Qlg QqW QuQ Qu8 Qtx Qj1 QkC QkK QcJ Qcf Qcy QaR QN QhQ QG Qba Qaz Qct QtO Qe4 Qsv QfA Qq6 QdD Qie QrS Qlq QuV QrB Qae Qaj QjL Qga Qhl QbB Qab QT QaI Qrz QqX Qvj QuK Qvi QpS QuH QrU QaC Qr9 Qvm QcO Qkt QkO.




Import ffi.
Import Base.
Import SourceSemantics.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qae Qap QiP QfN Qu6 Qma Qj6 Qji.


Import Qa2 Qdh QgC QeC QbP QbY Qa0 Qeg Qcx Qd1 QaD QkG QbH QaY QkB QbC Qk8 Qix Qnm QlQ Qh0 Qct QmT Qpk QmO QcJ Qkq Qqc QuU QdD Qwu Qwx Qq9 Qy1 QyT QoM QlB Qpj Qw6 QyF QAj QwA Qlg Qv0 Qlq QsR QkO QuI Quv Qur Qut QxM QaM Qaz Qrf Qtq QsA Qtg QaC Qtp Qtu QsY Qsf Qtk QoP Qtj.

Import Qtt.

Import QU Qar.

Import QaX Qbm.

Import Qbe Qnt Qav Qcz QcO QlT Qo3 Qid Qlc QdH QkM QaJ Qi7 QiR Qnz Qlx QdL QgF Qcg QdB Qng QpA Qad Qme Qrn Qbj QoC Qpz Qan QrK Qi4 QiF QfY Qba Qqj Qfv Qse Qcu Qok QbB Qcm Qc4 Qa4 Qb4 Qak Qi5 Qju Qne QcL Qcd QcE Qbk Qa9 QaB Qmz QcQ Qdm QaT Qkv QfV Qtd QjL Qga.

Import QrL QY QT Qah QbZ Qda Qci QdO Qd9 Qd3 Qce Qjt QZ QlN QjU QaF QbM QmU QqQ Qiy QoB Qq5 QbI QaU QbT QaL Qns Qdk Qk1 Qab QaE Qbn QgI Qpo Qer Qj4 QdG QpQ Qew QqT Qeh Qj3 Qaf QdK Ql9 QJ Qac Qiu Qb7 QmD Qcy Qaa Qat Qd8 QkT Qp3 QlL Qgy Qjy Qq0 Qam Qay QjH Qe7 Qk0 Qjj QtI Qdg Qau Qb3 Qaj Qs2 QQ Qai Qua QN QjM QG QvK Qu7 QpI Qil Qjk Quk Qvh Qvc QtU QvM QvO QvR Qrt.
Import QrQ Qe4 QtJ QoF QnX QhA QoI BBPc QrY BBJump BBSwap Qr8 Qsa Qsb Qrv Qqk BBCopy QqV QfA Qff Qcf Qh9 QkA QvY QvZ.
Import Qxc Qzp Qv5 Qwa Qv1 Qm8 QkR Qny Qt5 Qnp Qn2 Qhl.
Import panSem.
Import Qyt Qcn Qmh QwU Qik Qln QnW Qax QcR Qo6 QeM QeO Qfm QiJ Qij Qde Qaj QQ Qh3 QaJ Qdh QaX Qb4 QpG Qcm QAc Qzy QBq QAl QAg.
Open Scope N_scope.
Import QBm Qlk Qga Qff Qgn Qba Qf5 QAg Qzy QAl QpG Qa2 QHM QjF Q2k Qzq Qyv QtX Qa6i Qda6 QdZv QdaE QdZx QdVk QdVl Qdb5 Qdb8 QdbD QdZw.
Local Opaque evaluate Yi guestAst evaluate_decls.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Definition opcode_pairs(f:funname)(k:N):Prop:=covered_starts(fun _ _ s0 r=>YjG 3 s0 r ->
forall head x s h,opcode_place(set_clock r s0)head x s h(bodyof f)k ->fst(evaluate(YA,s))=None ->pairs_ok(bodyof f)h).
Lemma metered_dispatch(x s:S):YlJ x ->Yl s=Yl x ->
forall ev,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Ydy s ev/\spendable s ev<=30000002.
Proof.
intros(base&credit& (Pot&ev0&rec&Act&_&Al&_) &Few)Eq ev Ev.
assert(ev0=ev)as ->.
{ unfold YF in Act;rewrite(f_equal(@globals 64 _)Eq:globals s=globals x)in Ev;rewrite Ev in Act;injection Act as Act;exact(eq_sym Act). }
pose proof(YlC8 x ev credit Act Pot)as Low.
split;[apply(YrQ x s ev Al);now rewrite(f_equal(@memory 64 _)Eq:memory s=memory x)|].
unfold spendable,Ybi,Yj in*;rewrite(f_equal(@memory 64 _)Eq:memory s=memory x);lia.
Qed.
Lemma paid_pairs_covered op f k:(op=241 \/op=242) ->bodyof f=Yh(Yaz op) ->opcode_pairs f k.
Proof.
intros Op B;unfold opcode_pairs,opcode_place;rewrite B.
refine(YbZ _ _ _(YaA _ _ covered_ground_holds(YaA _ _ Ysd YlC9))).
intros input ctxt s0 r((D&_&_&U&P&_) &Targets&Meters)E head x s h(Hd&Open&Pre&On&Late&Site&Begin&_&Hit&Eq)Whole.
destruct(Targets head x Hd Open Pre On Late)as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&O&Ta).
refine(paid_round_pairs op input ctxt s0 r 1 x s h bs pl rows n bo arr tx log buf msg fence first floor D U P O Ta Site Begin _ Whole(metered_dispatch x s(Meters head x Hd Pre On Late)Begin)Op Hit Eq).
intros o t Run;pose proof(late_everywhere 3 s0 r E _ s Site o t Run);lia.
Qed.
Lemma quiet_pairs_covered b f:bodyof f=Yh(Yaz(quiet_op b)) ->opcode_pairs f(quiet_op b).
Proof.
intros B;unfold opcode_pairs,opcode_place;rewrite B.
refine(YbZ _ _ _(YaA _ _ covered_ground_holds(YaA _ _ Ysd YlC9))).
intros input ctxt s0 r((D&_&_&U&P&_) &Targets&Meters)E head x s h(Hd&Open&Pre&On&Late&Site&Begin&Fetch&Hit&Eq)Whole.
destruct(Targets head x Hd Open Pre On Late)as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&O&Ta).
refine(quiet_round_pairs b input ctxt s0 r 1 x s h bs pl rows n bo arr tx log buf msg fence first floor D U P O Ta Site Begin _ Whole(metered_dispatch x s(Meters head x Hd Pre On Late)Begin)Fetch Hit Eq).
intros o t Run;pose proof(late_everywhere 3 s0 r E _ s Site o t Run);lia.
Qed.
Lemma creation_pairs_covered(d:bool)f k:bodyof f=Yff d ->opcode_pairs f k.
Proof.
intros B;unfold opcode_pairs,opcode_place;rewrite B.
refine(YbZ _ _ _(YaA _ _ covered_ground_holds Ysd)).
intros input ctxt s0 r((D&_&_&U&P&_) &Targets)E head x s h(Hd&Open&Pre&On&Late&Site&Begin&_&Hit&Eq)_.
destruct(Targets head x Hd Open Pre On Late)as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&O&Ta).
refine(creation_round_pairs d input ctxt s0 r 1 x s h bs pl rows n bo arr tx log buf msg fence first floor D U P O Ta Site Begin _ Hit Eq).
intros o t Run;pose proof(late_everywhere 3 s0 r E _ s Site o t Run);lia.
Qed.
Theorem launch_pairs:List.Forall(fun c=>opcode_pairs(fst c)(snd c))launch_codes.
Proof.
unfold launch_codes;repeat apply List.Forall_cons;try apply List.Forall_nil;cbn[fst snd].
- apply(creation_pairs_covered false);vm_compute;reflexivity.
- apply(paid_pairs_covered 241);[left;reflexivity|vm_compute;reflexivity].
- apply(paid_pairs_covered 242);[right;reflexivity|vm_compute;reflexivity].
- apply(quiet_pairs_covered true);vm_compute;reflexivity.
- apply(creation_pairs_covered true);vm_compute;reflexivity.
- apply(quiet_pairs_covered false);vm_compute;reflexivity.
Qed.
 
Definition open_users:list funname:=Eval vm_compute in Nat.iter 24(fun l=>List.filter(fun f=>negb(named(List.map fst launch_codes)f))(more_users l))[strlit "pre_bls_pairing"].
Definition round_apart f:=negb(in_list open_users f).
Example round_closed:forallb(Ywg(List.map fst launch_codes)pair_mark round_apart)(functions guestAst)=true/\excludes_site pair_mark round_apart YV=true.
Proof. split;vm_compute;reflexivity. Qed.
Theorem late_pairs:
covered_starts(fun _ _ s0 k=>YjG 3 s0 k ->forall h t,reached QG.entry_call(set_clock k s0)YV h ->evaluate(YV,h)=(None,t) ->pairs_ok YV h).
Proof.
pose proof(covered_list(fun c _ _ s0 r=>YjG 3 s0 r ->forall head x s h,opcode_place(set_clock r s0)head x s h(bodyof(fst c))(snd c) ->fst(evaluate(YA,s))=None ->pairs_ok(bodyof(fst c))h)
_ launch_pairs)as All.
refine(YbZ _ _ _(YaA _ _ covered_ground_holds(YaA _ _ stopped_rounds All))).
intros input ctxt s0 r((D&C0&_) &Stopped&Codes)E h t At Done0.
set(start:=set_clock r s0)in*.
destruct(YAQ start h C0 At)as(head&x&Hd&Pre&On&Eh).
assert(Ch:code h=Yi)by exact(YkL start _ _ h C0 At).
assert(Late:2<=clock x).
{ pose proof(late_start _ _ _(late_everywhere 3 s0 r E _ h At))as L;rewrite Eh in L;change(3<=clock x-1)in L;lia. }
intros e0 He0.
destruct(YtY(List.map fst launch_codes)pair_mark round_apart(proj1 round_closed)YV h blue_pair e0 Ch(proj2 round_closed)He0 pair_marked)
as(f&c&y&args&b&ls&rt&N&Ac&Here&En&Inside).
refine((_:pairs_ok b(set_locals ls(dec_clock y)))e0 Inside).
assert(Cy:code y=Yi)by exact(YkL h _ _ y Ch Ac).
pose proof(entry_code y f args b ls rt Cy En)as Eb.
assert(Which:exists k,List.In(f,k)launch_codes).
{ unfold named in N;apply List.existsb_exists in N as(g&I&Eg);apply bool_decide_spec in Eg;subst g.
apply List.in_map_iff in I as((g&k) & <- &I);exists k;exact I. }
destruct Which as(k&I).
subst b;pose proof(proj1(List.forallb_forall _ _)round_codes_checked(f,k)(or_intror I))as Ck.
destruct(YlC7 f k h y t c args(bodyof f)ls rt Done0 Ck Ch Ac Here En)as(pc&Site&Whole&Stop&Fetch&Hit&Eq).
refine(Codes(f,k)I E head x _ _ _ Whole).
split;[exact Hd|split].
{ intro Done;refine(stopped_no_dispatch head h Done _ Stop);rewrite Eh,(Stopped head x Hd Done Pre On Late);reflexivity. }
split;[exact Pre|split;[exact On|split;[exact Late|split;[exact(Yn _ _ _ _ _ _ At Site)|split;[|split;[exact Fetch|split;[exact Hit|exact Eq]]]]]]].
rewrite Eh;reflexivity.
Qed.
Definition done_pairs:Prop:=covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call(set_clock k s0)YV s ->
evaluate(YV,s)=(None,t) ->forall e,reached YV s blue_pair e ->mapped e ->frame_values e).
Theorem done_pairs_hold:done_pairs.
Proof.
refine(YkhQ 3 _ _ late_pairs _).
intros input ctxt s0 k _ B s t At Run e He _.
pose proof(B(raised 3 s)(raised 3 t)(YMD 3 _ _ _ _ At)(YXW 3 _ _ _ _ Run ltac:(discriminate))(raised 3 e)(YMD 3 _ _ _ _ He))as V.
exact V.
Qed.
End QdbE.

Module QdbF.
Import Qv8 QlD QrG QfT Qm7 Qia QrH.
Import BBCopy QaM.
Import Qaa Qac Qe7 Qvd Qr3 QuN QrT Qfn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QaA QeC QfY QiF Qdg Qar Qb8 QhB Qd1 QU QdC Qh0 Qan QaJ QaX Qbe QaF QoH Qa4 QQ QaL Qcm Qai Qcu Qer Qew QdK QJ Qag QtQ QuG Qra Qov Qmq Qp7 Qjf Qiv Qso Qlg QqW QuQ Qu8 Qtx Qj1 QkC QkK QcJ Qcf Qcy QaR QN QhQ QG Qba Qaz Qct QtO Qe4 Qsv QfA Qq6 QdD Qie QrS Qlq QuV QrB Qae Qaj QjL Qga Qhl QbB Qab QT QaI Qrz QqX Qvj QuK Qvi QpS QuH QrU QaC Qr9 Qvm QcO Qkt QkO.




Import ffi.
Import Base.
Import SourceSemantics.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qae Qap QiP QfN Qu6 Qma Qj6 Qji.


Import Qa2 Qdh QgC QeC QbP QbY Qa0 Qeg Qcx Qd1 QaD QkG QbH QaY QkB QbC Qk8 Qix Qnm QlQ Qh0 Qct QmT Qpk QmO QcJ Qkq Qqc QuU QdD Qwu Qwx Qq9 Qy1 QyT QoM QlB Qpj Qw6 QyF QAj QwA Qlg Qv0 Qlq QsR QkO QuI Quv Qur Qut QxM QaM Qaz Qrf Qtq QsA Qtg QaC Qtp Qtu QsY Qsf Qtk QoP Qtj.

Import Qtt.

Import QU Qar.

Import QaX Qbm.

Import Qbe Qnt Qav Qcz QcO QlT Qo3 Qid Qlc QdH QkM QaJ Qi7 QiR Qnz Qlx QdL QgF Qcg QdB Qng QpA Qad Qme Qrn Qbj QoC Qpz Qan QrK Qi4 QiF QfY Qba Qqj Qfv Qse Qcu Qok QbB Qcm Qc4 Qa4 Qb4 Qak Qi5 Qju Qne QcL Qcd QcE Qbk Qa9 QaB Qmz QcQ Qdm QaT Qkv QfV Qtd QjL Qga.

Import QrL QY QT Qah QbZ Qda Qci QdO Qd9 Qd3 Qce Qjt QZ QlN QjU QaF QbM QmU QqQ Qiy QoB Qq5 QbI QaU QbT QaL Qns Qdk Qk1 Qab QaE Qbn QgI Qpo Qer Qj4 QdG QpQ Qew QqT Qeh Qj3 Qaf QdK Ql9 QJ Qac Qiu Qb7 QmD Qcy Qaa Qat Qd8 QkT Qp3 QlL Qgy Qjy Qq0 Qam Qay QjH Qe7 Qk0 Qjj QtI Qdg Qau Qb3 Qaj Qs2 QQ Qai Qua QN QjM QG QvK Qu7 QpI Qil Qjk Quk Qvh Qvc QtU QvM QvO QvR Qrt.
Import QrQ Qe4 QtJ QoF QnX QhA QoI BBPc QrY BBJump BBSwap Qr8 Qsa Qsb Qrv Qqk BBCopy QqV QfA Qff Qcf Qh9 QkA QvY QvZ.
Import Qxc Qzp Qv5 Qwa Qv1 Qm8 QkR Qny Qt5 Qnp Qn2 Qhl.
Import panSem.
Import Qyt Qcn Qmh QwU Qik Qln QnW Qax QcR Qo6 QeM QeO Qfm QiJ Qij Qde Qaj QQ Qh3 QaJ Qdh QaX Qb4 QpG Qcm QAc Qzy QBq QAl QAg.
Open Scope N_scope.
Import QBm Qlk Qga Qff Qgn Qba Qf5 QAg Qzy QAl QpG Qa2 QHM QjF Q2k Qzq Qyv QtX Qa6i Qda6 QdZv QdaE Qdan QdVk QdVl Qdas Qdav Qdb0 QdZw.
Local Opaque evaluate Yi guestAst evaluate_decls.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 


Definition done_pairs:Prop:=covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call(set_clock k s0)YV s ->
evaluate(YV,s)=(None,t) ->Qdal.pairs_funded YV s).

Theorem done_pairs_hold:done_pairs.
Proof.
refine(YbZ _ _ _(YaA _ _(YaA _ _ Qdak.YlK5 QdbE.done_pairs_hold)QdW7.done_pairs_hold)).
intros input ctxt s0 k[[A B]P]s t At Run;split;[exact(conj(A s t At Run)(B s t At Run))|exact(P s t At Run)].
Qed.
End QdbF.

Module QdbG.


Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG QjJ QjC Qis QyL QG1 QaE Qat Qqo QN QT QQ QJ Qaj Qei Qzl QsL Qob QIA QHq QGq Qb0 Qw8 Qmx QFi QHr Quc QhA QjQ QGA QsB QG0 Qod QmV Qbi Qbe QaL Qw9 QGl QG5 QHc QaX QnU QtR Qwc Qsj Qgq QcT QHw QcV QBB Qvv QHe Qcy Qof QGm Qba Qom Qi6 QGy Qam QjN Qn0 Qqf Qja Qav Qqs Qij QeM QeO Qlh Qo8 Qoq Qfm QJm QiJ QsD QLi Qa4 QsH QjS QeA Qc9 Qc7 Qaa.

Import QLp Qgk QNb QEA QMl QB5 QyV QJ Qaa QL5 QMr QJ0 QNz QNj QMR Qfm QkJ QFB QMZ QNn Qld QNX QL7 Qrp Qq1 QuZ QkL QaX QbS Qc2 QOp Qpb QtV QxZ Qfp QsZ.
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
Import Qbc QzH QT Qaw QU QZ Qay Qap QaD QN QQ Qdt Qak QaG QaK Qbf Qat QaE QhP QaZ QaH QY Qa6 Qqn QeV QEG QEL Qx0 Qc0 QhY Qbm QeX QmG Qc7 QaJ Qwj QcK Qdh Qac QbL Qb4 Qx4 Qa0.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG QjJ QjC Qis QyL QG1 QaE Qat Qqo QN QT QQ QJ Qaj Qei Qzl QsL Qob QIA QHq QGq Qb0 Qw8 Qmx QFi QHr Quc QhA QjQ QGA QsB QG0 Qod QmV Qbi Qbe QaL Qw9 QGl QG5 QHc QaX QnU QtR Qwc Qsj Qgq QcT QHw QcV QBB Qvv QHe Qcy Qof QGm Qba Qom Qi6 QGy Qam QjN Qn0 Qqf Qja Qav Qqs Qij QeM QeO Qlh Qo8 Qoq Qfm QJm QiJ QsD QLi Qa4 QsH QjS QeA Qc9 Qc7 Qaa.

Import QLp Qgk QNb QEA QMl QB5 QyV QJ Qaa QL5 QMr QJ0 QNz QNj QMR Qfm QkJ QFB QMZ QNn Qld QNX QL7 Qrp Qq1 QuZ QkL QaX QbS Qc2 QOp Qpb QtV QxZ Qfp QsZ QQp QU QaD Qb4 Qdh Qx4 Qa0 QDK Q2E QmM QEK Q2M Q2l QQW QFC QFH QTW QBZ QCP Q3C Q3v QCH Q1U QWu Q3D Q3E Qdal.
Open Scope N_scope.
Local Opaque walk known Ydo Yg4.
Lemma hot_rate_lift {F} root(start:state 64 F)p n:
floor_ok p=true ->Yb7 QdZW.witness_rate root start p n ->
Yb7 lean_rate root start p n.
Proof.
intros B Pay u Site Mu H r t j Run Nt W.
destruct(Pay u Site Mu H _ _ _ Run Nt W)as(L&G).
split;[|exact G].
assert(Le:QdZW.witness_rate<=lean_rate)by(vm_compute;discriminate).
unfold owed in*;destruct(resumes r)eqn:R;[|nia].
pose proof(proj1(YhK p u t r B Mu H Run R));nia.
Qed.
Lemma hot_valid {F} root(start:state 64 F):
Yeh QdZW.witness_rate root start(Qld.Ycq QdZZ.hot_layers) ->
List.Forall(YdY lean_rate root start)QdZZ.hot_rows.
Proof.
intros Env;constructor;[|constructor;[|constructor]].
- intros ps body sh D s vs Site M H _ _ _.
change(FLOOKUP Yi(strlit "op_sstore")=Some(ps,(body,sh)))in D.
pose proof(Env _ _ _ _ _ D(proj1 QdZZ.hot_prices_checked))as P.
assert(B:floor_ok body=true)by(vm_compute in D;injection D as _<- _;vm_compute;reflexivity).
exact(hot_rate_lift root start body _ B P s Site M H).
- intros ps body sh D s vs Site M H _ _ _.
change(FLOOKUP Yi(strlit "op_sload")=Some(ps,(body,sh)))in D.
pose proof(Env _ _ _ _ _ D(proj2 QdZZ.hot_prices_checked))as P.
assert(B:floor_ok body=true)by(vm_compute in D;injection D as _<- _;vm_compute;reflexivity).
exact(hot_rate_lift root start body _ B P s Site M H).
Qed.

Import Qdam QWi QDj.
Definition split_rows price m:=YiW lean_rate(known m sharp_rows)Yg4 200 YUn(QdZZ.hot_rows++YlC2 lean_rate m[YhX price]).
Lemma split_cost {F} root(start:state 64 F)m R n:
(forall f args out,known m sharp_rows f args=Some out ->YDb root start f args out) ->
List.Forall(YdY lean_rate root start)R ->
YFs lean_rate m R split_all=Some n ->
Yb7 lean_rate root start(Yh guestFn_op_dispatch)n.
Proof.
intros A B C s Site M H r t k Run Nt W.
destruct(Yl7h s(strlit "op")split_all eq_refl)as(a&Ia&Kn).
destruct(YNA(YTr lean_rate m R)split_all n a C Ia)as(j&Q&Le).
unfold YTr in Q.
destruct(walk_ok lean_rate _ Yg4 R root start A
(YmB root start)B 200%nat _ _ _ s Q Site M H Kn r t k Run Nt W)as(Pay&Out).
split;[lia|exact Out].
Qed.
Definition dispatch_quote price:=let m:=Ydo YoL in YFs lean_rate m(split_rows price m)split_all.

 
Definition done_flat:N:=Eval vm_compute in match dispatch_quote pre_new with Some n=>n|None=>0 end.
Definition done_select:N:=Eval vm_compute in match paid_quote(YaX(Ydo YoL)) [(dispatch_name,done_flat)]YfU with Some n=>n|None=>0 end.
Print done_select.
Lemma done_checked:dispatch_quote pre_new=Some done_flat.
Proof. vm_compute;reflexivity. Qed.
Lemma done_select_ok:paid_quote(YaX(Ydo YoL)) [(dispatch_name,done_flat)]YfU=Some done_select.
Proof. vm_compute;reflexivity. Qed.
Theorem marked_dispatch {F} root(start:state 64 F)gs price q:
YdY lean_rate root start(YhX price) ->
(let m:=Ydo gs in YFs lean_rate m(split_rows price m)split_all=Some q) ->
List.Forall(YbV root start)gs ->
Yeh QdZW.witness_rate root start(Qld.Ycq QdZZ.hot_layers) ->
Yb7 lean_rate root start(Yh guestFn_op_dispatch)q.
Proof.

intros Pre Check G E.
refine(split_cost root start _ _ _(Ylj _ _ _ G)_ Check).
unfold split_rows;apply Ysb;[exact(Ylj _ _ _ G)|apply YmB|].
apply List.Forall_app;split;[exact(hot_valid _ _ E)|].
unfold YlC2;apply Ysb;[exact(Ylj _ _ _ G)|apply YmB|constructor;[exact Pre|constructor]].
Qed.
Definition exit_rows m:=YiW lean_rate(known m sharp_rows)Yg4 200 Y44[].
Definition exit_cost m:=walk lean_rate(known m sharp_rows)Yg4(exit_rows m)200[]Ybv.

Definition lower_given:=List.app restore_given[(strlit "destroy_storage",Yn7)].
Definition revert_exit_flat:N:=Eval vm_compute in match exit_cost(Ydo lower_given)with Some n=>n|None=>0 end.
Print revert_exit_flat.
Lemma revert_exit_checked:YfN(exit_cost(Ydo lower_given))revert_exit_flat=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque normal_quote_using Ydo YaX Ybv walk known Yg4.
Lemma revert_exit_paid {F} root(start:state 64 F):
List.Forall(YbV root start)lower_given ->
Yb7 lean_rate root start Ybv revert_exit_flat.
Proof.
intros G s At M H.
refine(walk_ok lean_rate _ Yg4 _ root start(Ylj _ _ _ G)
(YmB root start)_ 200%nat _[]_ s(Ygh _ _ revert_exit_checked)At M H _).
- unfold exit_rows;apply Ysb;[exact(Ylj _ _ _ G)|apply YmB|constructor].
- intros x a v A;discriminate A.
Qed.

Import QdW7.
Definition done_exit:=2+(1+(28+revert_exit_flat)).
Definition finished_rounds price:=covered_starts(fun _ _ s0 k=>forall s t,
reached QG.entry_call(set_clock k s0)YV s ->
evaluate(YV,s)=(None,t) ->mapped s ->has_heap s ->Yfx lean_rate s YV price).
Theorem finished_dear:Yw3 YV(Yh guestFn_destroy_storage)Yn7 ->YsJ Yie ->finished_rounds done_exit.
Proof.
intros Sm Given;refine(YbZ _ _ _(YaA _ _(YaA _ _(YaA _ _ Given QdbF.done_pairs_hold) (YaA _ _ Sm scratch_inside_rounds)) (YaA _ _ QdZZ.hot_environment(YaA _ _ Yl7D undo_inside_rounds)))).
intros input ctxt s0 k(((G&Pair) &Site&Union) &E&Logs&Undo)s t At Run M H.
specialize(G s At).
assert(Gm:List.Forall(YbV YV s)YoL).
{ constructor;[refine(Yg2 _ _ "destroy_storage" _ _ _(Site s At));vm_compute;reflexivity|exact(List.Forall_inv_tail G)]. }
assert(B:Yeh QdZW.witness_rate YV s(Qld.Ycq QdZZ.hot_layers)).
{ intros f ps body rt n D Q;exact(YlA _ _ _ _ _ _ _ At(E f ps body rt n D Q)). }
assert(P:Yeh lean_rate YV s(Qld.Ycq[(dispatch_name,done_flat)])).
{ apply YHV.
- intros f ps body rt n D Q;discriminate Q.
- intros ps body rt D;rewrite Y2K in D;injection D as _<- _;exact(marked_dispatch _ _ YoL pre_new done_flat(Qdam.pre_entry _ _ _(run_precompile_paid _ _ G(Pair s t At Run)))done_checked Gm B). }

pose proof(YLV _ _ _ Gm)as Env.
assert(GU:List.Forall(YbV YV s)scratch_given).
{ apply List.Forall_app;split;[exact G|constructor;[|constructor]].
refine(Yg2 _ _ "htab_union_into" _ _ _(Union s At));vm_compute;reflexivity. }
assert(G2:List.Forall(YbV YV s)new_given).
{ constructor;[|exact G].
refine(Yg2 _ _ "incorporate_child_on_success" YXC scratch_merge_flat _(scratch_merge_reached _ _ GU(Logs s At))).
vm_compute;reflexivity. }
assert(G3:List.Forall(YbV YV s)restore_given).
{ apply List.Forall_app;split;[exact G2|constructor;[|constructor]].
refine(Yg2 _ _ "state_restore" _ _ _(Undo s At));vm_compute;reflexivity. }
assert(G4:List.Forall(YbV YV s)lower_given).
{ apply List.Forall_app;split;[exact G3|constructor;[exact(List.Forall_inv Gm)|constructor]]. }
assert(Sq:reached YV s(Seq YfU Ybv) (Ya5 s)).
{ refine(reached_child _ _ _ _ _ _(reached_root _ _) (QJ.dec_run(strlit "done")One(panLang.Const(n2w 0)) (Seq YfU Ybv)s(ValWord(n2w 0))eq_refl eq_refl)). }
refine(dec_at lean_rate s(strlit "done")One(panLang.Const(n2w 0)) (ValWord(n2w 0)) (Seq YfU Ybv) (1+(28+revert_exit_flat))eq_refl _).
refine(Yl6o _ s done_select revert_exit_flat _(proj1 M)M H _(N.le_refl _)_ _).
- vm_compute;discriminate.
- exact(paid_quote_ok _ _ _ _ _ _ _ Env P done_select_ok _(reached_child _ _ _ _ _ _ Sq(seq_left_run _ _ _))M H).
- intros u L Hu.
exact(revert_exit_paid _ _ G4 u(reached_child _ _ _ _ _ _ Sq(seq_right_run _ _ _ _ L)) (YQ _ _ _ _ L(M:mapped(Ya5 s)))Hu).
Qed.
End QdbG.

Module QdbH.


Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG QjJ QjC Qis QyL QG1 QaE Qat Qqo QN QT QQ QJ Qaj Qei Qzl QsL Qob QIA QHq QGq Qb0 Qw8 Qmx QFi QHr Quc QhA QjQ QGA QsB QG0 Qod QmV Qbi Qbe QaL Qw9 QGl QG5 QHc QaX QnU QtR Qwc Qsj Qgq QcT QHw QcV QBB Qvv QHe Qcy Qof QGm Qba Qom Qi6 QGy Qam QjN Qn0 Qqf Qja Qav Qqs Qij QeM QeO Qlh Qo8 Qoq Qfm QJm QiJ QsD QLi Qa4 QsH QjS QeA Qc9 Qc7 Qaa.

Import QLp Qgk QNb QEA QMl QB5 QyV QJ Qaa QL5 QMr QJ0 QNz QNj QMR Qfm QkJ QFB QMZ QNn Qld QNX QL7 Qrp Qq1 QuZ QkL QaX QbS Qc2 QOp Qpb QtV QxZ Qfp QsZ.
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
Import Qbc QzH QT Qaw QU QZ Qay Qap QaD QN QQ Qdt Qak QaG QaK Qbf Qat QaE QhP QaZ QaH QY Qa6 Qqn QeV QEG QEL Qx0 Qc0 QhY Qbm QeX QmG Qc7 QaJ Qwj QcK Qdh Qac QbL Qb4 Qx4 Qa0.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG QjJ QjC Qis QyL QG1 QaE Qat Qqo QN QT QQ QJ Qaj Qei Qzl QsL Qob QIA QHq QGq Qb0 Qw8 Qmx QFi QHr Quc QhA QjQ QGA QsB QG0 Qod QmV Qbi Qbe QaL Qw9 QGl QG5 QHc QaX QnU QtR Qwc Qsj Qgq QcT QHw QcV QBB Qvv QHe Qcy Qof QGm Qba Qom Qi6 QGy Qam QjN Qn0 Qqf Qja Qav Qqs Qij QeM QeO Qlh Qo8 Qoq Qfm QJm QiJ QsD QLi Qa4 QsH QjS QeA Qc9 Qc7 Qaa.

Import QLp Qgk QNb QEA QMl QB5 QyV QJ Qaa QL5 QMr QJ0 QNz QNj QMR Qfm QkJ QFB QMZ QNn Qld QNX QL7 Qrp Qq1 QuZ QkL QaX QbS Qc2 QOp Qpb QtV QxZ Qfp QsZ QQp QU QaD Qb4 Qdh Qx4 Qa0 QDK Q2E QmM QEK Q2M Q2l QQW QFC QFH QTW QBZ QCP Q3C Q3v QCH Q1U QWu Q3D Q3E Qdal.
Open Scope N_scope.
Local Opaque walk known Ydo Yg4.
Lemma hot_rate_lift {F} root(start:state 64 F)p n:
floor_ok p=true ->Yb7 QdZW.witness_rate root start p n ->
Yb7 lean_rate root start p n.
Proof.
intros B Pay u Site Mu H r t j Run Nt W.
destruct(Pay u Site Mu H _ _ _ Run Nt W)as(L&G).
split;[|exact G].
assert(Le:QdZW.witness_rate<=lean_rate)by(vm_compute;discriminate).
unfold owed in*;destruct(resumes r)eqn:R;[|nia].
pose proof(proj1(YhK p u t r B Mu H Run R));nia.
Qed.
Lemma hot_valid {F} root(start:state 64 F):
Yeh QdZW.witness_rate root start(Qld.Ycq QdZZ.hot_layers) ->
List.Forall(YdY lean_rate root start)QdZZ.hot_rows.
Proof.
intros Env;constructor;[|constructor;[|constructor]].
- intros ps body sh D s vs Site M H _ _ _.
change(FLOOKUP Yi(strlit "op_sstore")=Some(ps,(body,sh)))in D.
pose proof(Env _ _ _ _ _ D(proj1 QdZZ.hot_prices_checked))as P.
assert(B:floor_ok body=true)by(vm_compute in D;injection D as _<- _;vm_compute;reflexivity).
exact(hot_rate_lift root start body _ B P s Site M H).
- intros ps body sh D s vs Site M H _ _ _.
change(FLOOKUP Yi(strlit "op_sload")=Some(ps,(body,sh)))in D.
pose proof(Env _ _ _ _ _ D(proj2 QdZZ.hot_prices_checked))as P.
assert(B:floor_ok body=true)by(vm_compute in D;injection D as _<- _;vm_compute;reflexivity).
exact(hot_rate_lift root start body _ B P s Site M H).
Qed.

Import Qdam QWi QDj QdbG QSn QST.
Definition restore_given:=List.app QSn.new_given[(strlit "state_restore",YLU)].
Definition lower_given:=List.app restore_given[(strlit "destroy_storage",Yn7)].
Definition revert_exit_flat:N:=Eval vm_compute in match exit_cost(Ydo lower_given)with Some n=>n|None=>0 end.
Print revert_exit_flat.
Lemma revert_exit_checked:YfN(exit_cost(Ydo lower_given))revert_exit_flat=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque normal_quote_using Ydo YaX Ybv walk known Yg4.
Lemma revert_exit_paid {F} root(start:state 64 F):
List.Forall(YbV root start)lower_given ->
Yb7 lean_rate root start Ybv revert_exit_flat.
Proof.
intros G s At M H.
refine(walk_ok lean_rate _ Yg4 _ root start(Ylj _ _ _ G)
(YmB root start)_ 200%nat _[]_ s(Ygh _ _ revert_exit_checked)At M H _).
- unfold exit_rows;apply Ysb;[exact(Ylj _ _ _ G)|apply YmB|constructor].
- intros x a v A;discriminate A.
Qed.

Import QdW7.
Definition done_exit:=2+(1+(N.max(done_select+5) (28+revert_exit_flat))).
Definition finished_rounds price:=covered_starts(fun _ _ s0 k=>forall s t,
reached QG.entry_call(set_clock k s0)YV s ->
evaluate(YV,s)=(None,t) ->mapped s ->has_heap s ->Yfx lean_rate s YV price).
Theorem finished_dear:Yw3 YV(Yh guestFn_destroy_storage)Yn7 ->YsJ Yie ->finished_rounds done_exit.
Proof.
intros Sm Given;refine(YbZ _ _ _(YaA _ _(YaA _ _(YaA _ _ Given QdbF.done_pairs_hold) (YaA _ _ Sm scratch_inside_rounds)) (YaA _ _ QdZZ.hot_environment(YaA _ _ Yl7D undo_inside_rounds)))).
intros input ctxt s0 k(((G&Pair) &Site&Union) &E&Logs&Undo)s t At Run M H.
specialize(G s At).
assert(Gm:List.Forall(YbV YV s)YoL).
{ constructor;[refine(Yg2 _ _ "destroy_storage" _ _ _(Site s At));vm_compute;reflexivity|exact(List.Forall_inv_tail G)]. }
assert(B:Yeh QdZW.witness_rate YV s(Qld.Ycq QdZZ.hot_layers)).
{ intros f ps body rt n D Q;exact(YlA _ _ _ _ _ _ _ At(E f ps body rt n D Q)). }
assert(P:Yeh lean_rate YV s(Qld.Ycq[(dispatch_name,done_flat)])).
{ apply YHV.
- intros f ps body rt n D Q;discriminate Q.
- intros ps body rt D;rewrite Y2K in D;injection D as _<- _;exact(marked_dispatch _ _ YoL pre_new done_flat(Qdam.pre_entry _ _ _(run_precompile_paid _ _ G(Pair s t At Run)))done_checked Gm B). }

pose proof(YLV _ _ _ Gm)as Env.
assert(GU:List.Forall(YbV YV s)scratch_given).
{ apply List.Forall_app;split;[exact G|constructor;[|constructor]].
refine(Yg2 _ _ "htab_union_into" _ _ _(Union s At));vm_compute;reflexivity. }
assert(G2:List.Forall(YbV YV s)new_given).
{ constructor;[|exact G].
refine(Yg2 _ _ "incorporate_child_on_success" YXC scratch_merge_flat _(scratch_merge_reached _ _ GU(Logs s At))).
vm_compute;reflexivity. }
assert(G3:List.Forall(YbV YV s)restore_given).
{ apply List.Forall_app;split;[exact G2|constructor;[|constructor]].
refine(Yg2 _ _ "state_restore" _ _ _(Undo s At));vm_compute;reflexivity. }
assert(G4:List.Forall(YbV YV s)lower_given).
{ apply List.Forall_app;split;[exact G3|constructor;[exact(List.Forall_inv Gm)|constructor]]. }
assert(Sq:reached YV s(Seq YfU Ybv) (Ya5 s)).
{ refine(reached_child _ _ _ _ _ _(reached_root _ _) (QJ.dec_run(strlit "done")One(panLang.Const(n2w 0)) (Seq YfU Ybv)s(ValWord(n2w 0))eq_refl eq_refl)). }
refine(dec_at lean_rate s(strlit "done")One(panLang.Const(n2w 0)) (ValWord(n2w 0)) (Seq YfU Ybv) (1+(N.max(done_select+5) (28+revert_exit_flat)))eq_refl _).
refine(Yl6o _ s done_select revert_exit_flat _(proj1 M)M H(N.le_max_l _ _) (N.le_max_r _ _)_ _).
- exact(paid_quote_ok _ _ _ _ _ _ _ Env P done_select_ok _(reached_child _ _ _ _ _ _ Sq(seq_left_run _ _ _))M H).
- intros u L Hu.
exact(revert_exit_paid _ _ G4 u(reached_child _ _ _ _ _ _ Sq(seq_right_run _ _ _ _ L)) (YQ _ _ _ _ L(M:mapped(Ya5 s)))Hu).
Qed.
End QdbH.

Module QNq.
Import Qv8 QlD QrG QfT Qm7 Qia QrH.
Import BBCopy QaM.
Import Qaa Qac Qe7 Qvd Qr3 QuN QrT Qfn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QaA QeC QfY QiF Qdg Qar Qb8 QhB Qd1 QU QdC Qh0 Qan QaJ QaX Qbe QaF QoH Qa4 QQ QaL Qcm Qai Qcu Qer Qew QdK QJ Qag QtQ QuG Qra Qov Qmq Qp7 Qjf Qiv Qso Qlg QqW QuQ Qu8 Qtx Qj1 QkC QkK QcJ Qcf Qcy QaR QN QhQ QG Qba Qaz Qct QtO Qe4 Qsv QfA Qq6 QdD Qie QrS Qlq QuV QrB Qae Qaj QjL Qga Qhl QbB Qab QT QaI Qrz QqX Qvj QuK Qvi QpS QuH QrU QaC Qr9 Qvm QcO Qkt QkO.




Import ffi.
Import Base.
Import SourceSemantics.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qae Qap QiP QfN Qu6 Qma Qj6 Qji.


Import Qa2 Qdh QgC QeC QbP QbY Qa0 Qeg Qcx Qd1 QaD QkG QbH QaY QkB QbC Qk8 Qix Qnm QlQ Qh0 Qct QmT Qpk QmO QcJ Qkq Qqc QuU QdD Qwu Qwx Qq9 Qy1 QyT QoM QlB Qpj Qw6 QyF QAj QwA Qlg Qv0 Qlq QsR QkO QuI Quv Qur Qut QxM QaM Qaz Qrf Qtq QsA Qtg QaC Qtp Qtu QsY Qsf Qtk QoP Qtj.

Import Qtt.

Import QU Qar.

Import QaX Qbm.

Import Qbe Qnt Qav Qcz QcO QlT Qo3 Qid Qlc QdH QkM QaJ Qi7 QiR Qnz Qlx QdL QgF Qcg QdB Qng QpA Qad Qme Qrn Qbj QoC Qpz Qan QrK Qi4 QiF QfY Qba Qqj Qfv Qse Qcu Qok QbB Qcm Qc4 Qa4 Qb4 Qak Qi5 Qju Qne QcL Qcd QcE Qbk Qa9 QaB Qmz QcQ Qdm QaT Qkv QfV Qtd QjL Qga.

Import QrL QY QT Qah QbZ Qda Qci QdO Qd9 Qd3 Qce Qjt QZ QlN QjU QaF QbM QmU QqQ Qiy QoB Qq5 QbI QaU QbT QaL Qns Qdk Qk1 Qab QaE Qbn QgI Qpo Qer Qj4 QdG QpQ Qew QqT Qeh Qj3 Qaf QdK Ql9 QJ Qac Qiu Qb7 QmD Qcy Qaa Qat Qd8 QkT Qp3 QlL Qgy Qjy Qq0 Qam Qay QjH Qe7 Qk0 Qjj QtI Qdg Qau Qb3 Qaj Qs2 QQ Qai Qua QN QjM QG QvK Qu7 QpI Qil Qjk Quk Qvh Qvc QtU QvM QvO QvR Qrt.
Import QrQ Qe4 QtJ QoF QnX QhA QoI BBPc QrY BBJump BBSwap Qr8 Qsa Qsb Qrv Qqk BBCopy QqV QfA Qff Qcf Qh9 QkA QvY QvZ.
Import Qxc Qzp Qv5 Qwa Qv1 Qm8 QkR Qny Qt5 Qnp Qn2 Qhl.
Import panSem.
Import Qyt Qcn Qmh QwU Qik Qln QnW Qax QcR Qo6 QeM QeO Qfm QiJ Qij Qde Qaj QQ Qh3 QaJ Qdh QaX Qb4 QpG Qcm QAc Qzy QBq QAl QAg.
Open Scope N_scope.
Import QBm Qlk Qga Qff Qgn Qba Qf5 QAg Qzy QAl QpG Qa2 QHM QjF Q2k Qzq Qyv QtX Qa6i Qda6 QdZv QdaE Qdan QdVk QdVl Qdas Qdav Qdb0 QdZw.
Local Opaque evaluate Yi guestAst evaluate_decls.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Definition opcode_pairs(f:funname)(k:N):Prop:=covered_starts(fun _ _ s0 r=>YjG 3 s0 r ->
forall head x s h,opcode_place(set_clock r s0)head x s h(bodyof f)k ->fst(evaluate(YA,s))=None ->pairs_ok(bodyof f)h).
Lemma metered_dispatch(x s:S):YlJ x ->Yl s=Yl x ->
forall ev,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Ydy s ev/\spendable s ev<=30000002.
Proof.
intros(base&credit& (Pot&ev0&rec&Act&_&Al&_) &Few)Eq ev Ev.
assert(ev0=ev)as ->.
{ unfold YF in Act;rewrite(f_equal(@globals 64 _)Eq:globals s=globals x)in Ev;rewrite Ev in Act;injection Act as Act;exact(eq_sym Act). }
pose proof(YlC8 x ev credit Act Pot)as Low.
split;[apply(YrQ x s ev Al);now rewrite(f_equal(@memory 64 _)Eq:memory s=memory x)|].
unfold spendable,Ybi,Yj in*;rewrite(f_equal(@memory 64 _)Eq:memory s=memory x);lia.
Qed.
Lemma paid_pairs_covered op f k:(op=241 \/op=242) ->bodyof f=Yh(Yaz op) ->opcode_pairs f k.
Proof.
intros Op B;unfold opcode_pairs,opcode_place;rewrite B.
refine(YbZ _ _ _(YaA _ _ covered_ground_holds(YaA _ _ Ysd YlC9))).
intros input ctxt s0 r((D&_&_&U&P&_) &Targets&Meters)E head x s h(Hd&Open&Pre&On&Late&Site&Begin&_&Hit&Eq)Whole.
destruct(Targets head x Hd Open Pre On Late)as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&O&Ta).
refine(paid_round_pairs op input ctxt s0 r 1 x s h bs pl rows n bo arr tx log buf msg fence first floor D U P O Ta Site Begin _ Whole(metered_dispatch x s(Meters head x Hd Pre On Late)Begin)Op Hit Eq).
intros o t Run;pose proof(late_everywhere 3 s0 r E _ s Site o t Run);lia.
Qed.
Lemma quiet_pairs_covered b f:bodyof f=Yh(Yaz(quiet_op b)) ->opcode_pairs f(quiet_op b).
Proof.
intros B;unfold opcode_pairs,opcode_place;rewrite B.
refine(YbZ _ _ _(YaA _ _ covered_ground_holds(YaA _ _ Ysd YlC9))).
intros input ctxt s0 r((D&_&_&U&P&_) &Targets&Meters)E head x s h(Hd&Open&Pre&On&Late&Site&Begin&Fetch&Hit&Eq)Whole.
destruct(Targets head x Hd Open Pre On Late)as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&O&Ta).
refine(quiet_round_pairs b input ctxt s0 r 1 x s h bs pl rows n bo arr tx log buf msg fence first floor D U P O Ta Site Begin _ Whole(metered_dispatch x s(Meters head x Hd Pre On Late)Begin)Fetch Hit Eq).
intros o t Run;pose proof(late_everywhere 3 s0 r E _ s Site o t Run);lia.
Qed.
Lemma creation_pairs_covered(d:bool)f k:bodyof f=Yff d ->opcode_pairs f k.
Proof.
intros B;unfold opcode_pairs,opcode_place;rewrite B.
refine(YbZ _ _ _(YaA _ _ covered_ground_holds Ysd)).
intros input ctxt s0 r((D&_&_&U&P&_) &Targets)E head x s h(Hd&Open&Pre&On&Late&Site&Begin&_&Hit&Eq)_.
destruct(Targets head x Hd Open Pre On Late)as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&O&Ta).
refine(creation_round_pairs d input ctxt s0 r 1 x s h bs pl rows n bo arr tx log buf msg fence first floor D U P O Ta Site Begin _ Hit Eq).
intros o t Run;pose proof(late_everywhere 3 s0 r E _ s Site o t Run);lia.
Qed.
Theorem launch_pairs:List.Forall(fun c=>opcode_pairs(fst c)(snd c))launch_codes.
Proof.
unfold launch_codes;repeat apply List.Forall_cons;try apply List.Forall_nil;cbn[fst snd].
- apply(creation_pairs_covered false);vm_compute;reflexivity.
- apply(paid_pairs_covered 241);[left;reflexivity|vm_compute;reflexivity].
- apply(paid_pairs_covered 242);[right;reflexivity|vm_compute;reflexivity].
- apply(quiet_pairs_covered true);vm_compute;reflexivity.
- apply(creation_pairs_covered true);vm_compute;reflexivity.
- apply(quiet_pairs_covered false);vm_compute;reflexivity.
Qed.
 
Definition open_users:list funname:=Eval vm_compute in Nat.iter 24(fun l=>List.filter(fun f=>negb(named(List.map fst launch_codes)f))(more_users l))[strlit "pre_alt_bn128_pairing_check"].
Definition round_apart f:=negb(in_list open_users f).
Example round_closed:forallb(Ywg(List.map fst launch_codes)pair_mark round_apart)(functions guestAst)=true/\excludes_site pair_mark round_apart YV=true.
Proof. split;vm_compute;reflexivity. Qed.
Theorem late_pairs:
covered_starts(fun _ _ s0 k=>YjG 3 s0 k ->forall h t,reached QG.entry_call(set_clock k s0)YV h ->evaluate(YV,h)=(None,t) ->pairs_ok YV h).
Proof.
pose proof(covered_list(fun c _ _ s0 r=>YjG 3 s0 r ->forall head x s h,opcode_place(set_clock r s0)head x s h(bodyof(fst c))(snd c) ->fst(evaluate(YA,s))=None ->pairs_ok(bodyof(fst c))h)
_ launch_pairs)as All.
refine(YbZ _ _ _(YaA _ _ covered_ground_holds(YaA _ _ stopped_rounds All))).
intros input ctxt s0 r((D&C0&_) &Stopped&Codes)E h t At Done0.
set(start:=set_clock r s0)in*.
destruct(YAQ start h C0 At)as(head&x&Hd&Pre&On&Eh).
assert(Ch:code h=Yi)by exact(YkL start _ _ h C0 At).
assert(Late:2<=clock x).
{ pose proof(late_start _ _ _(late_everywhere 3 s0 r E _ h At))as L;rewrite Eh in L;change(3<=clock x-1)in L;lia. }
intros e0 He0.
destruct(YtY(List.map fst launch_codes)pair_mark round_apart(proj1 round_closed)YV h YnT e0 Ch(proj2 round_closed)He0 pair_marked)
as(f&c&y&args&b&ls&rt&N&Ac&Here&En&Inside).
refine((_:pairs_ok b(set_locals ls(dec_clock y)))e0 Inside).
assert(Cy:code y=Yi)by exact(YkL h _ _ y Ch Ac).
pose proof(entry_code y f args b ls rt Cy En)as Eb.
assert(Which:exists k,List.In(f,k)launch_codes).
{ unfold named in N;apply List.existsb_exists in N as(g&I&Eg);apply bool_decide_spec in Eg;subst g.
apply List.in_map_iff in I as((g&k) & <- &I);exists k;exact I. }
destruct Which as(k&I).
subst b;pose proof(proj1(List.forallb_forall _ _)round_codes_checked(f,k)(or_intror I))as Ck.
destruct(YlC7 f k h y t c args(bodyof f)ls rt Done0 Ck Ch Ac Here En)as(pc&Site&Whole&Stop&Fetch&Hit&Eq).
refine(Codes(f,k)I E head x _ _ _ Whole).
split;[exact Hd|split].
{ intro Done;refine(stopped_no_dispatch head h Done _ Stop);rewrite Eh,(Stopped head x Hd Done Pre On Late);reflexivity. }
split;[exact Pre|split;[exact On|split;[exact Late|split;[exact(Yn _ _ _ _ _ _ At Site)|split;[|split;[exact Fetch|split;[exact Hit|exact Eq]]]]]]].
rewrite Eh;reflexivity.
Qed.
Definition done_pairs:Prop:=covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call(set_clock k s0)YV s ->
evaluate(YV,s)=(None,t) ->pairs_funded YV s).
Theorem done_pairs_hold:done_pairs.
Proof.
refine(YkhQ 3 _ _ late_pairs _).
intros input ctxt s0 k _ B s t At Run e He _.
pose proof(B(raised 3 s)(raised 3 t)(YMD 3 _ _ _ _ At)(YXW 3 _ _ _ _ Run ltac:(discriminate))(raised 3 e)(YMD 3 _ _ _ _ He))as V.
exact V.
Qed.
End QNq.

Module QdbI.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG QjJ QjC Qis QyL QG1 QaE Qat Qqo QN QT QQ QJ Qaj Qei Qzl QsL Qob QIA QHq QGq Qb0 Qw8 Qmx QFi QHr Quc QhA QjQ QGA QsB QG0 Qod QmV Qbi Qbe QaL Qw9 QGl QG5 QHc QaX QnU QtR Qwc Qsj Qgq QcT QHw QcV QBB Qvv QHe Qcy Qof QGm Qba Qom Qi6 QGy Qam QjN Qn0 Qqf Qja Qav Qqs Qij QeM QeO Qlh Qo8 Qoq Qfm QJm QiJ QsD QLi Qa4 QsH QjS QeA Qc9 Qc7 Qaa.

Open Scope N_scope.
Import QLp Qgk QNb QEA QMl QB5 QyV QJ Qaa QL5 QMr QJ0 QNz QNj QMR Qfm QkJ QFB QMZ QNn Qld QNX QL7 Qrp Qq1 QuZ QkL QaX QbS Qc2 QOp Qpb QtV QxZ QhI QQp QmM Qfp Qdh.
Import words.
Import QQW QWi QY5 Qyj QeM QeO QDj QdW7 QCH QEi QTW Qdal.
Local Opaque evaluate Yi guestAst evaluate_decls Yl9 Ydo walk.
Import Qdam.



Import QAG.
 
Import Q4I.
Definition trie_given:=[(strlit "trie_lookup",trie_lookup_price)].
Definition leaf_map:=Ykdv trie_given(YQl trie_given)(strlit "ws_account_leaf").
Definition leaf_fee:=Eval vm_compute in match YaX leaf_map(strlit "ws_account_leaf")with Some n=>n|None=>0 end.
Print leaf_fee.
Lemma leaf_checked:YaX leaf_map(strlit "ws_account_leaf")=Some leaf_fee.
Proof. vm_compute;reflexivity. Qed.
Definition extras:=List.app YoL[(strlit "calculate_blob_gas_price",4500000000100);(strlit "ws_account_leaf",leaf_fee)].
Definition names:=List.map(fun f=>(strlit f,tops f)) ["get_pre_state_account_optional";"get_account_optional";"get_account";"is_account_alive";"op_selfbalance";"op_balance";"ext_code_of";"calculate_delegation_cost";"op_extcodecopy";"op_extcodehash";"op_extcodesize"].
Lemma fast_checked:grow lean_rate(known(Ydo extras)sharp_rows)Yg4 100%nat[] (Yh guestFn_ws_get_account_optional)=Some 66322741437990.
Proof. vm_compute;reflexivity. Qed.
Definition account_rates:=YiW lean_rate(known(Ydo extras)sharp_rows)Yg4 200 names[(strlit "ws_get_account_optional",([top],66322741437990));YhX pre_new].
End QdbI.

Module QdbJ.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QtG QfG Qei Qa1 QxA QsO QK8 QKP Qjm.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QPz QRf QdOe QdOk.

Import QdOl QdOo.
 
Definition YAG:N:=30000.
Definition YHG:=17*YAG+20000.
Definition YVS:=YHG+20000.
Definition Y0O:=YVS+20000.
Definition YlK6:=Y0O+100.
Ltac dfin Hx:=try(apply Hx;unfold after,YHG,YAG in*;lia).
Ltac dturn Hx:=apply kept_turn;[let c:=fresh in set(c:=pcost _);vm_compute in c;subst c;dfin Hx|reduce;split;intro G].
Ltac denter Hx:=apply kept_turn;[let c:=fresh in set(c:=pcost _);vm_compute in c;subst c;apply Hx;unfold after,YAG in*;lia|reduce;split;intro G].
Theorem single_spec F a d:@spec_ok F(strlit "divmnu") (tracked(Ykug a d)YHG(Ykuh a d)).
Proof.
apply(body_ok F short_table 40 _ _ _ _ _(Ykuj F)YkQT eq_refl).
intros vs w kx kr Sh((q&r&u&m&v&->&M&A&D&B&V&U&Q&Sep&Out)&Hx&Hr). clear Sh.
unfold guestFn_divmnu,short_table;cbn[Yh body].
one_step;do 2(one_step;[dfin Hx|]);one_step;one_step;[dfin Hx|];split;intro First.
2:{ discriminate First. }
lwalk;dfin Hx.
match goal with|- goes _ _(While _ _) ?l _ ?x _ _ _ _=>apply(Yfk(Ykui w l a d q u m))end.
{ split;[reflexivity|]. exists m,0,(n2w 0). split;[lia|]. split.
- apply Yku4;[exact D|apply N.div_small;exact A].
- split.
+intros i I J. rewrite Q by lia. unfold limb.
assert(L:a/d<radix32^i).
{ apply N.Div0.div_lt_upper_bound.
assert(radix32^m<=radix32^i)by(apply N.pow_le_mono_r;[discriminate|lia]). nia. }
rewrite N.div_small by(pose proof(N.pow_nonzero radix32 i ltac:(discriminate));lia).
rewrite N.div_small by exact L. reflexivity.
+split;[exact U|]. split;[reflexivity|unfold after;lia]. }
intros l w1 cost(Glob&j&c&k&Le&P&T&Read&->&Pay);dturn Hx.
- apply more_left in G;[|unfold wrap;lia].
lwalk;dfin Hx.
+do 3 eexists. split;[reflexivity|]. rewrite V. split;[exact(proj1 P)|].
split;[change(w2n(Yjc w1 u(j-1))<radix32);rewrite Read by lia;apply Ykud|exact B].
+match goal with X:Ykua _ _ _ _|- _=>
destruct X as(h1&l1&d1&q1&r1&Eq&Ret&W&QR);
injection Eq as E1 E2 E3;subst h1 l1 d1;injection Ret as E4;subst l;subst w'
end.
rewrite V in QR. change(YVV(w2n k*radix32+w2n(Yjc w1 u(j-1)))d 1(w2n q1) (w2n r1))in QR.
rewrite Read in QR by lia.
assert(J:j-1+1=j)by lia.
destruct(Ykue a d(j-1)c(w2n k)_ _ ltac:(rewrite J;exact P)QR)as[Next Val].
lwalk;dfin Hx.
split;[exact Glob|]. exists(j-1),(radix32*c+w2n q1),r1. split;[lia|]. split;[exact Next|]. split.
*intros i I Y. rewrite YkQL by lia. destruct(N.eqb_spec(j-1)i);[subst i;symmetry;exact Val|apply T;lia].
*split.
-- intros i I Y. rewrite<- Read by lia. unfold Yjc,YgO,stored;cbn[wm].
destruct(decide _)as[X|X];[exfalso;exact(Sep(j-1)i ltac:(lia)ltac:(lia)X)|reflexivity].
-- split;[reflexivity|unfold after in*;lia].
- apply YAu in G. cbn[word_cmp]in G. rewrite YqR in G.
rewrite small_word in G by(unfold wrap;lia). rewrite small_word in G by(unfold wrap;lia).
apply N.ltb_ge in G. assert(j=0)by lia. subst j.
lwalk;dfin Hx. apply Hr;[unfold after,YHG,YAG in*;lia|].
split;[exact Glob|]. exists q. eexists. split;[reflexivity|]. intros i I Y. rewrite<-T by lia.
unfold Yjc,YgO,stored;cbn[wm]. destruct(decide _)as[X|X];[exfalso;exact(Out i Y X)|reflexivity].
Qed.


Theorem ws_cases F a d:
@spec_ok F(strlit "divmnu") (tracked(Ykuz a d 2)YHG(Ykuh a d)) ->
@spec_ok F(strlit "divmnu") (tracked(ws_any a d)YHG(Ykuh a d)).
Proof.
intros Two ps body sh Decl s w vs kx kr M W L Sh((n&X)&Hx&Hr).
assert(n=1 \/n=2)by(destruct X as(?&?&?&?&?&?&?&?&?&[(?&_)|(?&_)]);auto).
destruct H as[->| ->].
- exact(single_spec F a d ps body sh Decl s w vs kx kr M W L Sh(conj(Ykv0 _ _ _ _ X) (conj Hx Hr))).
- exact(Two ps body sh Decl s w vs kx kr M W L Sh(conj X(conj Hx Hr))).
Qed.
End QdbJ.

Module QdbK.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QtG QfG Qei Qa1 QxA QsO QK8 QKP Qjm.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QPz QRf QdL9 QdOl QdbJ QdOj QdOm QdOn QdOo Qa1T Q15.
Definition keep_read:=tracked(fun _ _=>True)100(fun _ w _ w'=>w'=w).
Lemma keep_read_ok F:@spec_ok F(strlit "digits_to_u256")keep_read.
Proof.
apply(body_ok F[]30 _ _ _ _ _ specs_nil YkQZ eq_refl).
intros vs w kx kr Sh(_&Hx&Hr).
destruct vs as[|[[p]|?|? ?] [|? ?]];try discriminate Sh.
unfold guestFn_digits_to_u256;open_step;fwalk;try(apply Hx;unfold after in*;lia).
apply Hr;[unfold after;lia|reflexivity].
Qed.
Definition exact_calls a d:specs:=[(strlit "u256_to_digits",tracked YkQR 200 Ykum);
(strlit "digits_len",tracked word_pair 1000 Ykuo);
(strlit "divmnu",tracked(ws_any a d)YHG(Ykuh a d));
(strlit "digits_to_u256",keep_read)].
Definition two_case F a d:=@spec_ok F(strlit "divmnu") (tracked(Ykuz a d 2)YHG(Ykuh a d)).
Lemma exact_calls_ok F a d:two_case F a d -> @specs_ok F(exact_calls a d).
Proof.
intro T;apply specs_cons;[apply Ykun|apply specs_cons;[apply Ykup|apply specs_cons;[apply QdbJ.ws_cases;exact T|apply specs_cons;[apply keep_read_ok|apply specs_nil]]]].
Qed.
Definition exact_args base a d(vs:list(panSem.v 64))w:=
vs=[ValWord(area base 424);ValWord(n2w 8);word256(n2w d)] /\
wg w(strlit "u256_ws")=Some(ValWord base) /\ YMf w(area base 424)a 0 8/\
a<2^256/\ 0<d/\ d<2^34/\ d<=a.
Definition exact_result base a d(_:list(panSem.v 64)) (w:world) (_:panSem.v 64)w':=
wg w' (strlit "u256_ws")=Some(ValWord base) /\ YMf w' (area base 216) (a/d)0 8.
Definition clear_state E base a d n target(l:env) (w:world) (k:N):Prop:=
exists i,i<=n/\ l=upd(strlit "i") (ValWord(n2w i))E/\ k+60*(n-i)<=target/\
cleared base w a d(if n=?16 then i else 16).
Lemma digits_spec F base a d:two_case F a d ->
@spec_ok F(strlit "digits_divmod") (tracked(exact_args base a d)YVS(exact_result base a d)).
Proof.
intro T;apply(body_ok F(exact_calls a d)40 _ _ _ _ _(exact_calls_ok F a d T)YkQY eq_refl).
intros vs w kx kr Sh((->&Glob&Read&A&D&B&AD)&Hx&Hr);clear Sh.
unfold guestFn_digits_divmod,exact_calls,keep_read;cbn[Yh body].
lwalk;try(apply Hx;unfold after,Y0O,YVS,YHG,YAG in*;lia).
1,2:vm_compute;discriminate.
rewrite Glob in H,H0,H1;injection H as<-;injection H0 as<-;injection H1 as<-.
destruct(H3(area base 560) (n2w d) (n2w 0) (n2w 0) (n2w 0)eq_refl)as(GG&VV&Frame).
assert(E:YxI(n2w d) (n2w 0) (n2w 0) (n2w 0)=d).
{ unfold YxI;rewrite small_word by(unfold wrap;lia);rewrite N.add_0_r;reflexivity. }
rewrite E in VV.
assert(UU:YMf w' (area base 424)a 0 8).
{ intros j L U. unfold Yjc. rewrite Frame;[apply Read;lia|intros i I;apply Ykut;lia]. }
match goal with X:Ykuo _ w' _ ?u,Y:Ykuo _ ?u _ _|- _=>
destruct Y as(->&m&Em&M&Zm&Tm);destruct X as(->&n&En&N&Zn&Tn);injection Em as ->;injection En as ->end.
change(w2n(n2w 8:word 64))with 8 in*.
destruct(Ykur _ _ a 8 m A UU M Zm Tm)as(Ma&_).
destruct(Ykur _ _ d 8 n ltac:(change(d<2^256);lia)VV N Zn Tn)as(_&Nd).
pose proof(Ykus _ _ d n D B VV N Zn Tn)as Cases.
assert(NM:n<=m).
{ destruct(N.le_gt_cases n m);[assumption|].
assert(radix32^m<=radix32^(n-1))by(apply N.pow_le_mono_r;[discriminate|lia]).
specialize(Nd ltac:(lia));lia. }
match goal with|- goes _ _(While _ _) ?l _ ?x _ _ _ _=>apply(Yfk(clear_state l base a d 16 5000))end.
{ exists 0;split;[lia|split;[reflexivity|split;[unfold after;lia|]]].
split;[split;[rewrite GG;exact Glob|auto]|intros j L U;change(j<0)in U;lia]. }
intros l u e(i&Li&->&Pay&Cl);apply kept_turn;[let c:=fresh in set(c:=pcost _);vm_compute in c;subst c;apply Hx;unfold after,YVS,YHG,YAG in*;lia|reduce;split;intro G].
{ apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;try(apply Hx;unfold after,Y0O,YVS,YHG,YAG in*;lia).
exists(i+1);split;[lia|split;[rewrite plus_one;reflexivity|split;[unfold after in*;lia|apply Ykuw;assumption]]]. }
apply YAu in G;cbn[word_cmp]in G;rewrite YqR in G;apply N.ltb_ge in G.
rewrite !small_word in G by(unfold wrap;lia). assert(i=16)by lia;subst i.
clear G;lwalk;try(apply Hx;unfold after,Y0O,YVS,YHG,YAG in*;lia).
{ match goal with L:(if word_cmp Lower _ _ then _ else _)<>n2w 0|- _=>apply more_up in L;unfold wrap;lia end. }
match goal with|- goes _ _(While _ _) ?l _ ?x _ _ _ _=>apply(Yfk(clear_state l base a d 8 8000))end.
{ exists 0;split;[lia|split;[reflexivity|split;[unfold after in*;lia|exact Cl]]]. }
intros l' u' e' (j&Lj&->&Pay'&Cl');apply kept_turn;[let c:=fresh in set(c:=pcost _);vm_compute in c;subst c;apply Hx;unfold after,YVS,YHG,YAG in*;lia|reduce;split;intro G].
{ apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;try(apply Hx;unfold after,Y0O,YVS,YHG,YAG in*;lia).
exists(j+1);split;[lia|split;[rewrite plus_one;reflexivity|split;[unfold after in*;lia|apply Ykux;assumption]]]. }
clear G;lwalk;try(apply Hx;unfold after,Y0O,YVS,YHG,YAG in*;lia).
{ exists n,(base),m. split;[reflexivity|]. split;[exact Cl'|]. auto 8. }
apply Hr;[unfold after,YVS,YHG,YAG in*;lia|].
subst w'1.
match goal with Y:Ykuh _ _ _ _ _ _|- _=>destruct Y as(Keep&q&tail&Eq&Ans);injection Eq as<- _ end.
split;[rewrite Keep;exact(proj1(proj1 Cl'))|exact Ans].
Qed.
End QdbK.

Module QdbL.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QtG QfG Qei Qa1 QxA QsO QK8 QKP Qjm.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QPz QRf QdL9 QdOl QdbJ QdOj QdOm QdOr QdOo QdbK QdOq QdOs QdOe Qa1T Q15 QdOt.
Definition flex_digits a d:spec:=fun vs w kx kr=>exists base,
tracked(exact_args base a d)YVS(exact_result base a d)vs w kx kr.
Definition both_calls a b c d x:specs:=[
(strlit "u256_lt",tracked(Ykv1 a b c d x)100(Ykv2 a b c d x));
(strlit "udivmod",tracked YkvA 7000 YkvB);
(strlit "u256_to_digits",tracked YkQR 200 Ykum);
(strlit "digits_divmod",flex_digits(YxI a b c d) (w2n x));
(strlit "digits_to_u256",tracked(read_args(YxI a b c d/w2n x))100(read_result(YxI a b c d/w2n x)))].
Lemma both_calls_ok F a b c d x:two_case F(YxI a b c d) (w2n x) ->
@specs_ok F(both_calls a b c d x).
Proof.
intro T;apply specs_cons;[apply Ykv4|apply specs_cons;[apply YkvD|apply specs_cons;[apply Ykun|apply specs_cons;[|apply specs_cons;[apply Ykv9|apply specs_nil]]]]].
intros ps body sh Decl s w vs kx kr M W L Sh(base&H).
exact(digits_spec F base _ _ T ps body sh Decl s w vs kx kr M W L Sh H).
Qed.
Definition result_pair n(_:list(panSem.v 64)) (_:world) (v:panSem.v 64) (_:world):=
exists a b c d r s t u,v=panSem.RStruct[ValWord a;ValWord b;ValWord c;ValWord d;r;s;t;u] /\ YxI a b c d=n.
Ltac together:=repeat first[match goal with H:(if word_cmp Equal(n2w _) (n2w 1)then _ else _)=_|- _=>discriminate H|H:(if word_cmp Equal(n2w 0) (n2w 1)then _ else _)<>_|- _=>exfalso;apply H;reflexivity end|exact I|progress intros|fields|open_tracked|one_step|wide|match goal with|- _/\ _=>split end].
Lemma both_value F a b c d x:0<w2n x ->w2n x<2^34 ->two_case F(YxI a b c d) (w2n x) ->
@spec_ok F(strlit "u256_divmod") (tracked(Ykv1 a b c d x)Y0O(result_pair(YxI a b c d/w2n x))).
Proof.
intros P B T;apply(body_ok F(both_calls a b c d x)40 _ _ _ _ _(both_calls_ok F a b c d x T)YkQc eq_refl).
intros vs w kx kr Sh(E&Hx&Hr);unfold Ykv1 in E;subst vs;clear Sh.
unfold guestFn_u256_divmod,both_calls,Y5P,word256,zw;cbn[Yh body];together;try(apply Hx;unfold after,Y0O,YVS,YHG,YAG in*;lia).
{ apply Yvp in H;cbn[word_cmp]in H;apply bool_decide_spec in H.
apply YkvE in H as[X _];subst x;change(0<0)in P;lia. }
{ reflexivity. }
match goal with Y:Ykv2 _ _ _ _ _ _ _ _ _|- _=>destruct Y as(->&[(->&L)|(->&L)])end.
- unfold ValWord;together;try(apply Hx;unfold after,Y0O,YVS,YHG,YAG in*;lia).
apply Hr;[unfold after,Y0O,YVS,YHG,YAG in*;lia|].
do 8 eexists;split;[reflexivity|rewrite N.div_small by exact L;reflexivity].
- unfold ValWord;together;try(apply Hx;unfold after,Y0O,YVS,YHG,YAG in*;lia).
+exists a,x;split;[reflexivity|split;[exact P|lia]].
+match goal with Y:YkvB _ _ _ _|- _=>destruct Y as(aa&xx&q&r&Eq&->&_&QR);injection Eq as<- <- end.
match goal with E:(if word_cmp Equal(word_or _ _)_ then _ else _)<>_|- _=>
apply Yvp in E;cbn[word_cmp]in E;apply bool_decide_spec in E;
rewrite !YkvE in E;destruct E as(->&->&->&_)end.
together;apply Hr;[unfold after,Y0O,YVS,YHG,YAG in*;lia|].
do 8 eexists;split;[reflexivity|].
change(w2n q+0=(w2n a+0)/w2n x). rewrite !N.add_0_r;symmetry;exact(proj1(Yku6 _ _ _ _ QR)).
+destruct v as[[base]|?|? ?];cbv beta iota;together;try(apply Hx;unfold after,Y0O,YVS,YHG,YAG in*;lia).
destruct(H6(area base 424)a b c d eq_refl)as(GG&DD&_).
assert(Lim:YxI a b c d<2^256).
{ clear;pose proof(Ymu a);pose proof(Ymu b);pose proof(Ymu c);pose proof(Ymu d);unfold YxI,wrap in*;lia. }
exists base;split.
{ split;[rewrite n2w_w2n;reflexivity|]. split;[rewrite GG;exact H4|auto 6]. }
split;[intros;try(apply Hx;unfold after,Y0O,YVS,YHG,YAG in*;lia)|]. intros r u cost C(GU&Q);together;try(apply Hx;unfold after,Y0O,YVS,YHG,YAG in*;lia).
match goal with Y:wg u _=Some ?z|- _=>is_var z;rewrite GU in Y;injection Y as<- end. unfold ValWord;cbv beta iota.
together;try(apply Hx;unfold after,Y0O,YVS,YHG,YAG in*;lia).
{ exists(area base 216);split;[reflexivity|split;[exact Q|]].
eapply N.le_lt_trans;[|exact Lim];apply N.div_le_upper_bound;[lia|].
clear -P;generalize(YxI a b c d);intros y;nia. }
destruct H9 as(_&e&f&g&h&->&Ans).
destruct(quad_words r(eq_sym H7))as(r1&r2&r3&r4&->).
unfold Y5P;cbv beta iota;together;try(apply Hx;unfold after,Y0O,YVS,YHG,YAG in*;lia).
apply Hr;[unfold after,Y0O,YVS,YHG,YAG in*;lia|].
do 8 eexists;split;[reflexivity|exact Ans].
Qed.
End QdbL.

Module QdbM.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QtG QfG Qei Qa1 QxA QsO QK8 QKP Qjm.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QPz QRf QdL9 QdLM Qa1T Qfu Q15 QdOj QdOi QdOv QdOw QdOt QlH.
Definition small_quotient(vs:list(panSem.v 64)) (_:world) (v:panSem.v 64) (_:world) :=
forall a b c d x,vs=[Y5P a b c d;word256 x] ->0<w2n x ->w2n x<2^34 ->
exists e f g h,v=Y5P e f g h/\ YxI e f g h=YxI a b c d/w2n x.
Import QdbJ.
Definition YlK7(vs:list(panSem.v 64)) (_:world):Prop:=
exists a b c d x,vs=[Y5P a b c d;word256 x] /\ 0<w2n x/\ w2n x<2^34.
Definition div_op:spec:=fun vs w kx kr=>
tracked YlK7 YlK6 small_quotient vs w kx kr \/
tracked(fun _ _=>True)YkQm(fun _ _ _ _=>True)vs w kx kr.
Definition trap_op:=YkvU(strlit "trap_with") (fun _=>True) (fun _ _=>False).
Definition taylor_ops:specs:=[
(strlit "u256_from_word",YkvH);
(strlit "u256_is_zero",YkvJ);
(strlit "u256_mul",YkvU(strlit "u256_mul")YkvQ YkvR);
(strlit "u256_mul_full",YkvU(strlit "u256_mul_full")YkvS YkvT);
(strlit "u256_div",div_op);
(strlit "u256_add",Ygo 100000);
(strlit "trap_with",trap_op)].
Local Transparent Yi guestAst.
Lemma add_decl:YlI(strlit "u256_add")YaJe(Yh guestFn_u256_add) (Comb[One;One;One;One]).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst.
Lemma taylor_ops_ok F:@spec_ok F(strlit "u256_div")div_op -> @specs_ok F taylor_ops.
Proof.
intros D.
apply specs_cons;[apply from_spec|].
apply specs_cons;[apply YkvK|].
apply specs_cons;[apply YkvV|].
apply specs_cons;[apply YkvW|].
apply specs_cons;[exact D|].
apply specs_cons;[eapply(fixed_low F _ 100000 _ _ _ _ add_decl);[vm_compute;reflexivity|vm_compute;discriminate]|].
apply specs_cons;[|apply specs_nil].
refine(priced_return F _ _ _ _ _ _ YMR _ _);[vm_compute;reflexivity|].
intros s t vs v C L S A E. exact(YOS _ _ _ E).
Qed.
Example trap_price:YkvP(strlit "trap_with")<=100000.
Proof. vm_compute;discriminate. Qed.
End QdbM.

Module QdbN.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QtG QfG Qei Qa1 QxA QsO QK8 QKP Qjm.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QPz QRf QdL9 QdLM Qa1T Qfu Q15 QdOj QdOi QdOv QdOw QdOt QdbM QdbJ.
Definition blob_inputs(vs:list(panSem.v 64)) (_:world) :=exists n,vs=[ValWord(n2w 1);n;ValWord(n2w 11684671)].
Definition blob_op:=tracked blob_inputs 4500000000000(fun _ _ _ _=>True).
Local Transparent Yi guestAst.
Lemma exp_decl:YlI(strlit "taylor_exponential") [(strlit "factor",One);(strlit "numerator",One);(strlit "denominator",One)] (Yh guestFn_taylor_exponential) (Comb[One;One;One;One]).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst.
Local Opaque YkvP YkQm.
Ltac pay_series:=unfold after in*;unfold YlK6,Y0O,YVS,YHG,YAG in*;
repeat match goal with H: ?X|- _=>lazymatch X with N.le _ _=>fail|N.lt _ _=>fail|_=>clear H end end;lia.
Local Abbreviation den:= (n2w 11684671:word 64).
Lemma quad_limit a b c d:YxI a b c d<2^256.
Proof.
pose proof(Ymu a);pose proof(Ymu b);pose proof(Ymu c);pose proof(Ymu d).
unfold YxI,wrap in*;lia.
Qed.
Lemma limb_factor i:1<=i ->i<=1283 ->
0<i*11684671/\ i*11684671<2^34/\ w2n(n2w i:word 64)*w2n den=i*11684671.
Proof.
intros L H;rewrite small_word by(unfold wrap;lia);change(w2n den)with 11684671;lia.
Qed.
Definition series(n:word 64) (l:env) (_:world) (k:N):Prop:=
exists i out a b c d z,
l=[(strlit "nz",ValWord z);(strlit "zero",zero256);(strlit "i",ValWord(n2w i));(strlit "out",out);
(strlit "acc",Y5P a b c d);(strlit "num",word256 n);(strlit "den",word256 den);
(strlit "factor",ValWord(n2w 1));(strlit "numerator",ValWord n);(strlit "denominator",ValWord den)] /\
(z=n2w 0<->YxI a b c d<>0) /\
YkvL(w2n n)11684671 i(YxI a b c d) /\ k+1100000*(1284-i)<=1500000000.
Ltac from_eq:=match goal with H:YkvG[Val(Word ?x)]_ ?v _|-_=>is_var v;specialize(H x eq_refl);subst v end.
Ltac assumption_false:=match goal with H:False|-_=>destruct H end.
Ltac twalk:=repeat first[assumption_false|exact I|from_eq|progress intros|fields|open_tracked|one_step|match goal with|- _/\ _=>split end].
Lemma blob_spec F:@spec_ok F(strlit "u256_div")div_op ->@spec_ok F(strlit "taylor_exponential")blob_op.
Proof.
intros D.
apply(body_ok F taylor_ops 60 _ _ _ _ _(taylor_ops_ok F D)exp_decl eq_refl).
intros vs w kx kr Sh((n&->)&Hx&Hr);destruct n as[[n]|?|? ?];try discriminate Sh;clear Sh.
destruct mul_costs as[MC FC].
unfold guestFn_taylor_exponential,taylor_ops,YkvH,YkvJ,YkvU,trap_op,div_op,YkvU;open_step;twalk;try(apply Hx;pay_series).
{ exists(n2w 1),den;split;reflexivity. }
match goal with H:YkvR _ ?v|- _=>specialize(H(n2w 1)den eq_refl);subst v end.
match goal with H:YkvI _ _ ?v _|- _=>destruct(H den(n2w 0) (n2w 0) (n2w 0)eq_refl)as(z&->&Nz)end.
apply(Yfk(series n)).
{ exists 1,zero256,den,(n2w 0),(n2w 0),(n2w 0),z. split;[reflexivity|split;[exact Nz|split]].
- apply YkvM;[reflexivity|discriminate].
- unfold after;lia. }
clear -Hx Hr MC FC.
intros l u k(i&out&a&b&c&d&z&->&Nz&W&Pay).
pose proof(proj1 W)as Lo. pose proof(proj1(proj2 W))as Hi.
reduce;split;[apply Hx;unfold after;lia|split;intro G].
2:{ twalk;try(right;twalk);rewrite ?quotient_work_value in*;try(apply Hx;pay_series);try(apply Hr;[pay_series|exact I]). }
twalk;try(apply Hx;pay_series).
{ exists a,b,c,d,n;reflexivity. }
assert(A:YxI a b c d<>0).
{ apply Nz;cbn[word_cmp]in G;destruct(bool_decide _)eqn:E;[apply bool_decide_spec in E;exact E|contradiction]. }
pose proof(proj1(YkvN _ _ _ _ W A))as Step.
match goal with H:YkvT _ ?p|- _=>destruct(H a b c d n eq_refl)as(aa&bb&cc&dd&ee&ff&gg&hh&->&P)end.
pose proof trap_price as TC.
twalk.
assert(O:wordLang.word_op Or[ee;ff;gg;hh]=Some(word_or ee(word_or ff(word_or gg(word_or hh(n2w 0))))))by reflexivity.
change(wordLang.word_op Or[ee;ff;gg;hh])with(Some(word_or ee(word_or ff(word_or gg(word_or hh(n2w 0)))))). cbv iota beta. twalk. all:try(apply Hx;pay_series).
{ clear -Lo Step. exists(n2w i),den;split;[reflexivity|].
destruct(limb_factor i Lo Step)as(_&L&V). rewrite V. clear -L. exact(N.lt_trans _(2^34) (2^64)L eq_refl). }
assert(High:YxI ee ff gg hh=0).
{ apply YkvF. cbn[word_cmp]in H4. destruct(bool_decide _)eqn:E.
- apply bool_decide_spec in E;exact E.
- apply(f_equal w2n)in H4;discriminate. }
destruct(limb_factor i Lo Step)as(Pos&Lim&V).
match goal with H:YkvR _ ?x|- _=>specialize(H(n2w i)den eq_refl);rewrite V in H;subst x end.
assert(Di:w2n(n2w(i*11684671):word 64)=i*11684671)by(clear -Lim;apply small_word;unfold wrap;lia).
left;open_tracked.
{ exists aa,bb,cc,dd,(n2w(i*11684671):word 64);split;[reflexivity|rewrite Di;auto]. }
{ intros digitK BK;apply Hx;clear -Pay H H1 H5 H7 MC FC Step BK;unfold after,YlK6,Y0O,YVS,YHG,YAG in*;lia. }
intros vq wq k4 Bq ResultQ.
twalk;try(apply Hx;first[clear -Pay H H1 H5 H7 MC FC Step Bq H8|clear -Pay H H1 H5 H7 MC FC Step Bq];unfold after,YlK6,Y0O,YVS,YHG,YAG in*;lia).
match goal with H:small_quotient _ _ ?q _|- _=>
destruct(H aa bb cc dd(n2w(i*11684671))eq_refl ltac:(rewrite Di;exact Pos)ltac:(rewrite Di;exact Lim))as(j&l&m&o&->&Q)end.
match goal with H:YkvI _ _ ?x _|- _=>destruct(H j l m o eq_refl)as(nz&->&Z)end.
exists(i+1),v,j,l,m,o,nz. split;[rewrite word_add_n2w;reflexivity|split;[exact Z|split]].
- eapply YkvO;[exact W|exact A|apply quad_limit|].
rewrite Di in Q. rewrite Q,<-P. rewrite High,N.mul_0_r,N.add_0_r;reflexivity.
- match goal with B5:k5<=_|- _=>clear -Pay H H1 H5 H7 MC FC Step Bq B5 end.
unfold after,YlK6,Y0O,YVS,YHG,YAG in*;lia.
Qed.
Theorem blob_price F:@spec_ok F(strlit "u256_div")div_op ->
@Ycm F YI(Yh guestFn_calculate_blob_gas_price)4500000000100.
Proof.
intros D.
refine(Ytw F[(strlit "taylor_exponential",blob_op)]10 _[strlit "excess_blob_gas"]_ _ _).
{ apply specs_cons;[apply blob_spec;exact D|apply specs_nil]. }
intros vs w L. destruct vs as[|x[|? ?]];try discriminate L.
unfold guestFn_calculate_blob_gas_price,blob_op;cbn[Yh body];twalk;unfold after in*;try lia.
exists x;reflexivity.
Qed.
End QdbN.

Module IRLowerDivExactQuotient.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QtG QfG Qei Qa1 QxA QsO QK8 QKP Qjm.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QPz QRf QdL9 QdOj QdbJ QdbK QdOq QdbL Qa1T Qfu Q15 QdbM QdbN.
Definition needed_two F:=forall a d,a<2^256 ->0<d ->d<2^34 ->two_case F a d.
Lemma exact_quotient F a b c d x:0<w2n x ->w2n x<2^34 ->needed_two F ->
@spec_ok F(strlit "u256_div") (tracked(Ykv1 a b c d x)YlK6 small_quotient).
Proof.
intros P B Two.
apply(body_ok F[(strlit "u256_divmod",tracked(Ykv1 a b c d x)Y0O
(result_pair(YxI a b c d/w2n x)))]20 _ _ _ _ _
(specs_cons _ _ _(both_value F a b c d x P B(Two _ _(quad_limit a b c d)P B))specs_nil)YaJg eq_refl).
intros vs w kx kr Sh(E&Hx&Hr);unfold Ykv1 in E;subst vs;clear Sh.
unfold guestFn_u256_div,YaJe;cbn[Yh body];together;try(apply Hx;unfold after,YlK6 in*;lia).
all:try reflexivity.
match goal with Y:result_pair _ _ _ _ _|- _=>destruct Y as(aa&bb&cc&dd&r&s&t&u&->&A)end.
cbv beta iota;together;try(apply Hx;unfold after,YlK6 in*;lia).
apply Hr;[unfold after,YlK6 in*;lia|].
intros i j k' l y Y _ _;unfold Y5P,word256 in Y;injection Y as<- <- <- <- <-.
exists aa,bb,cc,dd;split;[reflexivity|exact A].
Qed.
Theorem quotient_case F:needed_two F ->@spec_ok F(strlit "u256_div")div_op.
Proof.
intros Two ps body sh Decl s w vs kx kr M W L Sh[((a&b&c&d&x&E&P&B)&Hx&Hr)|(_&Hx&Hr)].
- exact(exact_quotient F a b c d x P B Two ps body sh Decl s w vs kx kr M W L Sh(conj E(conj Hx Hr))).
- apply(Yy1 F _ _ _ _ _ YaJg(YkQn F)ps body sh Decl s w vs kx kr M W L Sh).
split;[exact Hx|]. intros v w' k Le _. apply Hr;[exact Le|].
exact I.
Qed.
Theorem blob_from_two F:needed_two F ->
@Ycm F YI(Yh guestFn_calculate_blob_gas_price)4500000000100.
Proof. intro T. apply blob_price,quotient_case;exact T. Qed.
End IRLowerDivExactQuotient.

Module QdbO.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QtG QfG Qei Qa1 QxA QsO QK8 QKP Qjm.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QPz QRf QdOl QdbJ QdOo QdbK QdP1 QdOk QdP2 QdP4.

Import QdP5.
Definition pair_loop a d:=forall base m s w k(kx:N->Prop) (kr:panSem.v 64->world->N->Prop),
pair_ready base a d m s w ->k<=6000 ->
(forall x,x<=YHG ->kx x) ->
(forall v u x,x<=YHG ->wg u=wg w ->YMf u(area base 216) (a/d)0 8 ->kr v u x) ->
goes(Ykvx d)38(fst Ykw3)
(pair_env base m s(m-2+1) (n2w 0) (Yjc w(area base 144)1) (Yjc w(area base 144)0))w k kx
(fun _ _=>kx)
(fun l u x=>kept(Ykvx d)38(snd Ykw3)l u x kx(fun _ _=>kx) (fun _ _=>kx)kr)kr.
Lemma two_digits F a d:pair_loop a d ->two_case F a d.
Proof. intro Core.
destruct(N.le_gt_cases 1(limb d 1))as[L|L];[destruct(N.le_gt_cases(limb d 1)3)as[H|H]|].
2,3:intros ps body sh Decl s w vs kx kr M W Loc Shape((base&m&_&_&_&_&_&_&_&[(E&_)|(_&Top)])&_);[discriminate|lia].
apply(body_ok F(Ykvx d)40 _ _ _ _ _(Ykvy F d(conj L H))YkQT eq_refl).
intros vs w kx kr Sh((base&m&->&Cl&M&N&A&D&B&_)&Hx&Hr);clear Sh.
destruct Cl as((G&U&V)&Q).
unfold guestFn_divmnu,Ykvx,Ykvw,Ykuy;cbn[Yh body].
one_step;do 2(one_step;[dfin Hx|]);one_step;one_step;[dfin Hx|];split;intro First.
{ exfalso;apply First;reflexivity. }
clear First;lwalk;dfin Hx.
{ change([ValWord(Yjc w(area base 560)1)]=[ValWord(n2w(limb d 1))]).
rewrite<-(V 1 ltac:(lia)eq_refl),n2w_w2n;reflexivity. }
rewrite G in H0,H1;injection H0 as<-;injection H1 as<-.
match goal with Y:_=w/\ exists s,_|- _=>destruct Y as(->&s&Eq&SC&SL&SU);injection Eq as ->end.
match goal with|- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(Yfk(Ykw2 l 3000 1(fun z i=>wg z=wg w/\ staged base z a d s i)))end.
{ exists 1;split;[lia|split;[reflexivity|split;[unfold after;lia|]]].
split;[reflexivity|]. split;[unfold cleared,Ykuv;auto|intros j J K;lia]. }
rename G into Global. intros l u k' (i&I&->&Cost&Gu&Inv);dturn Hx.
{ apply more_left in G;[|unfold wrap;lia]. lwalk;dfin Hx.
norm_shifts. exists(i-1);split;[lia|split;[reflexivity|split;[unfold after;lia|]]].
split;[exact Gu|]. replace(i-1+1)with i by lia. apply Ykvr;[lia|exact Inv|].
destruct Inv as(((_&_&V0)&_)&_).
apply Ykw1;[lia|apply V0;lia|apply V0;lia|lia]. }
apply Ykw0 in G;[subst i|unfold wrap;lia]. lwalk;dfin Hx;norm_shifts.
match goal with|- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(Yfk(Ykw2 l 5000(m-1) (fun z i=>wg z=wg w/\ Ykvs base z a d s m i)))end.
{ exists(m-1);split;[lia|split;[reflexivity|split;[unfold after;lia|]]].
split;[exact Gu|]. replace(m-1+1)with m by lia.
match goal with|- Ykvs _(stored ?v _ _)_ _ _ _ _=>assert(Y:staged base v a d s 0)end.
{
pose proof(Ykvr base u a d s 0(masked(word_lsl(YgO u(area base 560))s))eq_refl Inv)as Z.
rewrite Ykvu in Z. apply Z. apply Ykvg;[|lia].
destruct Inv as(((_&_&V0)&_)&_);specialize(V0 0 ltac:(lia)eq_refl);unfold Yjc in V0;rewrite word_mul_n2w,N.mul_0_l,(proj1 WORD_ADD_0)in V0;exact V0. }
apply Ykvv;[exact M|exact Y|].
apply Ykvh;[lia|exact A|destruct Y as(((_&UU&_)&_)&_);apply UU;lia|lia]. }
intros l' u' k'' (j&J&->&Cost'&Gu'&Inv');dturn Hx.
{ apply more_left in G;[|unfold wrap;lia]. lwalk;dfin Hx;norm_shifts.
exists(j-1);split;[lia|split;[reflexivity|split;[unfold after;lia|]]].
split;[exact Gu'|]. replace(j-1+1)with j by lia. apply Ykvt;[lia|exact M|exact Inv'|].
destruct Inv' as((((_&UU&_)&_)&_)&_).
apply Ykw1;[lia|apply UU;lia|apply UU;lia|lia]. }
apply Ykw0 in G;[subst j|unfold wrap;lia]. lwalk;dfin Hx;norm_shifts.
rewrite(span_word m 2)by lia.
match goal with|- goes _ _ _ _ ?state ?cost _ _ _ _=>refine(Core base m s state cost kx kr _ _ Hx _)end.
- unfold pair_ready;split;[exact N|split;[exact M|split;[exact A|split;[exact D|split;[exact B|split;[exact SC|split;[exact SL|split;[exact SU|]]]]]]]].
pose proof(Ykvt base u' a d s m 0(masked(word_lsl(YgO u' (area base 424))s))ltac:(lia)M Inv')as Z.
rewrite Ykvu in Z. apply Z;apply Ykvg;[|lia].
destruct Inv' as((((_&UU&_)&_)&_)&_);specialize(UU 0 ltac:(lia)eq_refl);unfold Yjc in UU;rewrite word_mul_n2w,N.mul_0_l,(proj1 WORD_ADD_0)in UU;exact UU.
- unfold after;lia.
- intros r z t Le Keep Ans. apply Hr;[exact Le|]. split.
+rewrite Keep;exact Gu'.
+exists(area base 216);eexists;split;[reflexivity|exact Ans].
Qed.
End QdbO.

Module QdbP.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QtG QfG Qei Qa1 QxA QsO QK8 QKP Qjm.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QPz QRf QdOl QdbJ QdOo QdP5 QdbO QdP6 QdP0.
Definition finish_state name E q(w0:world)x m0 n top(l:env) (w:world)k:=
exists i,m0<=i/\ i<=n/\ l=upd name(ValWord(n2w i))E/\ k+100*(n-i)<=top/\
wg w=wg w0/\ YMf w q x 0 8.
Lemma finish_division base a d m s w k(kx:N->Prop) (kr:panSem.v 64->world->N->Prop)i t v:
2<=m ->m<=8 ->0<d ->a<radix32^m ->radix32<=d ->
YMf w(area base 216) (a*2^s/(d*2^s))0 8 ->
k<=17*YAG+8000 ->
(forall x,x<=YHG ->kx x) ->
(forall r u x,x<=YHG ->wg u=wg w ->YMf u(area base 216) (a/d)0 8 ->kr r u x) ->
kept(Ykvx d)38(snd Ykw3) (pair_env base m s 0 i t v)w k kx
(fun _ _=>kx) (fun _ _=>kx)kr.
Proof.
intros M U D A R Q K Hx Hr. rewrite YkvX in Q by(try apply N.pow_nonzero;lia).
unfold Ykvx,pair_env,Ykw3;cbn[snd]. lwalk;dfin Hx.
rewrite span_word by lia.
match goal with|-goes _ _(While _ _) ?e _ _ _ _ _ _=>
apply(Yfk(finish_state(strlit "j")e(area base 216)w(a/d) (m-1)m(17*YAG+9000)))end.
{ exists(m-2+1);split;[lia|split;[lia|split;[reflexivity|split;[unfold after;lia|auto]]]]. }
intros l u k' (j&L&J&->&Cost&Gw&Qw);dturn Hx.
{ apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;dfin Hx.
exists(j+1);split;[lia|split;[lia|split;[rewrite plus_one;reflexivity|split;[unfold after;lia|split;[exact Gw|]]]]].
intros z Z Y;rewrite YkQL by lia;destruct(N.eqb_spec j z);[subst z|apply Qw;lia].
assert(E:a/d<radix32^j).
{ apply N.div_lt_upper_bound;[lia|]. apply N.lt_le_trans with(m:=radix32^m);[exact A|].
apply N.le_trans with(m:=radix32^(N.succ j));[apply N.pow_le_mono_r;[discriminate|lia]|].
rewrite N.pow_succ_r';apply N.mul_le_mono_r;exact R. }
unfold limb;rewrite N.div_small by exact E;reflexivity. }
clear G;lwalk;dfin Hx.
match goal with|-goes _ _(While _ _) ?e _ _ _ _ _ _=>
apply(Yfk(finish_state(strlit "i")e(area base 216)w(a/d)0 2(17*YAG+11000)))end.
{ exists 0;split;[lia|split;[lia|split;[reflexivity|split;[unfold after;lia|auto]]]]. }
intros l' u' k'' (j'&L'&J'&->&Cost'&Gw'&Qw');dturn Hx.
{ apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;dfin Hx.
exists(j'+1);split;[lia|split;[lia|split;[rewrite plus_one;reflexivity|split;[unfold after;lia|split;[exact Gw'|]]]]].
intros z Z Y. rewrite(Ykuu u' (area base 352)j' _(area base 216)z)by(apply Ykut;lia). apply Qw';lia. }
clear G;lwalk;dfin Hx;apply Hr;[unfold YHG,after;lia|exact Gw'|exact Qw'].
Qed.
End QdbP.

Module QdbQ.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QtG QfG Qei Qa1 QxA QsO QK8 QKP Qjm.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QPz QRf QdOl QdbJ QdOo QdbK QdP5 QdbO QdP6 QdP0 QdP2 QdbP.
Definition round_body:=match fst Ykw3 with While _ p=>p|_=>Skip end.
Definition rounds base a d m s w0(l:env) (w:world)k:=
exists j i,j<m/\ wg w=wg w0/\
l=pair_env base m s j i(Yjc w(area base 144)1) (Yjc w(area base 144)0) /\
Ykw4 base(a*2^s) (d*2^s)j w/\ k+YAG*j<=17*YAG+7900.
Definition one_pair a d:=forall base m s w0 j i w k(kx:N->Prop)
(kb:env->world->N->Prop) (kr:panSem.v 64->world->N->Prop),
pair_ready base a d m s w0 ->0<j ->j<m ->wg w=wg w0 ->
Ykw4 base(a*2^s) (d*2^s)j w ->
k+YAG*j<=17*YAG+7900 ->
(forall x,x<=YHG ->kx x) ->
kept(Ykvx d)37 round_body
(pair_env base m s j i(Yjc w(area base 144)1) (Yjc w(area base 144)0))
w(after k 4)kx kb(rounds base a d m s w0)kr.
Lemma all_pairs a d:one_pair a d ->pair_loop a d.
Proof.
intros Step base m s w k kx kr Ready K Hx Hr.
pose proof Ready as(N&M&A&D&B&SC&SL&SU&_).
unfold Ykw3;cbn[fst snd].
apply(Yfk(rounds base a d m s w)).
{ exists(m-2+1),(n2w 0);split;[lia|split;[reflexivity|split;[reflexivity|split]]].
- replace(m-2+1)with(m-1)by lia;exact(Ykw6 _ _ _ _ _ _ Ready).
- unfold YAG;lia. }
intros l u k' (j&i&J&Gu&->&Win&Pay).
apply kept_turn;[change(kx(after k' 4));dfin Hx|unfold pair_env;reduce;split;intro G].
- apply more_left in G;[|unfold wrap;lia].
apply(Step base m s w j i u k' kx);assumption.
- apply Ykw0 in G;[subst j|unfold wrap;lia].
assert(R:radix32<=d).
{ destruct(N.le_gt_cases radix32 d);[assumption|].
destruct SC as(_&L&_);unfold limb in L;rewrite N.pow_1_r,N.div_small in L by lia;
change(2^31<=0)in L;lia. }
destruct Win as(_&_&Q&_).
refine(finish_division base a d m s u(after k' 4)kx kr i(Yjc u(area base 144)1) (Yjc u(area base 144)0)N M D A R Q _ Hx _).
+unfold after;lia.
+intros r z t Le Keep Ans;apply Hr;[exact Le|rewrite Keep;exact Gu|exact Ans].
Qed.
Theorem two_from_round F a d:one_pair a d ->two_case F a d.
Proof. intro S;apply two_digits,all_pairs;exact S. Qed.
End QdbQ.

Module QdbR.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QtG QfG Qei Qa1 QxA QsO QK8 QKP Qjm.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QPz QRf QdOl QdbJ QdP3 QdOf QdOe QdP2 QdOo QdP6 QdP7 QdP5 QdbQ QdPA QdOk.
 
Definition trials(r:word 64):N:=
if w2n r<? 2147483648 then 3 else if w2n r<? 4294967296 then 2 else 1.
Lemma YlK8 r:1<=trials r<=3.
Proof. unfold trials;repeat destruct(_<? _);lia. Qed.
Lemma YlK9(r t:word 64):w2n r<radix32 ->2^31<=w2n t ->w2n t<radix32 ->
trials(r+t)%w<trials r.
Proof.
intros R L U;unfold trials;rewrite sum_value by(unfold radix32,wrap in*;lia).
unfold radix32 in*;repeat match goal with|-context[?a<? ?b]=>let E:=fresh in destruct(a<? b)eqn:E;[apply N.ltb_lt in E|apply N.ltb_ge in E]end;lia.
Qed.
Definition estimating E w0 hi x top low bound(l:env) (w:world)k:=
exists q r g,w=w0/\ Ykvk hi x top low q r/\
(g=false ->Ykvo hi x top low q) /\
l=upd(strlit "again") (ValWord(n2w(if g:bool then 1 else 0))) (upd(strlit "rhat") (ValWord r) (upd(strlit "qhat") (ValWord q)E)) /\
k+60*(if g then trials r else 0)<=bound.
Lemma ixs j:
(n2w j+n2w 2:word 64)%w=n2w(j+1+1) /\
(n2w j+n2w 2-n2w 1:word 64)%w=n2w(j+1) /\
(n2w j+n2w 2-n2w 2:word 64)%w=n2w j.
Proof.
rewrite<-!word_add_n2w. replace(n2w 2:word 64)with(n2w 1+n2w 1:word 64)%w by reflexivity.
repeat split;word_ring.
Qed.
Definition after_trial:panLang.prog 64:=
ltac:(let p:=eval cbv[round_body Ykw3 fst]in round_body in
match p with context[Dec(strlit "k") ?sh ?x ?r]=>exact(Dec(strlit "k")sh x r)end).
Definition estimated_env base m s h i w q r:env:=
[(strlit "again",ValWord(n2w 0));(strlit "rhat",ValWord r);
(strlit "qhat",ValWord q);(strlit "ujn2",ValWord(Yjc w(area base 0)h));
(strlit "ujn1",ValWord(Yjc w(area base 0) (h+1)));
(strlit "ujn",ValWord(Yjc w(area base 0) (h+1+1)))]++
pair_env base m s h i(Yjc w(area base 144)1) (Yjc w(area base 144)0).
Definition discard_trial l:=drop_name(strlit "ujn") (drop_name(strlit "ujn1")
(drop_name(strlit "ujn2") (drop_name(strlit "qhat")
(drop_name(strlit "rhat") (drop_name(strlit "again")l))))).
Definition after_estimate a d:=forall base m s w0 h i w k(kx:N->Prop)
(kb:env->world->N->Prop) (kr:panSem.v 64->world->N->Prop)q r cost,
pair_ready base a d m s w0 ->h+1<m ->wg w=wg w0 ->
Ykw4 base(a*2^s) (d*2^s) (h+1)w ->
k+YAG*(h+1)<=17*YAG+7900 ->
(forall x,x<=YHG ->kx x) ->cost<=k+6000 ->w2n q<radix32 ->
Ykvo(pair_at w(area base 0) (h+1)) (Yjc w(area base 0)h)
(Yjc w(area base 144)1) (Yjc w(area base 144)0)q ->
kept(Ykvx d)37 after_trial(estimated_env base m s h i w q r)
w(after cost 4)kx kb(fun l=>rounds base a d m s w0(discard_trial l))kr.
Theorem one_exact a d:after_estimate a d ->one_pair a d.
Proof. intro Finish.
intros base m s w0 j i w k kx kb kr Ready P J Gw Win Pay Hx.
pose proof Ready as(N&M&A&D&B&SC&SL&SU&_).
destruct(Ykvi d s B SC SU)as(Bound&Top).
assert(Room:k+YAG<=17*YAG+7900)by(unfold YAG in*;lia).
assert(Hx':forall x,x<=k+YAG ->kx x)by(intros;apply Hx;unfold YHG,YAG in*;lia).
remember(j-1)as h. assert(j=h+1)by lia;subst j;clear Heqh.
pose proof Win as(V&U&_&Y&Z&p&R).
set(x:=Yjc w(area base 0)h).
set(y:=Yjc w(area base 0) (h+1)).
set(z:=Yjc w(area base 0) (h+1+1)).
set(t:=Yjc w(area base 144)1).
set(v:=Yjc w(area base 144)0).
change(w2n y<radix32)in Y. change(w2n z<radix32)in Z.
assert(X:w2n x<radix32)by(unfold x;rewrite U by lia;apply Ykud).
assert(T:w2n t<radix32)by(unfold t;rewrite V by lia;apply Ykud).
assert(VV:w2n v<radix32)by(unfold v;rewrite V by lia;apply Ykud).
assert(Hi:w2n z*radix32+w2n y<radix32*w2n t+w2n v).
{ unfold t,v;rewrite !V by lia. rewrite(N.mul_comm radix32),<-Ykw5 by exact Bound. exact(proj1 R). }
assert(Norm:2^31<=w2n t)by(unfold t;rewrite V by lia;exact Top).
destruct(ixs h)as(Ix&Iy&Iz).
unfold round_body,Ykw3,Ykvx,pair_env;cbn[fst].
lwalk;try solve[apply Hx';unfold after,YAG;lia].
all:replace(h+1-1)with h in*by lia;rewrite ?Ix,?Iy,?Iz in*;fold x y z t v in H2|- *.
2,3:apply YAu in H2;cbn[word_cmp]in H2;rewrite YqR in H2;apply Bool.negb_false_iff,N.ltb_lt in H2.
2:{ exists z,y,t;split;[reflexivity|exact(conj H2(conj Y T))]. }
1:apply Yvp in H2;cbn[word_cmp]in H2;rewrite YqR in H2;apply Bool.negb_true_iff,N.ltb_ge in H2;fold z in Sh;apply YkQH in Sh;[subst w1|reflexivity].
2:match goal with H:Ykua _ _ _ _|- _=>destruct H as(u1&u2&u3&q0&r0&Eq&Ret&->&QR);injection Eq as<- <- <-;injection Ret as E;try rewrite E end.
all:match goal with|-goes _ _(While _ _) ?e _ _ _ _ _ _=>apply(Yfk(estimating e w(pair_at w(area base 0) (h+1))x t v(k+6000)))end.
1:{ exists(n2w 4294967295),(joined z y-n2w 4294967295*t)%w,true.
split;[reflexivity|split;[exact(Ykvl x y z t v X Y Z T VV Hi H2)|]].
split;[discriminate|split;[reflexivity|]].
match goal with|-context[trials ?v]=>pose proof(YlK8 v)end;unfold after;lia. }
2:{ assert(QR':Ykvk(pair_at w(area base 0) (h+1))x t v q0 r0).
{ apply YkuC;[exact T|exact X| |exact QR]. change(w2n z*radix32+w2n y<radix32*w2n t).
change(w2n z<w2n t)in H2;unfold radix32 in*;lia. }
exists q0,r0,true;split;[reflexivity|split;[exact QR'|split;[discriminate|split;[reflexivity|]]]].
pose proof(YlK8 r0);unfold after;lia. }
all:intros env1 wm1 cost1(q&r&g&->&Tr&End&->&Cost);denter Hx'.
all:pose proof(YlK8 r)as BoundR.
1,3:destruct g;[|exfalso;apply G;reflexivity];lwalk;try solve[apply Hx';unfold after,YAG in*;lia].
1-6:repeat match goal with
|E:wordLang.word_sh ast.Lsl _ _=Some ?o|- _=>apply YkQH in E;[subst o|reflexivity]
|E:(if word_cmp Lower _ _ then _ else _)<>_|- _=>apply Yvp in E;cbn[word_cmp]in E;rewrite YqR in E;apply N.ltb_lt in E
|E:(if word_cmp Lower _ _ then _ else _)=_|- _=>apply YAu in E;cbn[word_cmp]in E;rewrite YqR in E;apply N.ltb_ge in E
end.
1,4:lazymatch goal with C:w2n _<w2n(?q*_)%w,R0:w2n ?r<w2n(n2w 4294967296) |- _=>
destruct(Ykvn _ _ _ _ _ _ X T VV Tr R0 C)as(Tr'&Drop);assert(Nq:w2n q<>0)by(intro Eq;rewrite Ykvj,Eq,N.mul_0_l in C by(try exact VV;exact(proj1(proj2 Tr)));lia);
exists(q-n2w 1)%w,(r+t)%w,true;split;[reflexivity|split;[exact Tr'|split;[discriminate|split;[reflexivity|pose proof(YlK9 r t R0 Norm T);unfold after;lia]]]]end.
1-4:match goal with T0:Ykvk _ _ _ _ ?q ?r|- _=>exists q,r,false end;split;[reflexivity|split;[exact Tr|split;[|split;[reflexivity|unfold after;lia]]]].
1-4:intros _;apply(Ykvp _ _ _ _ _ _ X VV Tr);first[left;assumption|right;split;assumption].
all:destruct g;[discriminate G|specialize(End eq_refl)].
all:refine(Finish base m s w0 h i w k kx _ kr q r cost1 Ready J Gw Win Pay Hx _(proj1(proj2 Tr))End);lia.
Qed.
End QdbR.

Module QdbS.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QtG QfG Qei Qa1 QxA QsO QK8 QKP Qjm.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QPz QRf QdOl QdbJ QdP3 QdOf QdOe QdP2 QdOo QdP6 QdP7 QdP5 QdbQ QdPA QdOk QdbR.

Definition borrow_env base m s h w q r i b:env:=
(strlit "k",ValWord b)::estimated_env base m s h(n2w i)w q r.
Definition borrow_loop base m s h w q r k(l:env) (u:world)cost:=
let un:=area base 0 in let vn:=area base 144 in
let x:=Yjc w un h in let y:=Yjc w un(h+1)in
let v:=Yjc w vn 0 in let t:=Yjc w vn 1 in
let low:=Ykw8 x(n2w 0)q v in
let b1:=Ykw9 x(n2w 0)q v in
let high:=Ykw8 y b1 q t in
let b2:=Ykw9 y b1 q t in
let w1:=YkwB w un h low in let w2:=YkwB w1 un(h+1)high in
(l=borrow_env base m s h w q r 0(n2w 0) /\ u=w/\ cost<=k+6100) \/
(l=borrow_env base m s h w q r 1 b1/\ u=w1/\ cost<=k+6300) \/
(l=borrow_env base m s h w q r 2 b2/\ u=w2/\ cost<=k+6500).
Theorem after_correct a d:after_estimate a d.
Proof.
intros base m s w0 h i w k kx kb kr q r cost Ready J Gw Win Pay Hx C Q End.
pose proof Ready as(N&M&A&D&B&SC&SL&SU&_).
destruct(Ykvi d s B SC SU)as(Bound&Top).
assert(Room:k+YAG<=17*YAG+7900)by(unfold YAG in*;lia).
assert(Hx':forall x,x<=k+YAG ->kx x)by(intros;apply Hx;unfold YHG,YAG in*;lia).
unfold after_trial,estimated_env,pair_env,discard_trial;cbn[List.app].
lwalk;try solve[apply Hx';unfold after,YAG in*;lia].
apply(Yfk(borrow_loop base m s h w q r k)).
{ left;split;[reflexivity|split;[reflexivity|unfold after;lia]]. }
intros l u e[(->&->&K)|[(->&->&K)|(->&->&K)]].
all:unfold borrow_env,estimated_env,pair_env;cbn[List.app];denter Hx'.
2,4:discriminate G.
3:exfalso;apply G;reflexivity.
1,2:lwalk;try solve[apply Hx';unfold after,YAG in*;lia].
1,2:apply(f_equal(fun o=>match o with Some y=>y|None=>n2w 0 end))in Sh,Sh0;cbv beta iota in Sh,Sh0;subst w1 w2.
- rewrite(word_add_n2w 0 h),N.add_0_l.
right;left;split;[reflexivity|split;[reflexivity|unfold after;lia]].
- rewrite(word_add_n2w 1 h),(N.add_comm 1 h).
pose(low:=Ykw8(Yjc w(area base 0)h) (n2w 0)q(Yjc w(area base 144)0)).
pose proof(YkwD w(area base 0)h(h+1)low ltac:(lia)ltac:(lia))as R1.
rewrite(proj2(N.eqb_neq h(h+1))ltac:(lia))in R1.
pose proof(YkwE w base 0 144 h 1 low ltac:(lia)ltac:(lia)ltac:(lia))as R2.
unfold Yjc in R1,R2;unfold low in R1,R2;rewrite R1,R2.
right;right;split;[reflexivity|split;[reflexivity|unfold after;lia]].
- pose proof(YkwG base(a*2^s) (d*2^s)h w q ltac:(lia)Bound Win Q End)as Post.
cbv zeta in Post;destruct Post as(TT&Win'&V0&V1).
lwalk;try solve[apply Hx';unfold after,YAG in*;lia].
+rewrite TT in H;exfalso;apply H;reflexivity.
+rewrite TT,word_add_n2w.
exists h,(n2w 2);split;[lia|split;[exact Gw|split]].
*match type of V0 with Yjc ?u _ _=_=>
transitivity(pair_env base m s h(n2w 2) (Yjc u(area base 144)1) (Yjc u(area base 144)0))
end;[rewrite V0,V1;reflexivity|reflexivity].
*split;[exact Win'|unfold after,YAG in*;lia].
Qed.
End QdbS.

Module QdbT.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QtG QfG Qei Qa1 QxA QsO QK8 QKP Qjm.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import IRLowerDivExactQuotient QdbS QdbR QdbQ.

Theorem sharp_blob_price F:
@Ycm F YI(Yh guestFn_calculate_blob_gas_price)4500000000100.
Proof. apply blob_from_two. intros a d _ _ _. apply two_from_round,one_exact,after_correct. Qed.
End QdbT.

Module QdbU.

Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG QjJ QjC Qis QyL QG1 QaE Qat Qqo QN QT QQ QJ Qaj Qei Qzl QsL Qob QIA QHq QGq Qb0 Qw8 Qmx QFi QHr Quc QhA QjQ QGA QsB QG0 Qod QmV Qbi Qbe QaL Qw9 QGl QG5 QHc QaX QnU QtR Qwc Qsj Qgq QcT QHw QcV QBB Qvv QHe Qcy Qof QGm Qba Qom Qi6 QGy Qam QjN Qn0 Qqf Qja Qav Qqs Qij QeM QeO Qlh Qo8 Qoq Qfm QJm QiJ QsD QLi Qa4 QsH QjS QeA Qc9 Qc7 Qaa.

Import QLp Qgk QNb QEA QMl QB5 QyV QJ Qaa QL5 QMr QJ0 QNz QNj QMR Qfm QkJ QFB QMZ QNn Qld QNX QL7 Qrp Qq1 QuZ QkL QaX QbS Qc2 QOp Qpb QtV QxZ Qfp QsZ.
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
Import Qbc QzH QT Qaw QU QZ Qay Qap QaD QN QQ Qdt Qak QaG QaK Qbf Qat QaE QhP QaZ QaH QY Qa6 Qqn QeV QEG QEL Qx0 Qc0 QhY Qbm QeX QmG Qc7 QaJ Qwj QcK Qdh Qac QbL Qb4 Qx4 Qa0.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG QjJ QjC Qis QyL QG1 QaE Qat Qqo QN QT QQ QJ Qaj Qei Qzl QsL Qob QIA QHq QGq Qb0 Qw8 Qmx QFi QHr Quc QhA QjQ QGA QsB QG0 Qod QmV Qbi Qbe QaL Qw9 QGl QG5 QHc QaX QnU QtR Qwc Qsj Qgq QcT QHw QcV QBB Qvv QHe Qcy Qof QGm Qba Qom Qi6 QGy Qam QjN Qn0 Qqf Qja Qav Qqs Qij QeM QeO Qlh Qo8 Qoq Qfm QJm QiJ QsD QLi Qa4 QsH QjS QeA Qc9 Qc7 Qaa.

Import QLp Qgk QNb QEA QMl QB5 QyV QJ Qaa QL5 QMr QJ0 QNz QNj QMR Qfm QkJ QFB QMZ QNn Qld QNX QL7 Qrp Qq1 QuZ QkL QaX QbS Qc2 QOp Qpb QtV QxZ Qfp QsZ QQp QU QaD Qb4 Qdh Qx4 Qa0 QDK Q2E QmM QEK Q2M Q2l QQW QFC QFH QTW QBZ QCP Q3C Q3v QCH Q1U QWu Q3D Q3E Qdal.
Open Scope N_scope.
Local Opaque walk known Ydo Yg4.
Lemma hot_rate_lift {F} root(start:state 64 F)p n:
floor_ok p=true ->Yb7 QdZW.witness_rate root start p n ->
Yb7 lean_rate root start p n.
Proof.
intros B Pay u Site Mu H r t j Run Nt W.
destruct(Pay u Site Mu H _ _ _ Run Nt W)as(L&G).
split;[|exact G].
assert(Le:QdZW.witness_rate<=lean_rate)by(vm_compute;discriminate).
unfold owed in*;destruct(resumes r)eqn:R;[|nia].
pose proof(proj1(YhK p u t r B Mu H Run R));nia.
Qed.
Lemma hot_valid {F} root(start:state 64 F):
Yeh QdZW.witness_rate root start(Qld.Ycq QdZZ.hot_layers) ->
List.Forall(YdY lean_rate root start)QdZZ.hot_rows.
Proof.
intros Env;constructor;[|constructor;[|constructor]].
- intros ps body sh D s vs Site M H _ _ _.
change(FLOOKUP Yi(strlit "op_sstore")=Some(ps,(body,sh)))in D.
pose proof(Env _ _ _ _ _ D(proj1 QdZZ.hot_prices_checked))as P.
assert(B:floor_ok body=true)by(vm_compute in D;injection D as _<- _;vm_compute;reflexivity).
exact(hot_rate_lift root start body _ B P s Site M H).
- intros ps body sh D s vs Site M H _ _ _.
change(FLOOKUP Yi(strlit "op_sload")=Some(ps,(body,sh)))in D.
pose proof(Env _ _ _ _ _ D(proj2 QdZZ.hot_prices_checked))as P.
assert(B:floor_ok body=true)by(vm_compute in D;injection D as _<- _;vm_compute;reflexivity).
exact(hot_rate_lift root start body _ B P s Site M H).
Qed.

Definition split_rows m:=YiW lean_rate(known m sharp_rows)Yg4 200 YUn(QdZZ.hot_rows++Ykks lean_rate m).
Lemma split_cost {F} root(start:state 64 F)m R n:
(forall f args out,known m sharp_rows f args=Some out ->YDb root start f args out) ->
List.Forall(YdY lean_rate root start)R ->
YFs lean_rate m R split_all=Some n ->
Yb7 lean_rate root start(Yh guestFn_op_dispatch)n.
Proof.
intros A B C s Site M H r t k Run Nt W.
destruct(Yl7h s(strlit "op")split_all eq_refl)as(a&Ia&Kn).
destruct(YNA(YTr lean_rate m R)split_all n a C Ia)as(j&Q&Le).
unfold YTr in Q.
destruct(walk_ok lean_rate _ Yg4 R root start A
(YmB root start)B 200%nat _ _ _ s Q Site M H Kn r t k Run Nt W)as(Pay&Out).
split;[lia|exact Out].
Qed.
Definition dispatch_quote:=let m:=Ydo YoL in YFs lean_rate m(split_rows m)split_all.

 
Definition mark_flat:N:=Eval vm_compute in match dispatch_quote with Some n=>n|None=>0 end.
Print mark_flat.
Lemma mark_checked:dispatch_quote=Some mark_flat.
Proof. vm_cast_no_check(eq_refl(Some mark_flat)). Qed.
Theorem marked_dispatch {F} root(start:state 64 F)gs q:
(let m:=Ydo gs in YFs lean_rate m(split_rows m)split_all=Some q) ->
List.Forall(YbV root start)gs ->
Yeh QdZW.witness_rate root start(Qld.Ycq QdZZ.hot_layers) ->
Yb7 lean_rate root start(Yh guestFn_op_dispatch)q.
Proof.

intros Check G E.
refine(split_cost root start _ _ _(Ylj _ _ _ G)_ Check).
unfold split_rows;apply Ysb;[exact(Ylj _ _ _ G)|apply YmB|].
apply List.Forall_app;split;[exact(hot_valid _ _ E)|exact(Ykku _ _ _ _ G)].
Qed.
Definition exit_rows m:=YiW lean_rate(known m sharp_rows)Yg4 200 Y44[].
Definition exit_cost m:=walk lean_rate(known m sharp_rows)Yg4(exit_rows m)200[]Ybv.

Definition lower_given:=List.app restore_given[(strlit "destroy_storage",Yn7)].
Definition revert_exit_flat:N:=Eval vm_compute in match exit_cost(Ydo lower_given)with Some n=>n|None=>0 end.
Print revert_exit_flat.
Lemma revert_exit_checked:YfN(exit_cost(Ydo lower_given))revert_exit_flat=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque normal_quote_using Ydo YaX Ybv walk known Yg4.
Lemma revert_exit_paid {F} root(start:state 64 F):
List.Forall(YbV root start)lower_given ->
Yb7 lean_rate root start Ybv revert_exit_flat.
Proof.
intros G s At M H.
refine(walk_ok lean_rate _ Yg4 _ root start(Ylj _ _ _ G)
(YmB root start)_ 200%nat _[]_ s(Ygh _ _ revert_exit_checked)At M H _).
- unfold exit_rows;apply Ysb;[exact(Ylj _ _ _ G)|apply YmB|constructor].
- intros x a v A;discriminate A.
Qed.

Definition mark_select:N:=mark_flat+131.
Lemma mark_select_ok:paid_quote(YaX(Ydo YoL)) [(dispatch_name,mark_flat)]YfU=Some mark_select.
Proof. vm_compute;reflexivity. Qed.
Definition revert_exit:=2+(1+(mark_select+5)).
Theorem revert_dear:Yw3 YV(Yh guestFn_destroy_storage)Yn7 ->YsJ Yie ->YFT lean_rate YV revert_exit.
Proof.
intros Sm Given;refine(YbZ _ _ _(YaA _ _(YaA _ _ Given(YaA _ _ Sm scratch_inside_rounds)) (YaA _ _ QdZZ.hot_environment(YaA _ _ Yl7D undo_inside_rounds)))).
intros input ctxt s0 k((G&Site&Union) &E&Logs&Undo)s At M H.
specialize(G s At).
assert(Gm:List.Forall(YbV YV s)YoL).
{ constructor;[refine(Yg2 _ _ "destroy_storage" _ _ _(Site s At));vm_compute;reflexivity|exact(List.Forall_inv_tail G)]. }
assert(B:Yeh QdZW.witness_rate YV s(Qld.Ycq QdZZ.hot_layers)).
{ intros f ps body rt n D Q;exact(YlA _ _ _ _ _ _ _ At(E f ps body rt n D Q)). }
assert(P:Yeh lean_rate YV s(Qld.Ycq[(dispatch_name,mark_flat)])).
{ apply YHV.
- intros f ps body rt n D Q;discriminate Q.
- intros ps body rt D;rewrite Y2K in D;injection D as _<- _;exact(marked_dispatch _ _ YoL mark_flat mark_checked Gm B). }

pose proof(YLV _ _ _ Gm)as Env.
assert(GU:List.Forall(YbV YV s)scratch_given).
{ apply List.Forall_app;split;[exact G|constructor;[|constructor]].
refine(Yg2 _ _ "htab_union_into" _ _ _(Union s At));vm_compute;reflexivity. }
assert(G2:List.Forall(YbV YV s)new_given).
{ constructor;[|exact G].
refine(Yg2 _ _ "incorporate_child_on_success" YXC scratch_merge_flat _(scratch_merge_reached _ _ GU(Logs s At))).
vm_compute;reflexivity. }
assert(G3:List.Forall(YbV YV s)restore_given).
{ apply List.Forall_app;split;[exact G2|constructor;[|constructor]].
refine(Yg2 _ _ "state_restore" _ _ _(Undo s At));vm_compute;reflexivity. }
assert(G4:List.Forall(YbV YV s)lower_given).
{ apply List.Forall_app;split;[exact G3|constructor;[exact(List.Forall_inv Gm)|constructor]]. }
assert(Sq:reached YV s(Seq YfU Ybv) (Ya5 s)).
{ refine(reached_child _ _ _ _ _ _(reached_root _ _) (QJ.dec_run(strlit "done")One(panLang.Const(n2w 0)) (Seq YfU Ybv)s(ValWord(n2w 0))eq_refl eq_refl)). }
refine(dec_at lean_rate s(strlit "done")One(panLang.Const(n2w 0)) (ValWord(n2w 0)) (Seq YfU Ybv) (1+(mark_select+5))eq_refl _).
refine(Yl6o _ s mark_select revert_exit_flat _(proj1 M)M H(N.le_refl _)_ _ _).
- vm_compute;discriminate.
- exact(paid_quote_ok _ _ _ _ _ _ _ Env P mark_select_ok _(reached_child _ _ _ _ _ _ Sq(seq_left_run _ _ _))M H).
- intros u L Hu.
exact(revert_exit_paid _ _ G4 u(reached_child _ _ _ _ _ _ Sq(seq_right_run _ _ _ _ L)) (YQ _ _ _ _ L(M:mapped(Ya5 s)))Hu).
Qed.
End QdbU.

Module QdbV.


Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG QjJ QjC Qis QyL QG1 QaE Qat Qqo QN QT QQ QJ Qaj Qei Qzl QsL Qob QIA QHq QGq Qb0 Qw8 Qmx QFi QHr Quc QhA QjQ QGA QsB QG0 Qod QmV Qbi Qbe QaL Qw9 QGl QG5 QHc QaX QnU QtR Qwc Qsj Qgq QcT QHw QcV QBB Qvv QHe Qcy Qof QGm Qba Qom Qi6 QGy Qam QjN Qn0 Qqf Qja Qav Qqs Qij QeM QeO Qlh Qo8 Qoq Qfm QJm QiJ QsD QLi Qa4 QsH QjS QeA Qc9 Qc7 Qaa.

Import QLp Qgk QNb QEA QMl QB5 QyV QJ Qaa QL5 QMr QJ0 QNz QNj QMR Qfm QkJ QFB QMZ QNn Qld QNX QL7 Qrp Qq1 QuZ QkL QaX QbS Qc2 QOp Qpb QtV QxZ Qfp QsZ.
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
Import Qbc QzH QT Qaw QU QZ Qay Qap QaD QN QQ Qdt Qak QaG QaK Qbf Qat QaE QhP QaZ QaH QY Qa6 Qqn QeV QEG QEL Qx0 Qc0 QhY Qbm QeX QmG Qc7 QaJ Qwj QcK Qdh Qac QbL Qb4 Qx4 Qa0.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG QjJ QjC Qis QyL QG1 QaE Qat Qqo QN QT QQ QJ Qaj Qei Qzl QsL Qob QIA QHq QGq Qb0 Qw8 Qmx QFi QHr Quc QhA QjQ QGA QsB QG0 Qod QmV Qbi Qbe QaL Qw9 QGl QG5 QHc QaX QnU QtR Qwc Qsj Qgq QcT QHw QcV QBB Qvv QHe Qcy Qof QGm Qba Qom Qi6 QGy Qam QjN Qn0 Qqf Qja Qav Qqs Qij QeM QeO Qlh Qo8 Qoq Qfm QJm QiJ QsD QLi Qa4 QsH QjS QeA Qc9 Qc7 Qaa.

Import QLp Qgk QNb QEA QMl QB5 QyV QJ Qaa QL5 QMr QJ0 QNz QNj QMR Qfm QkJ QFB QMZ QNn Qld QNX QL7 Qrp Qq1 QuZ QkL QaX QbS Qc2 QOp Qpb QtV QxZ Qfp QsZ QQp QU QaD Qb4 Qdh Qx4 Qa0 QDK Q2E QmM QEK Q2M Q2l QQW QFC QFH QTW QBZ QCP Q3C Q3v QCH Q1U QWu Q3D Q3E Qdal.
Open Scope N_scope.
Local Opaque walk known Ydo Yg4.
Import Qdam QWi QDj QdbG QSn QST.

Import QdbH Qc4 Qgk QdW7.


Definition cleanup_bound rate price:=covered_starts(fun _ _ s0 k=>forall s t j,
reached QG.entry_call(set_clock k s0)YV s ->
evaluate(YV,s)=(None,t) ->mapped s ->has_heap s ->YbS s t j ->
j+rate*room t<=price+rate*room s).
End QdbV.

Module QdbW.
Import Qyn Qhl Qk8 QY QwT Qj6 Qda Quj QCt QgA QjB Qcx QLS Qix QL0 QEX QHh Qm0 Qzj QcA QcZ QZ Qap QbY QaF QcO QaY QbB QbP Qcm Qqi Qd4 QkR QoM QMk Qpj QiP QwB QKE Qq9 Qji Qac QY2 QZu QyG QZj QZi QZv QZw QY3 Qbz QAY QL6 QmO Qa2 Qjv Qma Qad Qae.
Import Basic.
Import Qc2 Qau QjN Qam Qqs Qqf Qmx Qi6 Qja QuO QnM QhV Qo8 Qoq QGj QE1 QGZ QBx QCT QH1 QFx Qju Qxv Quc QcV QhA Qvv Q0a.
Import lemmas.
Import asm.
Import extra.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import QnY Qki Qne QJj QA9 Qi4 QlT Qdg QT QCC QBR Qkn QU QmC Qym QaJ Qep QiN Qbe Qx9 Qak Qaj QaO QH5 QCm QCp QaU Qpd QQ Qeg QUO QUZ QYZ QY0 QXj QYz QPC QUI QUP QPX QY1 QYK QWC QUQ Qw1 QJR QLB QiR Qab QjZ Qcu Qe4 QEz QjM Qi5 Qff Qln QTD QUY QUH Qm8 Qjj QPW QBK QTa QxV QVh QlB QOR.
Import Lia.
Import ffi.
Import pan_commonProps.
Import List.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory GasLimit.
Import Submission.
Import Qnh.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG QIS QMQ Qe7 QeC QfA QkN Qb5 QuT QvQ QjC QeA Qkx QjS Qai QjJ Qer Qew QdK Qik QdD QwL Qis Qcy QBQ Qxl Qwo QuP Qil Qjk QJl QjT QCV QAi QwO Qru Qvr Qt4 Qk0 QUN QaM Qny QIc QlU Qaa QN QWB QPI QSS QTI QWt Q0p QWL QvD QWS QCN QEe Qaz QNW Qga Qgn QjQ QaL QbS Qat QaE Qqo QJ Qbm Qgw QaD Qb4 QaX Qc4 QnH Qcf QWV QWU Qa4 QDf QZt Qlh Qij QeM QeO Qfm QiJ QE6 QSZ QXc QJu QTw Qcz QxX Qr7 QUg QJt QAk Qcn Qde Qav QEm Qi8 Qh7 Qba QXY Qh9 QYk QUR QXk QZW QSw Qrp Qq1 Qao QSv QXa QdW Qbg QCY Qxf QdP QhT Qbq Qgk Qfp Qld QZk Q1u QDK QxZ QuZ QCa QB6 QCO.






Import QCa QB6 QCO.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qyj QdYW QdYX QdYY QUl QdYZ QdYh QdYi QdYm QdYo Q4s.
Theorem priced_rounds input ctxt s0 k rate cheap dear:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YjwH(set_clock(k+3)s0)1 ->Y0b QG.entry_call start ->
YlGs QG.entry_call start rate cheap ->139+storage_cheap<=cheap ->139+YVN<=cheap ->
YQS QG.entry_call start rate(dear*32) ->
(forall s t j,reached QG.entry_call start YV s ->evaluate(YV,s)=(None,t) ->mapped s ->has_heap s ->YbS s t j ->j+rate*room t<=dear*32+rate*room s) ->
Q4s.ledger_rounds QG.entry_call start Y0E cheap dear rate.
Proof.
intros D start Prem Pay Split Cs Cc Medium CleanPrice s t c q j At M Act Tick Pot Open Heap Run Act' W.
assert(Mu:mapped(set_clock(k+3)s0))by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR _ _ _ D)).
pose proof(Pay _ _ _ At M Act Tick Pot Run Act')as(m&Pm&Less).
pose proof(storage_from_raised input ctxt s0 k D Prem)as Storage.
destruct Open as(c' &l&bal&Pot' &Fs&Bound&Status& ->);pose proof(YJr s _ _ Pot' Pot)as ->.
pose proof Act as(v&G&NZ).
assert(Iter:reached QG.entry_call start YV(dec_clock s))by(eapply reached_child;[exact At|exact(while_body_run _ _ _ v G NZ Tick)]).
destruct(Split _ _ _ Iter M Heap Run W)as(Room&Kinds);change(room(dec_clock s))with(room s)in Room,Kinds.
pose proof(N.mul_le_mono_l _ _ rate Room)as Rooms.
set(x:=more 3 s);set(y:=more 3 t).
assert(Dx:dec_clock x=more 3(dec_clock s))by exact(YjtH 3 s Tick).
assert(Up:set_clock(k+3)s0=more 3 start)by(symmetry;apply YjtE).
assert(Run':evaluate(YV,dec_clock x)=(None,y))by(rewrite Dx;apply YNz;[exact Run|discriminate]).
assert(On:Yao Yar x=true)by(apply YUL;[exact Act|lia]).
assert(On':Yao Yar y=true)by(apply YUL;[exact Act'|lia]).
assert(Rise:reached QG.entry_call(set_clock(k+3)s0)Yca x)by(rewrite Up;exact(YjtL 3 _ _ _ _ At)).
destruct(YWw _ _(proj1 Mu)Rise)as(top&Top&Pre).
pose proof(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2 Prem)))))))))as Above.
assert(Late:1<clock x)by(change(1<clock s+3);lia).
destruct(Above top Top x Pre On Late)as(Meter&Bank).
pose proof(YjwI _ _ Prem)as Drops.
assert(Fx:frames x l)by exact(YS3 s x l eq_refl eq_refl Fs).
assert(Back:forall i,frames y i ->frames t i)by(intros i;exact(YS3 y t i eq_refl eq_refl)).
destruct(YaN YI YV(dec_clock x))as(j2&W2).
destruct(classic(YbS(dec_clock x)y j2))as[Clean|NC2].
{ destruct(YkkE input ctxt s0(k+3)1 x y j2 D Drops Rise On Run' On' ltac:(change(1+1<=clock t+3);lia)Bank Clean)as(l' &Fa&Fb).
pose proof(YD8 x _ _ Fx Fa)as ->.
exists(m+64*N.of_nat l'+32);split;[exact(YGB _ _ _ Pm(Back _ Fb))|right;right;split;[lia|]].
rewrite Dx in Clean;exact(CleanPrice _ _ _ Iter Run M Heap(YkjO 3(dec_clock s)t j j2(proj1 M)Run W Clean)). }
assert(NC:~YbS(dec_clock s)t j).
{ intro Clean;apply NC2.
pose proof(YkkF 3(dec_clock s)t(dec_clock x)j j2(proj1 M)Run Clean W2 Dx)as Q;rewrite<-Dx in Q;exact Q. }
assert(Funded:bal=32).
{ destruct Status as[B|C];[exact B|exfalso].
destruct Pot as(ev&rec&tail&E&R&_).
destruct(YHZ _ _ _ Run W)as[H|H];[contradiction|].
pose proof(H ev rec E R)as V;change(Yhd s ev rec=1)in V;rewrite(C ev rec E R)in V;discriminate. }
subst bal.
assert(Arena:Y8 x).
{ destruct Drops as(_&U&P&_).
exact(Ymq(set_clock(k+3)s0)x Yca(1+1)Mu(Qau.Yae _ _ _ D)U P eq_refl Rise ltac:(change(1+1<=clock s+3);lia)). }
assert(Bytes:forall pc(b:word 8),eval(dec_clock s)(Yba(strlit "ev")0)=Some pc ->eval(Ybm(Ya5(dec_clock s))pc)Yaq=Some(ValWord(w2w b)) ->
eval(dec_clock x)(Yba(strlit "ev")0)=Some pc/\eval(Ybm(Ya5(dec_clock x))pc)Yaq=Some(ValWord(w2w b))).
{ intros pc b Pc Fetch;split;[rewrite Dx,YLC;exact Pc|].
rewrite Dx;change(Ybm(Ya5(more 3(dec_clock s)))pc)with(more 3(Ybm(Ya5(dec_clock s))pc));rewrite YLC;exact Fetch. }
pose proof(YkkB input ctxt s0(k+3)1 x y c D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Arena Meter
(YqT 3 s c Pot)j2 W2 NC2)as Level.
assert(Keep:exists p',Y0E t p' /\p'<=c+64*N.of_nat l+32).
{ destruct Level as[Stay|(_&m2&l' &Fa&Fb&Pm2&Deep)].
- exists(m+64*N.of_nat l+32);split;[exact(YGB _ _ _ Pm(Back _(YjE _ x y l Bank Stay Fx)))|lia].
- pose proof(YD8 x _ _ Fx Fa)as<-.
exists(m2+64*N.of_nat(Datatypes.S l)+32);split;[exact(YGB _ _ _(YlO 3 t m2 Pm2) (Back _ Fb))|lia]. }
assert(Cheap:j<=cheap ->exists p',Y0E t p' /\((p'<=c+64*N.of_nat l+32/\j+rate*room t<=cheap+rate*room s) \/(p'+98<=c+64*N.of_nat l+32/\exists n',Yft t n' /\n'+98<=c) \/(p'+32<=c+64*N.of_nat l+32/\j+rate*room t<=dear*32+rate*room s))).
{ intro Low;destruct Keep as(p' &Op&Le);exists p';split;[exact Op|left;split;[exact Le|lia]]. }
destruct Kinds as[Low|[(b&i&In&_&Op&Le)|Bad]];[|
|contradiction].
{ destruct Keep as(p' &Op&Le);exists p';split;[exact Op|left;split;[exact Le|exact Low]]. }
assert(Which:List.In(w2n b)[49;63;59;60] \/w2n b=255 \/List.In(w2n b)[84;85] \/ (w2n b=240 \/w2n b=245) \/ (w2n b=241 \/w2n b=242) \/ (w2n b=244 \/w2n b=250)).
{ cbn[List.In]in In|-*;repeat(destruct In as[H|In];[first[solve[right;symmetry in H;auto 10]|left;cbn[List.In];tauto]|]);contradiction. }
pose proof Op as(pc&Pc&Fetch&I).
destruct(Bytes pc b Pc Fetch)as(Pc2&Fetch2).
assert(Mid:~List.In(w2n b)[84;85;240;245] ->j+rate*room t<=dear*32+rate*room s).
{ intro Out;destruct(Medium _ _ _ Iter M Heap Run W)as(_& [A|[(b2&ii&I2&_& (p2&P2&F2&_) &_)|Bad]]);[exact A| |contradiction].
pose proof(Ykv(dec_clock s)pc p2 b b2 Pc P2 Fetch F2)as Eq.
exfalso;apply Out;rewrite Eq;exact I2. }
destruct Which as[Read|[Kill|[In2|[Which|Which]]]].
- specialize(Mid ltac:(cbn[List.In]in Read|-*;lia)).
destruct Level as[Stay|((pc3&b3& (Pc3&Fetch3) &Mem) &_)].
+destruct(YlGr input ctxt s0(k+3)1 x y c j2 pc b D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Meter(YqT 3 s c Pot)W2 NC2 Read Pc2 Fetch2)as[(m3&Pm3&Deep)|Off].
*exists(m3+64*N.of_nat l+32);split;[exact(YGB _ _ _(YlO 3 t m3 Pm3) (Back _(YjE _ x y l Bank Stay Fx)))|right;left;split;[lia|exists m3;split;[exact(YlO 3 t m3 Pm3)|lia]]].
*exists(m+64*N.of_nat l+0);split;[|right;right;split;[lia|exact Mid]].
exists m,l,0;exact(conj Pm(conj(Back _(YjE _ x y l Bank Stay Fx))(conj(N.le_0_l _) (conj(or_intror(Off:cold t))eq_refl)))).
+exfalso;pose proof(Ykv(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same in Mem;unfold YuY in Mem;cbn[List.In]in Read,Mem;lia.
- specialize(Mid ltac:(rewrite Kill;cbn[List.In];lia)).
pose proof(YlGm(dec_clock s)t j pc b M Run W NC Kill Pc Fetch)as Off.
destruct Level as[Stay|((pc3&b3& (Pc3&Fetch3) &Mem) &_)].
+exists(m+64*N.of_nat l+0);split;[|right;right;split;[lia|exact Mid]].
exists m,l,0;exact(conj Pm(conj(Back _(YjE _ x y l Bank Stay Fx))(conj(N.le_0_l _) (conj(or_intror Off)eq_refl)))).
+exfalso;pose proof(Ykv(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same,Kill in Mem;unfold YuY in Mem;cbn[List.In]in Mem;lia.
- destruct(Storage s t c j b i At M Act Tick Pot Run Act' W In2 NC Op Le)as[Small|(m3&Pm3&Deep)];[apply Cheap;lia|].
destruct Level as[Stay|((pc3&b3& (Pc3&Fetch3) &Mem) &_)].
+exists(m3+64*N.of_nat l+32);split;[exact(YGB _ _ _ Pm3(Back _(YjE _ x y l Bank Stay Fx)))|right;left;split;[lia|exists m3;split;[first[exact Pm3|exact(YlO 3 t m3 Pm3)]|lia]]].
+exfalso;pose proof(Ykv(dec_clock x)pc3 pc b3 b Pc3 Pc2 Fetch3 Fetch2)as Same.
rewrite Same in Mem;unfold YuY in Mem;cbn[List.In]in In2,Mem;lia.
- destruct(Ykkh input ctxt s0(k+3)1 x y c pc b D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Arena Meter
(YqT 3 s c Pot)j2 W2 NC2 Which Pc2 Fetch2)as[(Stay&m3&Pm3&Deep)|[(m3&l' &Fa&Fb&Pm3&Deep)|Poor]].
+exists(m3+64*N.of_nat l+32);split;[exact(YGB _ _ _(YlO 3 t m3 Pm3) (Back _(YjE _ x y l Bank Stay Fx)))|right;left;split;[lia|exists m3;split;[first[exact Pm3|exact(YlO 3 t m3 Pm3)]|lia]]].
+pose proof(YD8 x _ _ Fx Fa)as<-.
exists(m3+64*N.of_nat(Datatypes.S l)+32);split;[exact(YGB _ _ _(YlO 3 t m3 Pm3) (Back _ Fb))|right;left;split;[lia|exists m3;split;[first[exact Pm3|exact(YlO 3 t m3 Pm3)]|lia]]].
+apply Cheap.
assert(Poor':YkjD(dec_clock s)).
{ destruct Poor as(ev&rec&Al&Fr&Gap&Few);exists ev,rec.
exact(conj(Ywj x(dec_clock s)ev rec eq_refl Al)(conj Fr(conj Gap Few))). }
pose proof(YklB input ctxt s0 k(dec_clock s)t j i pc b D Iter Run W NC Which Pc Fetch I Poor')as Small.
lia.
- specialize(Mid ltac:(cbn[List.In];lia)).
destruct(YlGW input ctxt s0(k+3)1 x y c pc b D Drops Rise On Run' On' ltac:(change(1+1<clock t+3);lia)Bank Arena Meter
(YqT 3 s c Pot)j2 W2 NC2 Which Pc2 Fetch2)as[(Stay&m3&Pm3&Deep)|[(m3&l' &Fa&Fb&Pm3&Deep)|(Stay&Off)]].
+exists(m3+64*N.of_nat l+32);split;[exact(YGB _ _ _(YlO 3 t m3 Pm3) (Back _(YjE _ x y l Bank Stay Fx)))|right;right;split;[lia|exact Mid]].
+pose proof(YD8 x _ _ Fx Fa)as<-.
exists(m3+64*N.of_nat(Datatypes.S l)+32);split;[exact(YGB _ _ _(YlO 3 t m3 Pm3) (Back _ Fb))|right;right;split;[lia|exact Mid]].
+exists(m+64*N.of_nat l+0);split;[|right;right;split;[lia|exact Mid]].
exists m,l,0;refine(conj Pm(conj(Back _(YjE _ x y l Bank Stay Fx))(conj(N.le_0_l _) (conj(or_intror _)eq_refl)))).
exact(Off:cold t).
Qed.
End QdbW.

Module QdbX.
Import Qyn Qhl Qk8 QY QwT Qj6 Qda Quj QCt QgA QjB Qcx QLS Qix QL0 QEX QHh Qm0 Qzj QcA QcZ QZ Qap QbY QaF QcO QaY QbB QbP Qcm Qqi Qd4 QkR QoM QMk Qpj QiP QwB QKE Qq9 Qji Qac QY2 QZu QyG QZj QZi QZv QZw QY3 Qbz QAY QL6 QmO Qa2 Qjv Qma Qad Qae.
Import Basic.
Import Qc2 Qau QjN Qam Qqs Qqf Qmx Qi6 Qja QuO QnM QhV Qo8 Qoq QGj QE1 QGZ QBx QCT QH1 QFx Qju Qxv Quc QcV QhA Qvv Q0a.
Import lemmas.
Import asm.
Import extra.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import QnY Qki Qne QJj QA9 Qi4 QlT Qdg QT QCC QBR Qkn QU QmC Qym QaJ Qep QiN Qbe Qx9 Qak Qaj QaO QH5 QCm QCp QaU Qpd QQ Qeg QUO QUZ QYZ QY0 QXj QYz QPC QUI QUP QPX QY1 QYK QWC QUQ Qw1 QJR QLB QiR Qab QjZ Qcu Qe4 QEz QjM Qi5 Qff Qln QTD QUY QUH Qm8 Qjj QPW QBK QTa QxV QVh QlB QOR.
Import Lia.
Import ffi.
Import pan_commonProps.
Import List.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory GasLimit.
Import Submission.
Import Qnh.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG QIS QMQ Qe7 QeC QfA QkN Qb5 QuT QvQ QjC QeA Qkx QjS Qai QjJ Qer Qew QdK Qik QdD QwL Qis Qcy QBQ Qxl Qwo QuP Qil Qjk QJl QjT QCV QAi QwO Qru Qvr Qt4 Qk0 QUN QaM Qny QIc QlU Qaa QN QWB QPI QSS QTI QWt Q0p QWL QvD QWS QCN QEe Qaz QNW Qga Qgn QjQ QaL QbS Qat QaE Qqo QJ Qbm Qgw QaD Qb4 QaX Qc4 QnH Qcf QWV QWU Qa4 QDf QZt Qlh Qij QeM QeO Qfm QiJ QE6 QSZ QXc QJu QTw Qcz QxX Qr7 QUg QJt QAk Qcn Qde Qav QEm Qi8 Qh7 Qba QXY Qh9 QYk QUR QXk QZW QSw Qrp Qq1 Qao QSv QXa QdW Qbg QCY Qxf QdP QhT Qbq Qgk Qfp Qld QZk Q1u QDK QxZ QuZ QCa QB6 QCO.






Import QCa QB6 QCO.
Open Scope N_scope.
Import ListNotations.
Import Qyj QsZ QBZ QCP QUS QYA Q3Y Q2D Q2L QH0 Qik Qam.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import Q1N QEK Qld QdY6 Q3e QdYZ QdYi QdYo QdbV QdYn QdbW Q4s.
Theorem hot_frames_from rate cheap dear terminal middle high clean:
middle<=dear*32 ->high<=(cheap+dear)*98 ->clean<=dear*32 ->
covered_starts(fun _ _ s0 k=>YQS QG.entry_call(set_clock k s0)rate middle) ->
cleanup_bound rate clean ->139+storage_cheap<=cheap ->139+YVN<=cheap ->
covered_starts(fun _ _ s0 k=>YlGs QG.entry_call(set_clock k s0)rate cheap) ->YFT rate YV terminal ->
covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call(set_clock k s0)YV s ->evaluate(YV,s)=(None,t) ->mapped s ->has_heap s ->Yfx rate s YV high) ->
covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)Yal sys ->
Yb7 rate Yal sys(Yh guestFn_run_frames) (ledger_total cheap dear terminal YE7(YE7+130))).
Proof.
intros Lm Lh Lc Med Cl Cs Cc Split Dear Done.
refine(YbZ _ _ _(YaA _ _(YaA _ _ Yhr(YaA _ _ Split(YaA _ _ Med Cl)))(YaA _ _(YaA _ _(YaA _ _ Dear Done)Ykzr)
(YaA _ _ Yc3(YkjQ _ 3(YaA _ _ Yc3 YfK)))))).
intros input ctxt s0 k((D&Rounds&Medium&Clean) & ((Row&Fin) &Fund) &Facts&Late&Meter&_)sys Top.
unfold start_setup in D;unfold Yf2 in Facts,Late;cbv zeta in Facts,Late.
destruct Facts as(_&_&_&_&Pay&_);destruct Late as(_&Checked&_).
pose proof(YkjP input ctxt s0(k+3)D Meter Checked)as Prem.
refine(ledger_run_frames _ _ Y0E cheap dear terminal rate _ _
(YlA rate _ _ Yal sys YV terminal Top Row)_ _ _ _ _).
- intros s t n R;exact(Pay s t n(Yn _ _ _ _ _ _ Top R)).
- intros s u n p j R;refine(QdbW.priced_rounds input ctxt s0 k rate cheap dear D Prem Pay Rounds Cs Cc _ _ s u n p j(Yn _ _ _ _ _ _ Top R)).
+intros a b i Reach Map Has Run W;destruct(Medium a b i Reach Map Has Run W)as[H[K|K]];split;auto;left;lia.
+intros a b i Reach Run Map Has Step;pose proof(Clean a b i Reach Run Map Has Step);lia.
- intros s t R Run Map Has;specialize(Fin s t(Yn _ _ _ _ _ _ Top R)Run Map Has).
intros r u j Ev Nt W;destruct(Fin r u j Ev Nt W);split;[lia|assumption].
- intros s t q Me G;exact(YlGX s t q Me G).
- intros h At M;destruct(Fund sys h Top At M)as(n&q&G&B& (m&l&P&L& ->) &Cap).
exists n,(m+64*N.of_nat l+32);refine(conj G(conj B(conj(YGB _ _ _ P L)_)));lia.
Qed.
End QdbX.

Module QdbY.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG QjJ QjC Qis QyL QG1 QaE Qat Qqo QN QT QQ QJ Qaj Qei Qzl QsL Qob QIA QHq QGq Qb0 Qw8 Qmx QFi QHr Quc QhA QjQ QGA QsB QG0 Qod QmV Qbi Qbe QaL Qw9 QGl QG5 QHc QaX QnU QtR Qwc Qsj Qgq QcT QHw QcV QBB Qvv QHe Qcy Qof QGm Qba Qom Qi6 QGy Qam QjN Qn0 Qqf Qja Qav Qqs Qij QeM QeO Qlh Qo8 Qoq Qfm QJm QiJ QsD QLi Qa4 QsH QjS QeA Qc9 Qc7 Qaa.

Open Scope N_scope.
Import QLp Qgk QNb QEA QMl QB5 QyV QJ Qaa QL5 QMr QJ0 QNz QNj QMR Qfm QkJ QFB QMZ QNn Qld QNX QL7 Qrp Qq1 QuZ QkL QaX QbS Qc2 QOp Qpb QtV QxZ QhI QQp QmM Qfp Qdh.
Import words.
Import QQW QWi QY5 Qyj QeM QeO QDj QdW7 QCH QEi QTW Qdal.
Local Opaque evaluate Yi guestAst evaluate_decls Yl9 Ydo walk.
Import Qdam.



Import QAG QdbI.
Definition live_ranges:list rng:=[(0,31);(32,47);(48,48);(50,58);(61,62);(64,83);(86,95);(96,159);(160,164);(165,239);(243,243);(246,249);(251,253);(254,254);(256,2^64-1)].
Definition quick_price:N:=Eval vm_compute in match Yl9 account_rates lean_rate extras[84;85;240;245;241;242;244;250;255;49;63;59;60]live_ranges with Some n=>n|None=>0 end.
Print quick_price.
Lemma checked:YfN(Yl9 account_rates lean_rate extras[84;85;240;245;241;242;244;250;255;49;63;59;60]live_ranges)quick_price=true.
Proof. vm_compute;reflexivity. Qed.
End QdbY.

Module QdbZ.

Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG QjJ QjC Qis QyL QG1 QaE Qat Qqo QN QT QQ QJ Qaj Qei Qzl QsL Qob QIA QHq QGq Qb0 Qw8 Qmx QFi QHr Quc QhA QjQ QGA QsB QG0 Qod QmV Qbi Qbe QaL Qw9 QGl QG5 QHc QaX QnU QtR Qwc Qsj Qgq QcT QHw QcV QBB Qvv QHe Qcy Qof QGm Qba Qom Qi6 QGy Qam QjN Qn0 Qqf Qja Qav Qqs Qij QeM QeO Qlh Qo8 Qoq Qfm QJm QiJ QsD QLi Qa4 QsH QjS QeA Qc9 Qc7 Qaa.

Open Scope N_scope.
Import QLp Qgk QNb QEA QMl QB5 QyV QJ Qaa QL5 QMr QJ0 QNz QNj QMR Qfm QkJ QFB QMZ QNn Qld QNX QL7 Qrp Qq1 QuZ QkL QaX QbS Qc2 QOp Qpb QtV QxZ QhI QQp QmM Qfp Qdh.
Import words.
Import QQW QWi QY5 Qyj QeM QeO QDj QdW7 QCH QEi QTW Qdal.
Local Opaque evaluate Yi guestAst evaluate_decls Yl9 Ydo walk.
Import Qdam.



Import QAG QdbI.


Local Opaque grow Yl9 Ydo known YiW.
Import Q4I.
Lemma leaf_given {F} root(start:state 64 F):
YbV root start(strlit "ws_account_leaf",leaf_fee).
Proof.
assert(G:List.Forall(YbV root start)trie_given).
{ constructor;[refine(Yg2 _ _ "trie_lookup" _ _ _(Yfi _ _ _ _(trie_lookup_work F)));vm_compute;reflexivity|constructor]. }
intros ps p sh D.
exact(Yke0 root start trie_given(YQl trie_given)(strlit "ws_account_leaf")
(Y5d root start trie_given G)_ ps p sh leaf_fee D leaf_checked).
Qed.
Lemma ws_decl:FLOOKUP Yi(strlit "ws_get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_ws_get_account_optional,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma ws_entry {F} root(start:state 64 F):
List.Forall(YbV root start)extras ->
YdY lean_rate root start(strlit "ws_get_account_optional",([top],66322741437990)).
Proof.
intros G ps body sh D s vs R M H _ _ _.
assert(E:body=Yh guestFn_ws_get_account_optional)by exact(f_equal body_of(eq_trans(eq_sym D)ws_decl)). subst body.
exact(grow_ok lean_rate _ _ root start(Ylj root start extras G) (YmB root start)100%nat _[]_ s fast_checked R M H(knows_none F s)).
Qed.
Import QdbY QdYZ QdYi QdYo.
Theorem quick_given quick_price(checked:YfN(Yl9 account_rates lean_rate extras[84;85;240;245;241;242;244;250;255;49;63;59;60]live_ranges)quick_price=true):YsJ Yie ->covered_starts(fun _ _ s0 k=>YlGs QG.entry_call(set_clock k s0)lean_rate quick_price).
Proof.
intro G;refine(YbZ _ _ _(YaA _ _ G(YaA _ _ YL2 QdbF.done_pairs_hold)));intros input ctxt s0 k(H&Site&Ready)s t j At M Heap E W.
assert(Gm:List.Forall(YbV YV s)extras).
{ unfold extras;apply List.Forall_app;split.
- constructor;[refine(Yg2 _ _ "destroy_storage" _ _ _(Site s At));vm_compute;reflexivity|exact(List.Forall_inv_tail(H s At))].
- constructor;[refine(Yg2 _ _ "calculate_blob_gas_price" _ _ _(Yfi _ _ _ _(QdbT.sharp_blob_price _)));vm_compute;reflexivity|constructor;[apply leaf_given|constructor]]. }
refine(proj2(YlC3 YV s account_rates lean_rate extras[84;85;240;245;241;242;244;250;255;49;63;59;60]live_ranges quick_price
Gm _(Ygh _ _ checked)s t j(reached_root _ _)M Heap E W)).
unfold account_rates;apply Ysb;[exact(Ylj _ _ _ Gm)|apply YmB|].
constructor;[exact(ws_entry _ _ Gm)|].
exact(List.Forall_cons _(pre_entry _ _ _(run_precompile_paid _ _(H s At) (Ready s t At E))) (List.Forall_nil _)).
Qed.
End QdbZ.

Module Qdba.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG QjJ QjC Qis QyL QG1 QaE Qat Qqo QN QT QQ QJ Qaj Qei Qzl QsL Qob QIA QHq QGq Qb0 Qw8 Qmx QFi QHr Quc QhA QjQ QGA QsB QG0 Qod QmV Qbi Qbe QaL Qw9 QGl QG5 QHc QaX QnU QtR Qwc Qsj Qgq QcT QHw QcV QBB Qvv QHe Qcy Qof QGm Qba Qom Qi6 QGy Qam QjN Qn0 Qqf Qja Qav Qqs Qij QeM QeO Qlh Qo8 Qoq Qfm QJm QiJ QsD QLi Qa4 QsH QjS QeA Qc9 Qc7 Qaa.

Open Scope N_scope.
Import QLp Qgk QNb QEA QMl QB5 QyV QJ Qaa QL5 QMr QJ0 QNz QNj QMR Qfm QkJ QFB QMZ QNn Qld QNX QL7 Qrp Qq1 QuZ QkL QaX QbS Qc2 QOp Qpb QtV QxZ QhI QQp QmM Qfp Qdh.
Import words.
Import QQW QWi QY5 Qyj QeM QeO QDj QdW7 QCH QEi QTW Qdal.
Local Opaque evaluate Yi guestAst evaluate_decls Yl9 Ydo walk.
Import Qdam.



Import QAG QdbI.
Definition quick_price:N:=Eval vm_compute in match Yl9 account_rates lean_rate extras[84;85;240;245]YNG with Some n=>n|None=>0 end.
Print quick_price.
Lemma checked:YfN(Yl9 account_rates lean_rate extras[84;85;240;245]YNG)quick_price=true.
Proof. vm_compute;reflexivity. Qed.
End Qdba.

Module Qdbb.

Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG QjJ QjC Qis QyL QG1 QaE Qat Qqo QN QT QQ QJ Qaj Qei Qzl QsL Qob QIA QHq QGq Qb0 Qw8 Qmx QFi QHr Quc QhA QjQ QGA QsB QG0 Qod QmV Qbi Qbe QaL Qw9 QGl QG5 QHc QaX QnU QtR Qwc Qsj Qgq QcT QHw QcV QBB Qvv QHe Qcy Qof QGm Qba Qom Qi6 QGy Qam QjN Qn0 Qqf Qja Qav Qqs Qij QeM QeO Qlh Qo8 Qoq Qfm QJm QiJ QsD QLi Qa4 QsH QjS QeA Qc9 Qc7 Qaa.

Open Scope N_scope.
Import QLp Qgk QNb QEA QMl QB5 QyV QJ Qaa QL5 QMr QJ0 QNz QNj QMR Qfm QkJ QFB QMZ QNn Qld QNX QL7 Qrp Qq1 QuZ QkL QaX QbS Qc2 QOp Qpb QtV QxZ QhI QQp QmM Qfp Qdh.
Import words.
Import QQW QWi QY5 Qyj QeM QeO QDj QdW7 QCH QEi QTW Qdal.
Local Opaque evaluate Yi guestAst evaluate_decls Yl9 Ydo walk.
Import Qdam.



Import QAG QdbI.


Local Opaque grow Yl9 Ydo known YiW.
Import Q4I.
Lemma leaf_given {F} root(start:state 64 F):
YbV root start(strlit "ws_account_leaf",leaf_fee).
Proof.
assert(G:List.Forall(YbV root start)trie_given).
{ constructor;[refine(Yg2 _ _ "trie_lookup" _ _ _(Yfi _ _ _ _(trie_lookup_work F)));vm_compute;reflexivity|constructor]. }
intros ps p sh D.
exact(Yke0 root start trie_given(YQl trie_given)(strlit "ws_account_leaf")
(Y5d root start trie_given G)_ ps p sh leaf_fee D leaf_checked).
Qed.
Lemma ws_decl:FLOOKUP Yi(strlit "ws_get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_ws_get_account_optional,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma ws_entry {F} root(start:state 64 F):
List.Forall(YbV root start)extras ->
YdY lean_rate root start(strlit "ws_get_account_optional",([top],66322741437990)).
Proof.
intros G ps body sh D s vs R M H _ _ _.
assert(E:body=Yh guestFn_ws_get_account_optional)by exact(f_equal body_of(eq_trans(eq_sym D)ws_decl)). subst body.
exact(grow_ok lean_rate _ _ root start(Ylj root start extras G) (YmB root start)100%nat _[]_ s fast_checked R M H(knows_none F s)).
Qed.
Theorem quick_given quick_price(checked:YfN(Yl9 account_rates lean_rate extras[84;85;240;245]YNG)quick_price=true):YsJ Yie ->covered_starts(fun _ _ s0 k=>YQS QG.entry_call(set_clock k s0)lean_rate quick_price).
Proof.
intro G;refine(YbZ _ _ _(YaA _ _ G(YaA _ _ YL2 QdbF.done_pairs_hold)));intros input ctxt s0 k(H&Site&Ready)s t j At M Heap E W.
assert(Gm:List.Forall(YbV YV s)extras).
{ unfold extras;apply List.Forall_app;split.
- constructor;[refine(Yg2 _ _ "destroy_storage" _ _ _(Site s At));vm_compute;reflexivity|exact(List.Forall_inv_tail(H s At))].
- constructor;[refine(Yg2 _ _ "calculate_blob_gas_price" _ _ _(Yfi _ _ _ _(QdbT.sharp_blob_price _)));vm_compute;reflexivity|constructor;[apply leaf_given|constructor]]. }
refine(proj2(YlC3 YV s account_rates lean_rate extras[84;85;240;245]YNG quick_price
Gm _(Ygh _ _ checked)s t j(reached_root _ _)M Heap E W)).
unfold account_rates;apply Ysb;[exact(Ylj _ _ _ Gm)|apply YmB|].
constructor;[exact(ws_entry _ _ Gm)|].
exact(List.Forall_cons _(pre_entry _ _ _(run_precompile_paid _ _(H s At) (Ready s t At E))) (List.Forall_nil _)).
Qed.
End Qdbb.

Module Qdbc.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG QjJ QjC Qis QyL QG1 QaE Qat Qqo QN QT QQ QJ Qaj Qei Qzl QsL Qob QIA QHq QGq Qb0 Qw8 Qmx QFi QHr Quc QhA QjQ QGA QsB QG0 Qod QmV Qbi Qbe QaL Qw9 QGl QG5 QHc QaX QnU QtR Qwc Qsj Qgq QcT QHw QcV QBB Qvv QHe Qcy Qof QGm Qba Qom Qi6 QGy Qam QjN Qn0 Qqf Qja Qav Qqs Qij QeM QeO Qlh Qo8 Qoq Qfm QJm QiJ QsD QLi Qa4 QsH QjS QeA Qc9 Qc7 Qaa.

Import QLp Qgk QNb QEA QMl QB5 QyV QJ Qaa QL5 QMr QJ0 QNz QNj QMR Qfm QkJ QFB QMZ QNn Qld QNX QL7 Qrp Qq1 QuZ QkL QaX QbS Qc2 QOp Qpb QtV QxZ Qfp QsZ.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbc QzH QT Qaw Qay QN QQ Qdt Qak QaG QaK Qbf Qat QaE QhP QaZ QaH Qa6 Qqn QeV QEG QEL Qx0 Qc0 QhY Qbm QeX QmG Qc7 QaJ Qwj QcK QbL.

Import QsZ QU QaD Qb4 Qx4 Qa0 QDK Q2E QEK Q2M Q2l QFC QFH QBZ QCP Q3C Q3v Q1U QWu Q3D Q3E.



Import QdbG QSn QST QdbH Qc4 Qgk QhI QQp QmM Qfp Qdh QQW QWi QY5 Qyj QeM QeO QDj QdW7 QCH QEi QTW Qdal Qdam QAG QdbI Qyn Qhl Qk8 QY QwT Qj6 Qda Quj QCt QgA QjB Qcx QLS Qix QL0 QEX QHh Qm0 Qzj QcA QcZ QZ Qap QbY QaF QcO QaY QbB QbP Qcm Qqi Qd4 QkR QoM QMk Qpj QiP QwB QKE Qq9 Qji Qac QY2 QZu QyG QZj QZi QZv QZw QY3 Qbz QAY QL6 QmO Qa2 Qjv Qma Qad Qae.
Import Basic.
Import Qc2 Qau QjN Qam Qqs Qqf Qmx Qi6 Qja QuO QnM QhV Qo8 Qoq QGj QE1 QGZ QBx QCT QH1 QFx Qju Qxv Quc QcV QhA Qvv Q0a.
Import extra.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import QnY Qki Qne QJj QA9 Qi4 QlT Qdg QT QCC QBR Qkn QU QmC Qym QaJ Qep QiN Qbe Qx9 Qak Qaj QaO QH5 QCm QCp QaU Qpd QQ Qeg QUO QUZ QYZ QY0 QXj QYz QPC QUI QUP QPX QY1 QYK QWC QUQ Qw1 QJR QLB QiR Qab QjZ Qcu Qe4 QEz QjM Qi5 Qff Qln QTD QUY QUH Qm8 Qjj QPW QBK QTa QxV QVh QlB QOR.
Import Lia.
Import pan_commonProps.
Import List.
Import Ast HostMemory GasLimit.
Import Qnh.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG QIS QMQ Qe7 QeC QfA QkN Qb5 QuT QvQ QjC QeA Qkx QjS Qai QjJ Qer Qew QdK Qik QdD QwL Qis Qcy QBQ Qxl Qwo QuP Qil Qjk QJl QjT QCV QAi QwO Qru Qvr Qt4 Qk0 QUN QaM Qny QIc QlU Qaa QN QWB QPI QSS QTI QWt Q0p QWL QvD QWS QCN QEe Qaz QNW Qga Qgn QjQ QaL QbS Qat QaE Qqo QJ Qbm Qgw QaD Qb4 QaX Qc4 QnH Qcf QWV QWU Qa4 QDf QZt Qlh Qij QeM QeO Qfm QiJ QE6 QSZ QXc QJu QTw Qcz QxX Qr7 QUg QJt QAk Qcn Qde Qav QEm Qi8 Qh7 Qba QXY Qh9 QYk QUR QXk QZW QSw Qrp Qq1 Qao QSv QXa QdW Qbg QCY Qxf QdP QhT Qbq Qgk Qfp Qld QZk Q1u QDK QxZ QuZ QCa QB6 QCO.




Import QCa QB6 QCO Qyj QsZ QBZ QCP QUS QYA Q3Y Q2D Q2L QH0 Qik Qam Q1N QEK Qld Q6p QFC Q54 QFH QCH QEi QDj Q4f Q6q Q6C Q55 QXQ Q56 QNI QY4 Qdal QdbU Qdam QdbG QdbX Q3e QdbY QdbZ QdbH Q4s QdbV.

Import QdbI Qdba QdbG QdbV Q5b QF6 QxY QwV Qpw Qyc QxR QA6 Qzh.

Import Q6T.
Import Base.
Import list.
Import QbW Qat QN QT QU QQ QbS QcV QhI QkL QK9 QNi Qpw Qyf QmM QxR Qyc QwV QtV QxY Qc2 QZ3 QmH QxB QAp QAP.
Import Lia List.
Import words alignment.

Import SourceSemantics.
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ Qit Qp1 QhI QmH Qzh QnU QbS QbW QkJ Qul QtG QfG Qei Qa1 QK8 Qjm QPz QsO QxA QRf QAp QxB QAP QKP Q4t QF6.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst source_work.
 
Definition quick_low:Yox:=Yuj|+(strlit"u256_divmod",YlD9)|+(strlit"u256_div",YlDB)|+(strlit"u256_mod",YlDF)|+(strlit"u256_mulmod",YZK)|+(strlit"u256_addmod",YZK)|+(strlit"fn_mul",YlDL)|+(strlit"trie_lookup",Q4I.trie_lookup_price).
Lemma quick_low_env F:@Yds F(YaX quick_low).
Proof.
unfold quick_low.
refine(YIE _ _ _ _ _);[|refine(named "trie_lookup" (Yh guestFn_trie_lookup)_ _ _);[vm_compute;reflexivity|exact(Q4I.trie_lookup_work F)]].
refine(YIE _ _ _ _ _);[|refine(named "fn_mul" (Yh guestFn_fn_mul)_ _ _);[vm_compute;reflexivity|exact(YlDM F)]].
refine(YIE _ _ _ _ _);[|refine(named "u256_addmod" (Yh guestFn_u256_addmod)_ _ _);[vm_compute;reflexivity|exact(YlDK F)]].
refine(YIE _ _ _ _ _);[|refine(named "u256_mulmod" (Yh guestFn_u256_mulmod)_ _ _);[vm_compute;reflexivity|exact(YlDJ F)]].
refine(YIE _ _ _ _ _);[|refine(named "u256_mod" (Yh guestFn_u256_mod)_ _ _);[vm_compute;reflexivity|exact(YlDG F)]].
refine(YIE _ _ _ _ _);[|refine(named "u256_div" (Yh guestFn_u256_div)_ _ _);[vm_compute;reflexivity|exact(YlDC F)]].
refine(YIE _ _ _ _ _);[|refine(named "u256_divmod" (Yh guestFn_u256_divmod)_ _ _);[vm_compute;reflexivity|exact(YlDA F)]].
exact(@YOv F).
Qed.
Definition fix_plan:list order:=[Do(Sink 300 "htab_find_leaf");
Do(Row 400 "memeq" [top;top;(0,0)]);
Do(Row 400 "memeq" [top;top;(8,8)]);
Do(Row 400 "memeq" [top;top;(16,16)]);
Do(Row 400 "memeq" [top;top;(20,20)]);
Do(Row 400 "memeq" [top;top;(32,32)]);
Do(Row 400 "memeq" [top;top;(40,40)]);
Do(Row 400 "memeq" [top;top;(48,48)]);
Do(Row 400 "memeq" [top;top;(52,52)]);
Do(Row 400 "memeq" [top;top;(56,56)]);
Do(Sink 300 "memeq");
Do(Sink 300 "htab_has");
Do(Sink 300 "is_warm_address");
Do(Sink 300 "access_gas_cost");
Do(Sink 300 "trap_with");
Do(Sink 300 "alloc");
Do(Row 400 "memcpy" [top;top;(0,0)]);
Do(Row 400 "memcpy" [top;top;(1,1)]);
Do(Row 400 "memcpy" [top;top;(3,3)]);
Do(Row 400 "memcpy" [top;top;(8,8)]);
Do(Row 400 "memcpy" [top;top;(12,12)]);
Do(Row 400 "memcpy" [top;top;(20,20)]);
Do(Row 400 "memcpy" [top;top;(21,21)]);
Do(Row 400 "memcpy" [top;top;(24,24)]);
Do(Row 400 "memcpy" [top;top;(28,28)]);
Do(Row 400 "memcpy" [top;top;(32,32)]);
Do(Row 400 "memcpy" [top;top;(40,40)]);
Do(Row 400 "memcpy" [top;top;(44,44)]);
Do(Row 400 "memcpy" [top;top;(48,48)]);
Do(Row 400 "memcpy" [top;top;(52,52)]);
Do(Row 400 "memcpy" [top;top;(56,56)]);
Do(Row 400 "memcpy" [top;top;(64,64)]);
Do(Row 400 "memcpy" [top;top;(76,76)]);
Do(Row 400 "memcpy" [top;top;(80,80)]);
Do(Row 400 "memcpy" [top;top;(88,88)]);
Do(Row 400 "memcpy" [top;top;(96,96)]);
Do(Row 400 "memcpy" [top;top;(112,112)]);
Do(Row 400 "memcpy" [top;top;(144,144)]);
Do(Row 400 "memcpy" [top;top;(160,160)]);
Do(Row 400 "memcpy" [top;top;(184,184)]);
Do(Row 400 "memcpy" [top;top;(192,192)]);
Do(Sink 300 "memcpy");
Do(Sink 300 "htab_grow");
Do(Sink 300 "htab_new_node");
Do(Sink 300 "htab_new_leaf");
Do(Sink 300 "htab_first_diff");
Do(Sink 300 "htab_new_internal");
Do(Sink 300 "htab_set");
Do(Sink 300 "htab_get");
Do(Sink 300 "record_pre_state_read");
Do(Sink 300 "heap_mark");
Do(Row 400 "memzero" [top;(8,8)]);
Do(Row 400 "memzero" [top;(12,12)]);
Do(Row 400 "memzero" [top;(16,16)]);
Do(Row 400 "memzero" [top;(20,20)]);
Do(Row 400 "memzero" [top;(24,24)]);
Do(Row 400 "memzero" [top;(32,32)]);
Do(Row 400 "memzero" [top;(63,63)]);
Do(Row 400 "memzero" [top;(64,64)]);
Do(Row 400 "memzero" [top;(80,80)]);
Do(Row 400 "memzero" [top;(88,88)]);
Do(Row 400 "memzero" [top;(96,96)]);
Do(Row 400 "memzero" [top;(104,104)]);
Do(Row 400 "memzero" [top;(120,120)]);
Do(Row 400 "memzero" [top;(128,128)]);
Do(Row 400 "memzero" [top;(136,136)]);
Do(Row 400 "memzero" [top;(176,176)]);
Do(Row 400 "memzero" [top;(192,192)]);
Do(Row 400 "memzero" [top;(200,200)]);
Do(Row 400 "memzero" [top;(248,248)]);
Do(Row 400 "memzero" [top;(256,256)]);
Do(Row 400 "memzero" [top;(280,280)]);
Do(Sink 300 "memzero");
Do(Sink 300 "keccak_f1600");
Do(Sink 300 "keccak_absorb_block");
Do(Row 400 "keccak256" [top;(20,20);top]);
Do(Row 400 "keccak256" [top;(24,24);top]);
Do(Row 400 "keccak256" [top;(32,32);top]);
Do(Row 400 "keccak256" [top;(64,64);top]);
Do(Sink 300 "keccak256");
Do(Row 400 "key_to_nibbles" [top;(20,20);top]);
Do(Row 400 "key_to_nibbles" [top;(32,32);top]);
Do(Sink 300 "key_to_nibbles");
Do(Sink 300 "mpt_fail");
Do(Sink 300 "trie_walk");
Do(Sink 300 "trie_lookup");
Do(Sink 300 "heap_release");
Do(Sink 300 "ws_account_leaf");
Do(Sink 300 "rlp_fail");
Do(Sink 300 "rlp_read_length");
Do(Sink 300 "rlp_item_header");
Do(Sink 300 "scratch_mark");
Do(Sink 300 "scratch_release");
Do(Sink 300 "rlp_validate_items");
Do(Sink 300 "rlp_item_total");
Do(Sink 300 "rlp_list_count");
Do(Sink 300 "rlp_item");
Do(Sink 300 "rlp_decode_fully");
Do(Sink 300 "rlp_item_total_unchecked");
Do(Sink 300 "rlp_list_to_slices");
Do(Sink 300 "decode_account_from_leaf");
Do(Sink 300 "ws_get_account_optional");
Do(Sink 300 "get_pre_state_account_optional");
Do(Sink 300 "get_account_optional");
Do(Sink 300 "acct_new");
Do(Sink 300 "acct_empty");
Do(Sink 300 "get_account");
Do(Sink 300 "ws_storage_root_of");
Do(Sink 300 "ws_account_has_storage");
Do(Sink 300 "account_has_storage");
Do(Sink 300 "account_deployable");
Do(Sink 300 "acct_copy");
Do(Sink 300 "u256_is_zero");
Do(Sink 300 "acct_is_empty");
Do(Sink 300 "add_sat");
Do(Sink 300 "bswap64");
Do(Sink 300 "address_to_u256");
Do(Sink 300 "bit_length64");
Do(Sink 300 "be_top_bit");
Do(Sink 300 "block_env");
Do(Row 400 "buffer_read" [top;top;top;(32,32);top]);
Do(Row 400 "buffer_read" [top;top;top;(0,32);top]);
Do(Sink 300 "buffer_read");
Do(Sink 300 "calculate_blob_gas_price");
Do(Sink 300 "sk_make");
Do(Sink 300 "nodedb_lookup");
Do(Sink 300 "ws_get_code");
Do(Sink 300 "get_code");
Do(Sink 300 "ext_code_of");
Do(Sink 300 "is_valid_delegation");
Do(Sink 300 "calculate_delegation_cost");
Do(Sink 300 "calculate_message_call_gas");
Do(Sink 300 "ceil32");
Do(Sink 300 "charge_gas");
Do(Sink 300 "charge_state_gas");
Do(Sink 300 "sat_word");
Do(Sink 300 "words_of");
Do(Sink 300 "mul64x64");
Do(Sink 300 "memory_gas_cost");
Do(Sink 300 "extend_memory_cost1");
Do(Sink 300 "frame_mem_alloc");
Do(Sink 300 "extend_memory");
Do(Sink 300 "charge_with_memory");
Do(Sink 300 "check_gas");
Do(Sink 300 "scratch_alloc");
Do(Sink 300 "msg_new_scratch");
Do(Sink 300 "child_message");
Do(Sink 300 "code_imm");
Do(Sink 300 "compact_to_nibbles");
Do(Sink 300 "rlp_be_len");
Do(Sink 300 "rlp_put_be");
Do(Sink 300 "rlp_write_header");
Do(Sink 300 "rlp_encode_bytes");
Do(Sink 300 "rlp_encode_word");
Do(Sink 300 "rlp_header_len");
Do(Sink 300 "rlp_list_header_len");
Do(Sink 300 "rlp_encode_list_header");
Do(Sink 300 "compute_contract_address");
Do(Sink 300 "compute_create2_contract_address");
Do(Sink 300 "compute_jumpdests");
Do(Sink 300 "stack_pop");
Do(Sink 300 "pc_add");
Do(Sink 300 "copy_from_buffer");
Do(Sink 300 "jset");
Do(Sink 300 "set_account");
Do(Sink 300 "htab_item");
Do(Sink 300 "htab_del");
Do(Sink 300 "jdel");
Do(Sink 300 "destroy_storage");
Do(Sink 300 "destroy_account");
Do(Sink 300 "modify_state_commit");
Do(Sink 300 "set_code");
Do(Sink 300 "create_finish");
Do(Sink 300 "min");
Do(Sink 300 "credit_state_gas_refund");
Do(Sink 300 "decode_single");
Do(Sink 300 "decode_witness_to_mpt");
Do(Sink 300 "u256_to_digits");
Do(Sink 300 "digits_len");
Do(Sink 300 "digits_to_u256");
Do(Sink 300 "div64by32");
Do(Sink 300 "nlz32");
Do(Sink 300 "divmnu");
Do(Sink 300 "digits_divmod");
Do(Sink 300 "st_be32");
Do(Sink 300 "st_be64");
Do(Sink 300 "u256_to_be32");
Do(Sink 300 "lst_push");
Do(Sink 300 "log_append");
Do(Sink 300 "emit_transfer_log");
Do(Sink 300 "extend_memory_cost2");
Do(Sink 300 "state_restore");
Do(Sink 300 "refill_frame_state_gas");
Do(Sink 300 "frame_halt");
Do(Sink 300 "htab_truncate");
Do(Sink 300 "rollback_child_access");
Do(Sink 300 "incorporate_child_on_error");
Do(Sink 300 "set_retdata");
Do(Sink 300 "stack_push");
Do(Sink 300 "htab_union_into");
Do(Sink 300 "incorporate_child_on_success");
Do(Sink 300 "frame_mem_release");
Do(Sink 300 "frame_exception");
Do(Sink 300 "frame_mem_mark");
Do(Sink 300 "lst_new_scratch");
Do(Sink 300 "htab_new_scratch");
Do(Sink 300 "htab_count");
Do(Sink 300 "frame_new");
Do(Sink 300 "frame_open");
Do(Sink 300 "u256_lt");
Do(Sink 300 "u256_sub");
Do(Sink 300 "u256_add");
Do(Sink 300 "move_ether");
Do(Sink 300 "is_zero_bytes");
Do(Sink 300 "precompile_index");
Do(Sink 300 "state_snapshot");
Do(Sink 300 "mark_account_created");
Do(Sink 300 "increment_nonce");
Do(Sink 300 "warm_address");
Do(Sink 300 "is_account_alive");
Do(Sink 300 "stor_lookup");
Do(Sink 300 "ws_storage_trie");
Do(Sink 300 "ws_get_storage");
Do(Sink 300 "get_storage");
Do(Sink 300 "get_storage_original");
Do(Sink 300 "get_transient_storage");
Do(Sink 300 "htab_new");
Do(Sink 300 "is_valid_jumpdest");
Do(Sink 300 "is_warm_storage_key");
Do(Sink 300 "iso_horner_fp");
Do(Sink 300 "iso_horner_fp2");
Do(Sink 300 "iso_map_g1");
Do(Sink 300 "iso_map_g2");
Do(Sink 300 "swu_sqrt_division_fp2");
Do(Sink 300 "swu_g2");
Do(Sink 300 "map_fp2_to_g2");
Do(Sink 300 "swu_sqrt_division_fp");
Do(Sink 300 "swu_g1");
Do(Sink 300 "map_fp_to_g1");
Do(Sink 300 "max");
Do(Sink 300 "node_new_branch");
Do(Sink 300 "node_new_ext");
Do(Sink 300 "node_new_hashed");
Do(Sink 300 "node_new_leaf");
Do(Sink 300 "op_add");
Do(Sink 300 "u256_add_carry");
Do(Sink 300 "udivmod");
Do(Sink 300 "u256_divmod");
Do(Sink 300 "u256_mod");
Do(Sink 300 "u256_addmod");
Do(Sink 300 "op_addmod");
Do(Sink 300 "op_address");
Do(Sink 300 "op_and");
Do(Sink 300 "to_address_masked");
Do(Sink 300 "warm_after_charge");
Do(Sink 300 "op_balance");
Do(Sink 300 "op_basefee");
Do(Sink 300 "op_blobbasefee");
Do(Sink 300 "op_blobhash");
Do(Sink 300 "track_ancestor_access");
Do(Sink 300 "op_blockhash");
Do(Sink 300 "u256_limb");
Do(Sink 300 "u256_byte");
Do(Sink 300 "stack_push_word");
Do(Sink 300 "op_byte");
Do(Sink 300 "op_calldatacopy");
Do(Sink 300 "op_calldataload");
Do(Sink 300 "op_calldatasize");
Do(Sink 300 "op_caller");
Do(Sink 300 "op_callvalue");
Do(Sink 300 "op_chainid");
Do(Sink 300 "u256_bit_length");
Do(Sink 300 "op_clz");
Do(Sink 300 "op_codecopy");
Do(Sink 300 "op_codesize");
Do(Sink 300 "op_coinbase");
Do(Sink 300 "require_not_static");
Do(Sink 300 "op_stop");
Do(Sink 300 "u256_mul");
Do(Sink 300 "op_mul");
Do(Sink 300 "op_sub");
Do(Sink 300 "u256_div");
Do(Sink 300 "op_div");
Do(Sink 300 "u256_neg");
Do(Sink 300 "u256_abs");
Do(Sink 300 "u256_sdiv");
Do(Sink 300 "op_sdiv");
Do(Sink 300 "op_mod");
Do(Sink 300 "u256_smod");
Do(Sink 300 "op_smod");
Do(Sink 300 "u256_mul_full");
Do(Sink 300 "u256_mulmod");
Do(Sink 300 "op_mulmod");
Do(Sink 300 "u256_byte_length");
Do(Sink 300 "u256_bit");
Do(Sink 300 "u256_exp");
Do(Sink 300 "op_exp");
Do(Sink 300 "u256_shl");
Do(Sink 300 "u256_or");
Do(Sink 300 "u256_not");
Do(Sink 300 "u256_and");
Do(Sink 300 "u256_signextend");
Do(Sink 300 "op_signextend");
Do(Sink 300 "stack_push_bool");
Do(Sink 300 "op_lt");
Do(Sink 300 "u256_gt");
Do(Sink 300 "op_gt");
Do(Sink 300 "u256_slt");
Do(Sink 300 "op_slt");
Do(Sink 300 "u256_sgt");
Do(Sink 300 "op_sgt");
Do(Sink 300 "u256_eq");
Do(Sink 300 "op_eq");
Do(Sink 300 "op_iszero");
Do(Sink 300 "op_or");
Do(Sink 300 "op_xor");
Do(Sink 300 "op_not");
Do(Sink 300 "op_shl");
Do(Sink 300 "u256_shr");
Do(Sink 300 "op_shr");
Do(Sink 300 "u256_sar");
Do(Sink 300 "op_sar");
Do(Sink 300 "op_keccak");
Do(Sink 300 "op_origin");
Do(Sink 300 "op_gasprice");
Do(Sink 300 "op_extcodesize");
Do(Sink 300 "op_extcodecopy");
Do(Sink 300 "op_returndatasize");
Do(Sink 300 "op_returndatacopy");
Do(Sink 300 "op_extcodehash");
Do(Sink 300 "op_timestamp");
Do(Sink 300 "op_number");
Do(Sink 300 "op_prevrandao");
Do(Sink 300 "op_gaslimit");
Do(Sink 300 "op_selfbalance");
Do(Sink 300 "op_slotnum");
Do(Sink 300 "op_pop");
Do(Sink 300 "op_mload");
Do(Sink 300 "op_mstore");
Do(Sink 300 "op_mstore8");
Do(Sink 300 "warm_storage_key");
Do(Sink 300 "op_sload");
Do(Sink 300 "set_storage");
Do(Sink 300 "op_sstore");
Do(Sink 300 "op_jump");
Do(Sink 300 "op_jumpi");
Do(Sink 300 "op_pc");
Do(Sink 300 "op_msize");
Do(Sink 300 "op_gas");
Do(Sink 300 "op_jumpdest");
Do(Sink 300 "op_tload");
Do(Sink 300 "set_transient_storage");
Do(Sink 300 "op_tstore");
Do(Sink 300 "op_mcopy");
Do(Sink 300 "op_push");
Do(Sink 300 "op_dup");
Do(Sink 300 "stack_swap_positions");
Do(Sink 300 "op_swap");
Do(Sink 300 "op_log");
Do(Sink 300 "op_dupn");
Do(Sink 300 "op_swapn");
Do(Sink 300 "op_exchange");
Do(Sink 300 "op_return");
Do(Sink 300 "op_revert");
Do(Sink 300 "op_selfdestruct");
Do(Sink 300 "rmd_f");
Do(Sink 300 "rmd_k");
Do(Sink 300 "rmd_kp");
Do(Sink 300 "st_le32");
Do(Sink 300 "st_le64");
Do(Sink 300 "u256_fits_word");
Do(Sink 300 "u256_from_word")].

Definition fixed:state2:=List.fold_left(Ykbk trial_text)fix_plan(quick_low,sharp_rows).
Definition fixed_rows:list row:=Eval vm_compute in snd fixed.
Lemma fixed_rows_eq:snd fixed=fixed_rows.
Proof. vm_cast_no_check(eq_refl fixed_rows). Qed.
Lemma fixed_good F:good F fixed.
Proof. unfold fixed;apply Ykbm;[exact(trial_text_ok F)|split;[exact(quick_low_env F)|exact(YYo F)]]. Qed.
Local Opaque fixed fixed_rows sharp_rows known Ydo all_loops YlDT.
Lemma fixed_rows_ok F:List.Forall(row_fine F)fixed_rows.
Proof. rewrite<-fixed_rows_eq;destruct(fixed_good F)as[_ G];exact G. Qed.
Definition op_rows(P:list(mlstring*N)):rows_fun:=let x:=fst fixed in least(known(Ydo P)sharp_rows)(known x fixed_rows).
Definition op_loops:=let x:=fst fixed in YlDT(all_loops trial_text x fixed_rows 40).
Section Hold.
Context {F:Type} (root:prog 64) (start:state 64 F).
Lemma op_rows_hold P:List.Forall(YbV root start)P ->holds root start(op_rows P).
Proof.
intro G;exact(least_holds root start _ _(Ylj root start P G) (fine_rows root start _(known_ok F _ _(proj1(fixed_good F)) (fixed_rows_ok F)))).
Qed.
Lemma op_loops_hold:YJ2 root start op_loops.
Proof.
exact(Ykbb root start _(YlDU F _(all_loops_ok F trial_text 40 _ _(trial_text_ok F) (proj1(fixed_good F)) (fixed_rows_ok F)))).
Qed.
End Hold.
End Qdbc.

Module Qdbd.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import Qa1 QU QT QbS QtP Qc9 Qat QQ QN Qc2 QcV Qmk Qyo QxH QbW Qmg Qk2 QBO Qdl Qnn Qc7 QaE.
Import extra.
Import SourceSemantics.
Import QO9 QMG QNr QBr QOZ Qp1 QeX QpD Qgq QNY QfG QoW QpB QN9.
Import list.
Import Qei QtC Qe5 Qgq QsO QDg QkJ QzQ Qt3 Qqb Qob QOq Qyz QmV QQY Qi6 Qvl Qja QEM QRQ QdY QY QnM QtR Qof Qod Qn0 Qom QGz Qc9 QsD QeS Qdo QaS Qft QJ Qaa Qg1 Qat QbK Qav QaP Qiw Qa4 QbJ Qgh Qvx QAQ Qae Qaw Qh6 QvA QyJ Qah Qgk Qqe Qcq Qcv Qcs QbN Qax QfO.
Import Classical.
Import Qfp Qvx Qae QbJ QXP QWD.
Import List.
Import words alignment.
Import panSem panProps.
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QvA QaP QYq QbS QhI QmH QkL QyJ QcV Qqt Qit QZ8 QXu Qpw QZ9 Qdl QbW QQ Qyf QmM Qgk Qfp QLC QJ Qaa Qcv Qcs QbN Qax QbK Qah QaS.
Import alist.
Import Qpb.

Import QAG Qtl.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG QjJ QjC Qis QyL QG1 QaE Qat Qqo QN QT QQ QJ Qaj Qei Qzl QsL Qob QIA QHq QGq Qb0 Qw8 Qmx QFi QHr Quc QhA QjQ QGA QsB QG0 Qod QmV Qbi Qbe QaL Qw9 QGl QG5 QHc QaX QnU QtR Qwc Qsj Qgq QcT QHw QcV QBB Qvv QHe Qcy Qof QGm Qba Qom Qi6 QGy Qam QjN Qn0 Qqf Qja Qav Qqs Qij QeM QeO Qlh Qo8 Qoq Qfm QJm QiJ QsD QLi Qa4 QsH QjS QeA Qc9 Qc7 Qaa.

Import QLp QNb QEA QMl QB5 QyV QJ Qaa QL5 QMr QJ0 QNz QNj QMR Qfm QkJ QFB QMZ QNn Qld QNX QL7 Qrp Qq1 QuZ QkL QaX QbS Qc2 QOp Qpb QtV QxZ.

Import Qbc QzH QT Qaw Qay QN QQ Qdt Qak QaG QaK Qbf Qat QaE QhP QaZ QaH Qa6 Qqn QeV QEG QEL Qx0 Qc0 QhY Qbm QeX QmG Qc7 QaJ Qwj QcK QbL.

Import QsZ QU QaD Qb4 Qx4 Qa0 QDK Q2E QEK Q2M Q2l QFC QFH QBZ QCP Q3C Q3v Q1U QWu Q3D Q3E.



Import QdbG QSn QST QdbH Qc4 Qgk QhI QQp QmM Qfp Qdh QQW QWi QY5 Qyj QeM QeO QDj QdW7 QCH QEi QTW Qdal Qdam QAG QdbI Qyn Qhl Qk8 QY QwT Qj6 Qda Quj QCt QgA QjB Qcx QLS Qix QL0 QEX QHh Qm0 Qzj QcA QcZ QZ Qap QbY QaF QcO QaY QbB QbP Qcm Qqi Qd4 QkR QoM QMk Qpj QiP QwB QKE Qq9 Qji Qac QY2 QZu QyG QZj QZi QZv QZw QY3 Qbz QAY QL6 QmO Qa2 Qjv Qma Qad Qae.
Import Basic.
Import Qc2 Qau QjN Qam Qqs Qqf Qmx Qi6 Qja QuO QnM QhV Qo8 Qoq QGj QE1 QGZ QBx QCT QH1 QFx Qju Qxv Quc QcV QhA Qvv Q0a.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import QnY Qki Qne QJj QA9 Qi4 QlT Qdg QT QCC QBR Qkn QU QmC Qym QaJ Qep QiN Qbe Qx9 Qak Qaj QaO QH5 QCm QCp QaU Qpd QQ Qeg QUO QUZ QYZ QY0 QXj QYz QPC QUI QUP QPX QY1 QYK QWC QUQ Qw1 QJR QLB QiR Qab QjZ Qcu Qe4 QEz QjM Qi5 Qff Qln QTD QUY QUH Qm8 Qjj QPW QBK QTa QxV QVh QlB QOR.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import Qnh.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG QIS QMQ Qe7 QeC QfA QkN Qb5 QuT QvQ QjC QeA Qkx QjS Qai QjJ Qer Qew QdK Qik QdD QwL Qis Qcy QBQ Qxl Qwo QuP Qil Qjk QJl QjT QCV QAi QwO Qru Qvr Qt4 Qk0 QUN QaM Qny QIc QlU Qaa QN QWB QPI QSS QTI QWt Q0p QWL QvD QWS QCN QEe Qaz QNW Qga Qgn QjQ QaL QbS Qat QaE Qqo QJ Qbm Qgw QaD Qb4 QaX Qc4 QnH Qcf QWV QWU Qa4 QDf QZt Qlh Qij QeM QeO Qfm QiJ QE6 QSZ QXc QJu QTw Qcz QxX Qr7 QUg QJt QAk Qcn Qde Qav QEm Qi8 Qh7 Qba QXY Qh9 QYk QUR QXk QZW QSw Qrp Qq1 Qao QSv QXa QdW Qbg QCY Qxf QdP QhT Qbq Qgk Qfp Qld QZk Q1u QDK QxZ QuZ QCa QB6 QCO.




Import QCa QB6 QCO Qyj QsZ QBZ QCP QUS QYA Q3Y Q2D Q2L QH0 Qik Qam Q1N QEK Qld Q6p QFC Q54 QFH QCH QEi QDj Q4f Q6q Q6C Q55 QXQ Q56 QNI QY4 Qdal QdbU Qdam QdbG QdbX Q3e QdbY QdbZ QdbH Q4s QdbV.

Import QdbI Qdba QdbG QdbV Q5b QF6 QxY QwV Qpw Qyc QxR QA6 Qzh.

Import Q6T.
Import Base.
Import QbW Qat QN QT QU QQ QbS QcV QhI QkL QK9 QNi Qpw Qyf QmM QxR Qyc QwV QtV QxY Qc2 QZ3 QmH QxB QAp QAP.
Import Lia List.

Import Qit Qp1 QhI QmH Qzh QnU QbS QbW QkJ Qul QtG QfG Qei Qa1 QK8 Qjm QPz QsO QxA QRf QAp QxB QAP QKP Q4t QF6 QYl Qtl Qxn Qdbc.

Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
 
Section Tags.
Definition no_calls(f:funname):bool:=false.
Definition trap_calls(f:funname):bool:=YgZ f(strlit "trap_with").
Definition grow_calls(f:funname):bool:=YgZ f(strlit "alloc")||YgZ f(strlit "memcpy").
Lemma body_at f(vs:list(panSem.v 64))b ls sh p:option_map(fun d=>fst(snd d)) (FLOOKUP Yi f)=Some p ->lookup_code Yi f vs=Some(b,(ls,sh)) ->b=p.
Proof. intros D L;unfold lookup_code in L;destruct(FLOOKUP Yi f)as[[ps[q rt]]|];[|discriminate D];injection D as<-;destruct(andb _ _)in L;[injection L as<- _ _;reflexivity|discriminate L]. Qed.
Lemma trap_with_code:option_map(fun d=>fst(snd d)) (FLOOKUP Yi(strlit "trap_with"))=Some(Yh guestFn_trap_with).
Proof. vm_compute;reflexivity. Qed.
Lemma alloc_code:option_map(fun d=>fst(snd d)) (FLOOKUP Yi(strlit "alloc"))=Some(Yh guestFn_alloc).
Proof. vm_compute;reflexivity. Qed.
Lemma memcpy_code:option_map(fun d=>fst(snd d)) (FLOOKUP Yi(strlit "memcpy"))=Some(Yh guestFn_memcpy).
Proof. vm_compute;reflexivity. Qed.
Lemma trap_free {F}:@QaAV.YRF evm_tag F(Yh guestFn_trap_with).
Proof. refine(@QaAV.YL5 evm_tag no_calls _ F _ _);[intros G f vs b ls rt A;discriminate A|vm_compute;reflexivity]. Qed.
Lemma trap_calls_free:forall {F} f(vs:list(panSem.v 64))b ls rt,trap_calls f=true ->lookup_code Yi f vs=Some(b,(ls,rt)) ->@QaAV.YRF evm_tag F b.
Proof. intros F f vs b ls rt A L;unfold trap_calls in A;destruct(YeO f(strlit "trap_with"))as[->|];[|discriminate A];rewrite(body_at _ _ _ _ _ _ trap_with_code L);exact trap_free. Qed.
Lemma grow_calls_free:forall {F} f(vs:list(panSem.v 64))b ls rt,grow_calls f=true ->lookup_code Yi f vs=Some(b,(ls,rt)) ->@QaAV.YRF evm_tag F b.
Proof.
intros F f vs b ls rt A L;unfold grow_calls in A;apply orb_true_iff in A as[A|A].
- destruct(YeO f(strlit "alloc"))as[->|];[|discriminate A];rewrite(body_at _ _ _ _ _ _ alloc_code L).
refine(@QaAV.YL5 evm_tag trap_calls(@trap_calls_free)F _ _);vm_compute;reflexivity.
- destruct(YeO f(strlit "memcpy"))as[->|];[|discriminate A];rewrite(body_at _ _ _ _ _ _ memcpy_code L).
refine(@QaAV.YL5 evm_tag trap_calls(@trap_calls_free)F _ _);vm_compute;reflexivity.
Qed.
Lemma grow_tag {F}:@QaAV.YRF evm_tag F(Yh guestFn_htab_grow).
Proof. refine(@QaAV.YL5 evm_tag grow_calls(@grow_calls_free)F _ _);vm_compute;reflexivity. Qed.
End Tags.
Lemma odd_nodes(c:word 64):32<=w2n(word_mul(word_add(word_mul c(n2w 2)) (n2w 1)) (n2w 32)).
Proof.
unfold word_mul,word_add;rewrite !w2n_n2w;change(dimword 64)with 18446744073709551616;
change(2 mod 18446744073709551616)with 2;change(1 mod 18446744073709551616)with 1;change(32 mod 18446744073709551616)with 32.
set(a:=w2n c);assert(Q:exists q r,(a*2)mod 18446744073709551616=2*q/\r=q)by
(exists(((a*2)mod 18446744073709551616)/2),(((a*2)mod 18446744073709551616)/2);split;[|reflexivity];lia).
destruct Q as(q&_& -> &_);lia.
Qed.
Lemma alloc_entry:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)).
Proof. vm_compute;reflexivity. Qed.
Section Even.
Context {F:Type}.
Implicit Types s t u z:state 64 F.
Definition even s:=exists c,FLOOKUP(locals s) (strlit "ncap")=Some(ValWord(word_mul c(n2w 2))).
Definition eats(I:state 64 F ->Prop)p d:=forall s t r,I s ->mapped s ->has_heap s ->evaluate(p,s)=(r,t) ->settles r=true ->room t+d<=room s/\has_heap t.
Lemma eats_dec I J key sh e q d:eats J q d ->(forall s v,I s ->eval s e=Some v ->J(set_var key v s)) ->eats I(Dec key sh e q)d.
Proof.
intros Q K s t r Is M H E S;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:Ev;[|injection E as<- <-;discriminate S].
destruct(bool_decide _);[|injection E as<- <-;discriminate S].
destruct(evaluate(q,_))as[o z]eqn:B;injection E as<- <-;exact(Q(set_var key v s)z o(K s v Is Ev)M H B S).
Qed.
Definition still(p:prog 64):bool:=match p with panLang.Store _ _|panLang.Call(Some(None,None))_ _=>true|_=>false end.
Lemma still_locals p s t:still p=true ->evaluate(p,s)=(None,t) ->locals t=locals s.
Proof.
intros O E;destruct p;try discriminate O;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
- repeat match type of E with context[match ?x with _=>_ end]=>destruct x end;try discriminate E;injection E as<-;reflexivity.
- destruct o as[[[k|] [h|]]|];try discriminate O.
repeat match type of E with context[match ?x with _=>_ end]=>destruct x end;try discriminate E;injection E as<-;reflexivity.
Qed.
Lemma eats_seq p q b:still p=true ->Qfp.floor_ok p=true ->eats even q b ->eats even(Seq p q)b.
Proof.
intros O Fl Q s t r Is M H E S;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[z|]u]eqn:L.
- injection E as<- <-;assert(St:straight p=true)by(destruct p;try discriminate O;[reflexivity|destruct o as[[? [|]]|];try discriminate O;try reflexivity;destruct o;discriminate O]);
pose proof(YlDa p s u _ St L S)as X;discriminate X.
- destruct(YhK p s u None Fl M H L eq_refl)as(X&Y).
assert(Iu:even u)by(destruct Is as(c&C);exists c;rewrite(still_locals p s u O L);exact C).
destruct(Q u t r Iu(YQ _ _ _ _ L M)Y E S)as(X2&Y2);split;[lia|exact Y2].
Qed.
Lemma eats_alloc key sh e q a b:key<>strlit "ncap" ->(forall s w,even s ->eval s e=Some(ValWord w) ->a<=w2n w) ->
eats even q b ->eats even(DecCall key sh(strlit "alloc") [e]q) (a+b).
Proof.
intros Kn P Q s t r Is M H E S;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection E as<- <-;discriminate S].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection E as<- <-;discriminate S].
cbn[extra.OPT_MMAP]in Args;destruct(eval s e)as[v|]eqn:Ev;[|discriminate Args];injection Args as<-.
rewrite(proj1 M)in L;unfold lookup_code in L;rewrite alloc_entry in L;destruct(andb _ _)eqn:Cc in L;[|discriminate L].
apply andb_true_iff in Cc as[_ Sh];apply bool_decide_spec in Sh;inversion Sh as[|? ? ? ? Hs _];subst.
destruct v as[[w]| |];try discriminate Hs.
injection L as Lb Ll Lr.
destruct(clock s=?0)eqn:Z;[injection E as<- <-;discriminate S|];rewrite ?fix_clock_evaluate in E.
destruct(evaluate(body,_))as[o z]eqn:B;destruct o as[[]|];try(injection E as<- <-;discriminate S).
destruct(andb _ _);[|injection E as<- <-;discriminate S].
rewrite<-Lb,<-Ll in B.
match type of B with evaluate(_,?en)=_=>destruct(YlDd en z w _(M:mapped en)H ltac:(unfold Ya;cbn;reflexivity)B)as(X&Y);change(room en)with(room s)in X end.
pose proof(P s w Is Ev)as Aw.
match type of E with context[evaluate(q,?en)]=>destruct(evaluate(q,en))as[o y]eqn:Qe;injection E as<- <-;
assert(Ie:even en)by(destruct Is as(c&C);exists c;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact C]);
destruct(Q en y o Ie(YQ _ _ _ _ B(M:mapped(set_locals _(dec_clock s))))Y Qe S)as(X2&Y2);change(room en)with(room z)in X2 end.
split;[lazymatch goal with|-room ?w0+_<=_=>change(room w0)with(room y)end;lia|exact Y2].
Qed.
Lemma eats_floor I p:Qfp.floor_ok p=true ->eats I p 0.
Proof. intros Ok s t r _ M H E S;destruct(YhK p s t r Ok M H E(YZ8 r S));split;[lia|assumption]. Qed.
Lemma grow_eats:eats(fun _=>True) (Yh guestFn_htab_grow)32.
Proof.
refine(eats_dec _(fun _=>True)_ _ _ _ _ _(fun _ _ _ _=>I)).
refine(eats_dec _ even _ _ _ _ _ _ _).
2:{ intros s v _ Ev;cbn in Ev;destruct(FLOOKUP(locals s) (strlit "nodecap"))as[[[c]| |]|];cbn in Ev;try discriminate Ev.
injection Ev as<-;exists c;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[reflexivity|congruence]. }
refine(eats_dec _ even _ _ _ _ _ _ _).
2:{ intros s v(c&C)_;exists c;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[discriminate|exact C]. }
change 32 with(0+(32+0)).
apply eats_alloc;[discriminate|intros;lia|].
apply eats_seq;[reflexivity|vm_compute;reflexivity|].
apply eats_seq;[reflexivity|vm_compute;reflexivity|].
apply eats_alloc;[discriminate| |apply eats_floor;vm_compute;reflexivity].
intros s w(c&C)Ev;cbn[eval]in Ev.
replace w with(word_mul(word_add(word_mul c(n2w 2)) (n2w 1)) (n2w 32));[apply odd_nodes|].
cbn in Ev;rewrite C in Ev;cbn in Ev;injection Ev as<-;rewrite ?WORD_ADD_0;reflexivity.
Qed.
Definition grow_flat:N:=Eval vm_compute in match YaX Yuj(strlit "htab_grow")with Some n=>n|None=>0 end.
Print grow_flat.
Lemma grow_work:@Ycm F YI(Yh guestFn_htab_grow)grow_flat.
Proof. refine(Ykdl Yuj "htab_grow" _ _ YOv _ _);vm_compute;reflexivity. Qed.
Theorem grow_alive root(start:state 64 F):YdF lean_rate root start(strlit "htab_grow",([top],0)).
Proof.
intros ps body sh D s vs _ M H _ _ _ r t k E Nt W A.
assert(Eb:body=Yh guestFn_htab_grow)by(vm_compute in D;injection D as _<- _;vm_compute;reflexivity);subst body.
assert(S:settles r=true).
{ destruct r as[[]|];try reflexivity;try discriminate A.
cbn[alive]in A;destruct(YeO m evm_tag)as[->|];[|discriminate A].
destruct(grow_tag s t _(proj1 M)E). }
destruct(grow_eats s t r I M H E S)as(X&Y);pose proof(grow_work s r t k M E Nt W)as B.
split;[|exact Y].
assert(L:grow_flat<=lean_rate*32)by(vm_compute;discriminate);cbn[fst snd];nia.
Qed.
End Even.
End Qdbd.

Module Qdbe.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QvA QaP QYq QbS QhI QmH QkL QyJ QcV Qqt Qit QZ8 QXu Qpw QZ9 Qdl QbW QQ Qyf QmM Qgk Qfp QLC QJ Qaa Qcv Qcs QbN Qax QbK Qah QaS.
Import alist.
Import Qpb.

Import QAG Qtl.

Import QdUv QdUw.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
 
Lemma YlKA {F} (s:state 64 F)y o x:x<>y ->FLOOKUP(res_var(locals s) (y,o))x=FLOOKUP(locals s)x.
Proof. intro D;destruct o;cbn[res_var];[rewrite FLOOKUP_UPDATE|rewrite finite_map.DOMSUB_FLOOKUP_THM];destruct(decide _);first[congruence|reflexivity]. Qed.
Lemma YlKB {F} (s:state 64 F)y v:FLOOKUP(locals(set_kvar Local y v s))y=Some v.
Proof. change(set_kvar Local y v s)with(set_var y v s);cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. Qed.
Lemma YlKC {F} (s:state 64 F)y v x:x<>y ->FLOOKUP(locals(set_kvar Local y v s))x=FLOOKUP(locals s)x.
Proof. intro D;change(set_kvar Local y v s)with(set_var y v s);cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. Qed.
Lemma YlKD c n k:k=n ->YlAr c k(addc c n).
Proof. intros ->;apply YlAt. Qed.
Section Sound.
Variable G:mlstring ->spec.
Variable J:list zenv.
Variable B:N.
Context {F:Type}.
Implicit Types s t u:state 64 F.
Hypothesis Gs:forall f,@spec_ok F f(G f).
Lemma YlKE s f(vs:list(panSem.v 64))body ls rt r t k:mapped s ->lookup_code(code s)f vs=Some(body,(ls,rt)) ->evaluate(body,set_locals ls(dec_clock s))=(r,t) ->r<>Some TimeOut ->
source_work YI body(set_locals ls(dec_clock s))=Some k ->
(exists ps,FLOOKUP Yi f=Some(ps,(body,rt))) /\(forall n,fst(G f)=Some n ->k<=n) /\(forall z v,snd(G f)=Some z ->r=Some(panSem.Return v) ->zeroish v ->k<=z).
Proof.
intros M L E Nt W;rewrite(proj1 M)in L;unfold lookup_code in L.
destruct(FLOOKUP Yi f)as[[ps[b sh]]|]eqn:D;[|discriminate L];destruct(andb _ _)eqn:Cc;[|discriminate L];injection L as<- <- <-.
apply andb_true_iff in Cc as[_ Sh];apply bool_decide_spec in Sh.
split;[exists ps;reflexivity|].
refine(Gs f ps b sh D vs(set_locals _(dec_clock s))r t k M eq_refl _ E Nt W).
clear -Sh;induction Sh;constructor;assumption.
Qed.
Section Loop.
Variable q:prog 64.
Variable e:exp 64.
Variable W:zenv ->cost ->option(list(zenv*cost)).
Hypothesis Ws:forall l c out s r t k,W l c=Some out ->mapped s ->holds l s ->evaluate(q,s)=(r,t) ->r<>Some TimeOut ->source_work YI q s=Some k ->concl B c out r t k.
Hypothesis St:stable J W e=true.
Lemma YlKF s r t k:evaluate(While e q,s)=(r,t) ->r<>Some TimeOut ->source_work YI(While e q)s=Some k ->
(exists v,eval s e=Some v/\forall w,v<>ValWord w) \/eval s e=None \/exists w,eval s e=Some(ValWord w) /\
((w=n2w 0/\r=None/\t=s/\k=YI(While e q)) \/
(w<>n2w 0/\clock s<>0/\exists o u j,evaluate(q,dec_clock s)=(o,u) /\source_work YI q(dec_clock s)=Some j/\o<>Some TimeOut/\
((Yli o=true/\exists h,evaluate(While e q,u)=(r,t) /\source_work YI(While e q)u=Some h/\k=YI(While e q)+(j+h) /\clock u<clock s) \/
(Yli o=false/\(o=Some panSem.Break \/r=o) /\t=u/\k=YI(While e q)+j)))).
Proof.
intros E Nt Wk;rewrite Ybb in Wk;cbn[work_layer]in Wk;unfold Yao in Wk.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:Ev;[|right;left;reflexivity].
destruct v as[[w]| |];[|left;eexists;split;[reflexivity|intros w X;discriminate X]..].
right;right;exists w;split;[reflexivity|].
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb andb]in*.
- left;apply bool_decide_spec in Z;injection Wk as<-;injection E as<- <-;split;[exact Z|split;[reflexivity|split;[reflexivity|lia]]].
- right;split;[intro X;pose proof(proj2(bool_decide_spec(w=n2w 0))X);congruence|].
destruct(N.eqb_spec(clock s)0)as[C0|C0];cbn[negb]in*;[injection E as<- _;contradiction|split;[exact C0|]].
rewrite ?fix_clock_evaluate in E;destruct(evaluate(q,dec_clock s))as[o u]eqn:Q.
rewrite<-?Ybb in Wk.
destruct(YaN YI q(dec_clock s))as[j Jq];rewrite Jq in Wk.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
exists o,u,j;split;[reflexivity|split;[exact Jq|split;[exact Good|]]].
assert(Ck:clock u<clock s)by(pose proof(evaluate_clock _ _ _ _ Q)as Lk;cbn in Lk;lia).
destruct o as[[]|];cbn[Yli]in*;
first[left;split;[reflexivity|];destruct(YaN YI(While e q)u)as[h Hh];
exists h;split;[exact E|split;[exact Hh|split;[|exact Ck]]];
change(source_work YI(While e q)u)with(source_work YI(While e q)u)in Wk;rewrite Hh in Wk;injection Wk as<-;lia
|right;split;[reflexivity|];injection E as<- <-;split;[first[left;reflexivity|right;reflexivity]|split;[reflexivity|injection Wk as<-;lia]]].
Qed.
Lemma steady n:forall s r t,clock s<n ->mapped s ->(exists j,List.In j J/\holds j s) ->evaluate(While e q,s)=(r,t) ->r<>Some TimeOut ->
concl B None(jexits J e)r t 0.
Proof.
induction n as[|n IH]using N.peano_ind;[intros;lia|];intros s r t Ck M(j&Ij&H)E Nt.
destruct(YaN YI(While e q)s)as[k Wk].
pose proof(proj1(List.forallb_forall _ _)St j Ij)as Sj;cbv beta in Sj.
destruct(YlKF s r t k E Nt Wk)as[(v&Ev&Nw)|[Ev|(w&Ev& [(-> & -> & -> &_)|(Nz&C0&o&u&h&Q&Wq&No&Rest)])]].
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Ev in E;destruct v as[[w]| |];[destruct(Nw w eq_refl)|injection E as<- <-;exact I..].
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Ev in E;injection E as<- <-;exact I.
- cbn[concl];exists(rf e false j,None);split;[|split;[exact(rf_ok j s e _ H Ev)|exact I]].
unfold jexits;apply List.in_map_iff;exists j;split;[reflexivity|apply List.filter_In;split;[exact Ij|]].
destruct(gk e j)as[[]|]eqn:Gk;try reflexivity;pose proof(gk_ok j s e _ _ H Ev Gk)as X;vm_compute in X;discriminate X.
- pose proof(rf_ok j s e w H Ev)as Hr;assert(Bw:negb(bool_decide(w=n2w 0))=true)by(destruct(bool_decide(w=n2w 0))eqn:X;[apply bool_decide_spec in X;contradiction|reflexivity]).
rewrite Bw in Hr;assert(Hd:holds(rf e true j) (dec_clock s))by(exact(YlAo _ s(dec_clock s)eq_refl Hr)).
assert(Ps:exists ps,W(rf e true j)None=Some ps/\List.forallb(fun b=>inJ J(fst b))ps=true).
{ destruct(gk e j)as[[]|]eqn:Gk;[|pose proof(gk_ok j s e _ _ H Ev Gk);congruence|];(destruct(W(rf e true j)None)as[ps|];[exists ps;split;[reflexivity|exact Sj]|discriminate Sj]). }
destruct Ps as(ps&Wp&In0).
pose proof(Ws _ _ _(dec_clock s)o u h Wp M Hd Q No Wq)as C.
destruct Rest as[(Rp&h2&E2&_&_&Ck2)|(Rp&Ro& -> &_)].
+destruct o as[[]|];try discriminate Rp;cbn[concl]in C;[destruct C|].
destruct C as(a&Ia&Ha&_).
refine(IH u r t ltac:(lia) (YQ _ _ _ _ Q(M:mapped(dec_clock s))) (inJ_ok J _ _ Ha(proj1(List.forallb_forall _ _)In0 a Ia))E2 Nt).
+destruct o as[[]|];try discriminate Rp;cbn[concl]in C;try(destruct C;fail);(destruct Ro as[X|X];[discriminate X|]);subst r;cbn[concl];try exact I.
intro Z;destruct(C Z)as(x&X&_);discriminate X.
Qed.
Lemma YlKG n:forall l c out s r t k,unroll J W e(YI(While e q))n l c=Some out ->mapped s ->holds l s ->evaluate(While e q,s)=(r,t) ->r<>Some TimeOut ->
source_work YI(While e q)s=Some k ->concl B c out r t k.
Proof.
induction n as[|n IH];intros l c out s r t k U M H E Nt Wk;[discriminate U|cbn[unroll]in U].
destruct(YlKF s r t k E Nt Wk)as[(v&Ev&Nw)|[Ev|(w&Ev& [(-> & -> & -> & ->)|(Nz&C0&o&u&h&Q&Wq&No&Rest)])]].
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Ev in E;destruct v as[[w]| |];[destruct(Nw w eq_refl)|injection E as<- <-;exact I..].
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Ev in E;injection E as<- <-;exact I.
- cbn[concl];exists(rf e false l,addc c(YI(While e q)));split;[|split;[exact(rf_ok l s e _ H Ev)|apply YlAt]].
destruct(gk e l)as[[]|]eqn:Gk.
+pose proof(gk_ok l s e _ _ H Ev Gk)as X;vm_compute in X;discriminate X.
+injection U as<-;left;reflexivity.
+destruct(W _ _)as[ps|];[|discriminate U];destruct(every _ ps)as[xs|];[|discriminate U];injection U as<-;left;reflexivity.
- pose proof(rf_ok l s e w H Ev)as Hr;assert(Bw:negb(bool_decide(w=n2w 0))=true)by(destruct(bool_decide(w=n2w 0))eqn:X;[apply bool_decide_spec in X;contradiction|reflexivity]).
rewrite Bw in Hr;assert(Hd:holds(rf e true l) (dec_clock s))by(exact(YlAo _ s(dec_clock s)eq_refl Hr)).
assert(Ps:exists ps xs,W(rf e true l) (addc c(YI(While e q)))=Some ps/\every(fun b=>if inJ J(fst b)then Some(jexits J e)else unroll J W e(YI(While e q))n(fst b) (snd b))ps=Some xs/\forall a,List.In a xs ->List.In a out).
{ destruct(gk e l)as[[]|]eqn:Gk;[|pose proof(gk_ok l s e _ _ H Ev Gk);congruence|];(destruct(W _ _)as[ps|];[|discriminate U];destruct(every _ ps)as[xs|]eqn:Ex;[|discriminate U];injection U as<-;exists ps,xs;split;[reflexivity|split;[exact Ex|intros a Ia;first[exact Ia|right;exact Ia]]]). }
destruct Ps as(ps&xs&Wp&Ex&Sub).
pose proof(Ws _ _ _(dec_clock s)o u h Wp M Hd Q No Wq)as C.
destruct Rest as[(Rp&h2&E2&W2& -> &Ck2)|(Rp&Ro& -> & ->)].
+apply YlAv.
destruct o as[[]|];try discriminate Rp;cbn[concl]in C;[destruct C|].
destruct C as(a&Ia&Ha&La);destruct(YlAy _ _ _ Ex a Ia)as(oo&Go&Sb).
pose proof(YQ _ _ _ _ Q(M:mapped(dec_clock s)))as Mu.
refine(YlAx B _ oo out r t _(fun b Ib=>Sub b(Sb b Ib))_).
refine(YlAw B _(snd a)h h2 oo r t La _).
destruct(inJ J(fst a))eqn:Ij.
*injection Go as<-;pose proof(steady(clock u+1)u r t ltac:(lia)Mu(inJ_ok J _ _ Ha Ij)E2 Nt)as Sd.
destruct r as[[]|];cbn[concl]in Sd|-*;try exact Sd.
-- intro Z;destruct(Sd Z)as(x&X&_);discriminate X.
-- destruct Sd as(b&Ib&Hb&_);exists b;split;[exact Ib|split;[exact Hb|]].
unfold jexits in Ib;apply List.in_map_iff in Ib as(j& <- &_);exact I.
*exact(IH _ _ _ u r t h2 Go Mu Ha E2 Nt W2).
+apply YlAv;destruct o as[[]|];try discriminate Rp;cbn[concl]in C;try(destruct C;fail);(destruct Ro as[X|X];[discriminate X|]);subst r;cbn[concl];try exact I.
exact C.
Qed.
End Loop.
Theorem zw_ok fuel:forall p l c out s r t k,zw G J B fuel l c p=Some out ->mapped s ->holds l s ->evaluate(p,s)=(r,t) ->r<>Some TimeOut ->source_work YI p s=Some k ->
concl B c out r t k.
Proof.
induction fuel as[|fuel IH];intros p l c out s r t k Q M H E Nt Wk;[discriminate Q|cbn[zw]in Q].
destruct p as[|y sh e p|vk y e|y op es|d e|d e|d e|p1 p2|e p1 p2|e p| | |kind f args|y sh f args p|f e1 e2 e3 e4|y e|e|op vk y e|op d e| |n1 n2];try discriminate Q.
- injection Q as<-;rewrite Ybb in Wk;cbn[work_layer]in Wk;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as<- <-;injection Wk as<-.
exists(l,addc c(YI panLang.Skip));split;[left;reflexivity|split;[exact H|apply YlKD;first[reflexivity|apply N.add_0_r]]].
- destruct(zw _ _ _ _ _ _ p)as[ps|]eqn:Qp;[|discriminate Q];cbn[option_map]in Q;injection Q as<-.
rewrite Ybb in Wk;cbn[work_layer]in Wk;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:Ev;[|injection E as<- <-;exact I].
destruct(bool_decide _)eqn:Bs;[|injection E as<- <-;exact I].
rewrite<-?Ybb in Wk.
change(set_locals(locals s|+ (y,v))s)with(set_var y v s)in*.
destruct(evaluate(p,set_var y v s))as[o z]eqn:Bd;injection E as<- <-.
destruct(YaN YI p(set_var y v s))as[j Jq];rewrite Jq in Wk;injection Wk as<-.
apply YlAv.
assert(H2:holds(killx y l) (set_var y v s)).
{ apply(YlAn l s);[exact H|intros x Dx;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence]. }
assert(H3:holds(match ef l e with Some f=>((y,None),f)::killx y l|None=>killx y l end) (set_var y v s)).
{ destruct(ef l e)as[f|]eqn:Fe;[|exact H2];apply holds_cons;[exact H2|intros u U;cbn[kexp eval set_var set_locals locals]in U;rewrite FLOOKUP_UPDATE in U;destruct(decide _);[|congruence];injection U as<-;exact(ef_ok l s e f v H Fe Ev)]. }
pose proof(IH p _ _ _(set_var y v s)o z j Qp M H3 Bd Nt Jq)as C.
destruct o as[[]|];cbn[concl]in C|-*;try exact C.
destruct C as(a&Ia&Ha&La);exists(killx y(fst a),snd a);split;[apply List.in_map_iff;exists a;split;[reflexivity|exact Ia]|split;[|exact La]].
apply(YlAn(fst a)z);[exact Ha|intros x Dx;exact(YlKA _ y _ x Dx)].
- destruct vk;injection Q as<-;rewrite Ybb in Wk;cbn[work_layer]in Wk;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;
(destruct(eval s e)as[v|]eqn:Ev;[|injection E as<- <-;exact I]);(destruct(is_valid_value _ _ _ _);[|injection E as<- <-;exact I]);injection E as<- <-;injection Wk as<-;
(eexists;split;[left;reflexivity|split;[|apply YlKD;first[reflexivity|apply N.add_0_r]]]);cbn[fst].
+assert(H2:holds(killx y l) (set_kvar Local y v s)).
{ apply(YlAn l s);[exact H|intros x Dx;exact(YlKC s y v x Dx)]. }
destruct(ef l e)as[f|]eqn:Fe;[|exact H2];apply holds_cons;[exact H2|intros u U;change(FLOOKUP(locals(set_kvar Local y v s))y=Some u)in U;rewrite YlKB in U;injection U as<-;exact(ef_ok l s e f v H Fe Ev)].
+apply(YlAo _ s);[reflexivity|exact H].
- injection Q as<-;rewrite Ybb in Wk;cbn[work_layer]in Wk;injection Wk as<-.
assert(R:r=None \/r=Some panSem.Error).
{ clear -E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x end;injection E as<- _;auto. }
destruct R as[->| ->];[|exact I].
destruct(YlAq l s t d e M H E)as(_&Hs);eexists;split;[left;reflexivity|split;[exact Hs|apply YlKD;first[reflexivity|apply N.add_0_r]]].
- destruct(zw _ _ _ _ _ _ p1)as[ps|]eqn:Q1;[|discriminate Q].
rewrite Ybb in Wk;cbn[work_layer]in Wk;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,s))as[o u]eqn:L1;rewrite<-?Ybb in Wk;destruct(YaN YI p1 s)as[j Jq];rewrite Jq in Wk.
assert(No:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
pose proof(IH p1 _ _ _ s o u j Q1 M H L1 No Jq)as C.
destruct o as[o|].
+injection E as<- <-;injection Wk as Kk;assert(Xk:YI(Seq p1 p2)+(j)=k)by exact Kk;rewrite<-Xk;clear Xk Kk;apply YlAv;destruct o;cbn[concl]in C|-*;try exact C;destruct C.
+destruct(YaN YI p2 u)as[h Hw];rewrite Hw in Wk;injection Wk as Kk;assert(Xk:YI(Seq p1 p2)+(j+h)=k)by exact Kk;rewrite<-Xk;clear Xk Kk;apply YlAv.
destruct C as(a&Ia&Ha&La);destruct(YlAy _ _ _ Q a Ia)as(oo&Go&Sb).
refine(YlAx B _ oo out r t _ Sb(YlAw B _(snd a)j h oo r t La _)).
exact(IH p2 _ _ _ u r t h Go(YQ _ _ _ _ L1 M)Ha E Nt Hw).
- rewrite Ybb in Wk;cbn[work_layer]in Wk;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[[[w]| |]|]eqn:Ev;try solve[injection E as<- <-;exact I].
rewrite<-?Ybb in Wk.
pose proof(rf_ok l s e w H Ev)as Hr;pose proof(gk_ok l s e w)as Gk.
destruct(bool_decide(w=n2w 0));cbn[negb]in*.
+destruct(YaN YI p2 s)as[j Jq];rewrite Jq in Wk;injection Wk as<-;apply YlAv.
destruct(gk e l)as[[]|];[pose proof(Gk true H Ev eq_refl)as X;discriminate X|exact(IH p2 _ _ _ s r t j Q M Hr E Nt Jq)|].
destruct(zw _ _ _ _ _ _ p1)as[x|];[|discriminate Q];destruct(zw _ _ _ _ _ _ p2)as[z|]eqn:Q2;[|discriminate Q];injection Q as<-.
exact(YlAx B _ z _ r t j(fun a Ia=>List.in_or_app _ _ _(or_intror Ia)) (IH p2 _ _ _ s r t j Q2 M Hr E Nt Jq)).
+destruct(YaN YI p1 s)as[j Jq];rewrite Jq in Wk;injection Wk as<-;apply YlAv.
destruct(gk e l)as[[]|];[exact(IH p1 _ _ _ s r t j Q M Hr E Nt Jq)|pose proof(Gk false H Ev eq_refl)as X;discriminate X|].
destruct(zw _ _ _ _ _ _ p1)as[x|]eqn:Q1;[|discriminate Q];destruct(zw _ _ _ _ _ _ p2)as[z|];[|discriminate Q];injection Q as<-.
exact(YlAx B _ x _ r t j(fun a Ia=>List.in_or_app _ _ _(or_introl Ia)) (IH p1 _ _ _ s r t j Q1 M Hr E Nt Jq)).
- destruct(stable _ _ _)eqn:Sb;[|discriminate Q].
exact(YlKG p e(fun l0 c0=>zw G J B fuel l0 c0 p) (fun l0 c0 out0 s0 r0 t0 k0 Q0=>IH p l0 c0 out0 s0 r0 t0 k0 Q0)Sb 5%nat l c out s r t k Q M H E Nt Wk).
- assert(Kd:exists tgt,kind=Some tgt)by(destruct kind;[eauto|discriminate Q]);destruct Kd as([dst hd] & ->).
rewrite Ybb in Wk;cbn[work_layer]in Wk;unfold Yih in Wk;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection E as<- <-;exact I].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection E as<- <-;exact I].
destruct(clock s=?0)eqn:Z;[injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:Bd.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaN YI body(set_locals ls(dec_clock s)))as[j Jq];rewrite Jq in Wk.
destruct(YlKE s f vs body ls rt o z j M L Bd Good Jq)as((ps&D) &Fl&Ze).
pose proof(YQ _ _ _ _ Bd(M:mapped(set_locals ls(dec_clock s))))as Mz.
destruct o as[res|];[destruct res as[| | | |v|eid exn|ev]|];cbn beta iota in Wk,E;
try solve[injection E as<- <-;exact I].
+assert(Wk':k=YI(panLang.Call(Some(dst,hd))f args)+j)by(destruct hd as[[? [? ?]]|];injection Wk as<-;lia);subst k;clear Wk.
destruct(negb _)eqn:Rt in E;[injection E as<- <-;exact I|].
apply negb_false_iff in Rt;apply bool_decide_spec in Rt.
destruct dst as[[[]key]|].
*destruct(is_valid_value _ _ _ _)in E;injection E as<- <-;[|exact I].
rewrite D in Q.
assert(P:concl B(addc c(YI(panLang.Call(Some(Some(Local,key),hd))f args))) (posts(G f)rt key l(addc c(YI(panLang.Call(Some(Some(Local,key),hd))f args))))None(set_kvar Local key v(set_locals(locals s)z))j).
{ cbn[concl];refine(YlAz G f rt key l _ s _ v j H Rt _ _ Fl(fun z0 Q0 Z0=>Ze z0 v Q0 eq_refl Z0)).
- intros x Dx;exact(YlKC(set_locals(locals s)z)key v x Dx).
- exact(YlKB(set_locals(locals s)z)key v). }
apply YlAv;destruct hd as[[tag[err hh]]|].
-- destruct(zw _ _ _ _ _ _ hh)as[xs|];[|discriminate Q];injection Q as<-;exact(YlAx B _ _ _ None _ j(fun a Ia=>List.in_or_app _ _ _(or_introl Ia))P).
-- injection Q as<-;exact P.
*discriminate Q.
*destruct hd as[|];[discriminate Q|];injection Q as<-;injection E as<- <-;apply YlAv;eexists;split;[left;reflexivity|split;[apply(YlAo _ s);[reflexivity|exact H]|]];cbn[snd].
destruct c as[x|];[|exact I];destruct(fst(G f))as[n|]eqn:Fn;[|exact I];cbn;eexists;split;[reflexivity|specialize(Fl n eq_refl);lia].
+destruct hd as[[tag[err hh]]|];[|injection E as<- <-;exact I].
destruct dst as[[[|]key]|];[|discriminate Q|discriminate Q];rewrite D in Q.
destruct(zw _ _ _ _ _ _ hh)as[xs|]eqn:Qh;[|discriminate Q];injection Q as<-.
destruct(bool_decide(eid=tag))eqn:Tg;[|injection E as<- <-;exact I].
destruct(FLOOKUP(eshapes s)eid)as[shape|]eqn:Sh;[|injection E as<- <-;exact I].
destruct(_&&_)%bool eqn:Hv in E;rewrite Hv in Wk;[|injection E as<- <-;exact I].
rewrite<-?Ybb in Wk.
lazymatch type of E with evaluate(_,?entry)=_=>set(en:=entry)in*end.
destruct(YaN YI hh en)as[h Hw];
change(source_work YI hh en)with(source_work YI hh en)in Wk;rewrite Hw in Wk;injection Wk as<-;apply YlAv.
refine(YlAx B _ xs _ r t _(fun a Ia=>List.in_or_app _ _ _(or_intror Ia))_).
refine(YlAw B _(addo(addc c(YI(panLang.Call(Some(Some(Local,key),Some(tag,(err,hh))))f args))) (fst(G f)))j h xs r t _ _).
*destruct c as[x|];[|exact I];destruct(fst(G f))as[n|]eqn:Fn;[|exact I];cbn;eexists;split;[reflexivity|specialize(Fl n eq_refl);lia].
*refine(IH hh _ _ _ en r t h Qh Mz _ E Nt Hw).
apply(YlAn l s);[exact H|intros x Dx;unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence].
- destruct(every _ _)as[ps|]eqn:Ex;[|discriminate Q];injection Q as<-.
rewrite Ybb in Wk;cbn[work_layer]in Wk;unfold Yih in Wk;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection E as<- <-;exact I].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection E as<- <-;exact I].
destruct(clock s=?0)eqn:Z;[injection E as<- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:Bd.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaN YI body(set_locals ls(dec_clock s)))as[j Jq];rewrite Jq in Wk.
destruct(YlKE s f vs body ls rt o z j M L Bd Good Jq)as(_&Fl&Ze).
pose proof(YQ _ _ _ _ Bd(M:mapped(set_locals ls(dec_clock s))))as Mz.
destruct o as[res|];[destruct res as[| | | |v|eid exn|ev]|];cbn beta iota in Wk,E;
try solve[injection E as<- <-;exact I].
destruct(andb _ _)eqn:Sh;[|injection E as<- <-;exact I].
apply Bool.andb_true_iff in Sh as[S1 _];apply bool_decide_spec in S1.
lazymatch type of Wk with context[source_work _ p ?entry]=>set(en:=entry)in*end.
destruct(YaN YI p en)as[h Hw];rewrite Hw in Wk;injection Wk as<-;apply YlAv.
destruct(evaluate(p,en))as[o2 yy]eqn:Qe;injection E as<- <-.
assert(P:exists a,List.In a(posts(G f)sh y l(addc c(YI(DecCall y sh f args p)))) /\holds(fst a)en/\YlAr(addc c(YI(DecCall y sh f args p)))j(snd a)).
{ refine(YlAz G f sh y l _ s en v j H S1 _ _ Fl(fun z0 Q0 Z0=>Ze z0 v Q0 eq_refl Z0)).
- intros x Dx;unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct P as(a&Ia&Ha&La);destruct(YlAy _ _ _ Ex a Ia)as(oo&Go&Sb).
pose proof(YlAw B _(snd a)j h oo o2 yy La(IH p _ _ _ en o2 yy h Go Mz Ha Qe Nt Hw))as C.
destruct o2 as[[]|];cbn[concl]in C|-*;try exact C.
destruct C as(b&Ib&Hb&Lb);exists(killx y(fst b),snd b);split;[apply List.in_map_iff;exists b;split;[reflexivity|exact(Sb b Ib)]|split;[|exact Lb]].
apply(YlAn(fst b)yy);[exact Hb|intros x Dx;exact(YlKA _ y _ x Dx)].
- injection Q as<-;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x end;injection E as<- _;exact I.
- destruct(orb _ _)eqn:Ok;[|discriminate Q];injection Q as<-;rewrite Ybb in Wk;cbn[work_layer]in Wk;injection Wk as<-;try rewrite N.add_0_r.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e)as[v|]eqn:Ev;[|injection E as<- <-;exact I].
destruct(_<=? _)in E;injection E as<- <-;[|exact I];cbn[concl];intro Z;apply orb_true_iff in Ok as[Ok|Ok];[destruct(rnz_ok l s e v H Ok Ev Z)|].
destruct c as[x|];[|discriminate Ok];cbn in Ok;apply N.leb_le in Ok;exists x;split;[reflexivity|exact Ok].
Qed.
End Sound.
End Qdbe.

Module Qdbf.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG QjJ QjC Qis QyL QG1 QaE Qat Qqo QN QT QQ QJ Qaj Qei Qzl QsL Qob QIA QHq QGq Qb0 Qw8 Qmx QFi QHr Quc QhA QjQ QGA QsB QG0 Qod QmV Qbi Qbe QaL Qw9 QGl QG5 QHc QaX QnU QtR Qwc Qsj Qgq QcT QHw QcV QBB Qvv QHe Qcy Qof QGm Qba Qom Qi6 QGy Qam QjN Qn0 Qqf Qja Qav Qqs Qij QeM QeO Qlh Qo8 Qoq Qfm QJm QiJ QsD QLi Qa4 QsH QjS QeA Qc9 Qc7 Qaa.

Open Scope N_scope.
Import QLp Qgk QNb QEA QMl QB5 QyV QJ Qaa QL5 QMr QJ0 QNz QNj QMR Qfm QkJ QFB QMZ QNn Qld QNX QL7 Qrp Qq1 QuZ QkL QaX QbS Qc2 QOp Qpb QtV QxZ QhI QQp QmM Qfp Qdh.
Import words.
Import QQW QWi QY5 Qyj QeM QeO QDj QdW7 QCH QEi QTW QdVh.
Local Opaque evaluate Yi guestAst evaluate_decls Yl9 Ydo walk.
Lemma pre_entry {F} root(start:state 64 F)n:
Yb7 lean_rate root start run_body n ->
YdY lean_rate root start(YhX n).
Proof.
intros P ps body sh D s vs R M H _ _ _.
assert(E:body=run_body)by exact(f_equal body_of(eq_trans(eq_sym D)QK9.run_decl)). subst body.
exact(P s R M H).
Qed.
End Qdbf.

Module Qdbg.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG QjJ QjC Qis QyL QG1 QaE Qat Qqo QN QT QQ QJ Qaj Qei Qzl QsL Qob QIA QHq QGq Qb0 Qw8 Qmx QFi QHr Quc QhA QjQ QGA QsB QG0 Qod QmV Qbi Qbe QaL Qw9 QGl QG5 QHc QaX QnU QtR Qwc Qsj Qgq QcT QHw QcV QBB Qvv QHe Qcy Qof QGm Qba Qom Qi6 QGy Qam QjN Qn0 Qqf Qja Qav Qqs Qij QeM QeO Qlh Qo8 Qoq Qfm QJm QiJ QsD QLi Qa4 QsH QjS QeA Qc9 Qc7 Qaa.

Import QLp Qgk QNb QEA QMl QB5 QyV QJ Qaa QL5 QMr QJ0 QNz QNj QMR Qfm QkJ QFB QMZ QNn Qld QNX QL7 Qrp Qq1 QuZ QkL QaX QbS Qc2 QOp Qpb QtV QxZ Qfp QsZ.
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
Import Qbc QzH QT Qaw QU QZ Qay Qap QaD QN QQ Qdt Qak QaG QaK Qbf Qat QaE QhP QaZ QaH QY Qa6 Qqn QeV QEG QEL Qx0 Qc0 QhY Qbm QeX QmG Qc7 QaJ Qwj QcK Qdh Qac QbL Qb4 Qx4 Qa0.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG QjJ QjC Qis QyL QG1 QaE Qat Qqo QN QT QQ QJ Qaj Qei Qzl QsL Qob QIA QHq QGq Qb0 Qw8 Qmx QFi QHr Quc QhA QjQ QGA QsB QG0 Qod QmV Qbi Qbe QaL Qw9 QGl QG5 QHc QaX QnU QtR Qwc Qsj Qgq QcT QHw QcV QBB Qvv QHe Qcy Qof QGm Qba Qom Qi6 QGy Qam QjN Qn0 Qqf Qja Qav Qqs Qij QeM QeO Qlh Qo8 Qoq Qfm QJm QiJ QsD QLi Qa4 QsH QjS QeA Qc9 Qc7 Qaa.

Import QLp Qgk QNb QEA QMl QB5 QyV QJ Qaa QL5 QMr QJ0 QNz QNj QMR Qfm QkJ QFB QMZ QNn Qld QNX QL7 Qrp Qq1 QuZ QkL QaX QbS Qc2 QOp Qpb QtV QxZ Qfp QsZ QQp QU QaD Qb4 Qdh Qx4 Qa0 QDK Q2E QmM QEK Q2M Q2l QQW QFC QFH QTW QBZ QCP Q3C Q3v QCH Q1U QWu Q3D Q3E QdVh.
Open Scope N_scope.
Local Opaque walk known Ydo Yg4.
Lemma hot_rate_lift {F} root(start:state 64 F)p n:
floor_ok p=true ->Yb7 witness_rate root start p n ->
Yb7 lean_rate root start p n.
Proof.
intros B Pay u Site Mu H r t j Run Nt W.
destruct(Pay u Site Mu H _ _ _ Run Nt W)as(L&G).
split;[|exact G].
assert(Le:witness_rate<=lean_rate)by(vm_compute;discriminate).
unfold owed in*;destruct(resumes r)eqn:R;[|nia].
pose proof(proj1(YhK p u t r B Mu H Run R));nia.
Qed.
Lemma hot_valid {F} root(start:state 64 F):
Yeh witness_rate root start(Qld.Ycq hot_layers) ->
List.Forall(YdY lean_rate root start)hot_rows.
Proof.
intros Env;constructor;[|constructor;[|constructor]].
- intros ps body sh D s vs Site M H _ _ _.
change(FLOOKUP Yi(strlit "op_sstore")=Some(ps,(body,sh)))in D.
pose proof(Env _ _ _ _ _ D(proj1 hot_prices_checked))as P.
assert(B:floor_ok body=true)by(vm_compute in D;injection D as _<- _;vm_compute;reflexivity).
exact(hot_rate_lift root start body _ B P s Site M H).
- intros ps body sh D s vs Site M H _ _ _.
change(FLOOKUP Yi(strlit "op_sload")=Some(ps,(body,sh)))in D.
pose proof(Env _ _ _ _ _ D(proj2 hot_prices_checked))as P.
assert(B:floor_ok body=true)by(vm_compute in D;injection D as _<- _;vm_compute;reflexivity).
exact(hot_rate_lift root start body _ B P s Site M H).
Qed.

Import Qdbf QWi QDj.
Definition split_rows price m:=YiW lean_rate(known m sharp_rows)Yg4 200 YUn(hot_rows++YlC2 lean_rate m[YhX price]).
Lemma split_cost {F} root(start:state 64 F)m R n:
(forall f args out,known m sharp_rows f args=Some out ->YDb root start f args out) ->
List.Forall(YdY lean_rate root start)R ->
YFs lean_rate m R split_all=Some n ->
Yb7 lean_rate root start(Yh guestFn_op_dispatch)n.
Proof.
intros A B C s Site M H r t k Run Nt W.
destruct(Yl7h s(strlit "op")split_all eq_refl)as(a&Ia&Kn).
destruct(YNA(YTr lean_rate m R)split_all n a C Ia)as(j&Q&Le).
unfold YTr in Q.
destruct(walk_ok lean_rate _ Yg4 R root start A
(YmB root start)B 200%nat _ _ _ s Q Site M H Kn r t k Run Nt W)as(Pay&Out).
split;[lia|exact Out].
Qed.
Definition dispatch_quote price:=let m:=Ydo YoL in YFs lean_rate m(split_rows price m)split_all.

 
Definition done_flat:N:=Eval vm_compute in match dispatch_quote pre_new with Some n=>n|None=>0 end.
Definition done_select:N:=Eval vm_compute in match paid_quote(YaX(Ydo YoL)) [(dispatch_name,done_flat)]YfU with Some n=>n|None=>0 end.
Print done_select.
Lemma done_checked:dispatch_quote pre_new=Some done_flat.
Proof. vm_compute;reflexivity. Qed.
Lemma done_select_ok:paid_quote(YaX(Ydo YoL)) [(dispatch_name,done_flat)]YfU=Some done_select.
Proof. vm_compute;reflexivity. Qed.
Theorem marked_dispatch {F} root(start:state 64 F)gs price q:
YdY lean_rate root start(YhX price) ->
(let m:=Ydo gs in YFs lean_rate m(split_rows price m)split_all=Some q) ->
List.Forall(YbV root start)gs ->
Yeh witness_rate root start(Qld.Ycq hot_layers) ->
Yb7 lean_rate root start(Yh guestFn_op_dispatch)q.
Proof.

intros Pre Check G E.
refine(split_cost root start _ _ _(Ylj _ _ _ G)_ Check).
unfold split_rows;apply Ysb;[exact(Ylj _ _ _ G)|apply YmB|].
apply List.Forall_app;split;[exact(hot_valid _ _ E)|].
unfold YlC2;apply Ysb;[exact(Ylj _ _ _ G)|apply YmB|constructor;[exact Pre|constructor]].
Qed.
Definition exit_rows m:=YiW lean_rate(known m sharp_rows)Yg4 200 Y44[].
Definition exit_cost m:=walk lean_rate(known m sharp_rows)Yg4(exit_rows m)200[]Ybv.

Definition lower_given:=List.app restore_given[(strlit "destroy_storage",Yn7)].
Lemma revert_exit_checked:YfN(exit_cost(Ydo lower_given))revert_exit_flat=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque normal_quote_using Ydo YaX Ybv walk known Yg4.
Lemma revert_exit_paid {F} root(start:state 64 F):
List.Forall(YbV root start)lower_given ->
Yb7 lean_rate root start Ybv revert_exit_flat.
Proof.
intros G s At M H.
refine(walk_ok lean_rate _ Yg4 _ root start(Ylj _ _ _ G)
(YmB root start)_ 200%nat _[]_ s(Ygh _ _ revert_exit_checked)At M H _).
- unfold exit_rows;apply Ysb;[exact(Ylj _ _ _ G)|apply YmB|constructor].
- intros x a v A;discriminate A.
Qed.

Import QdW7.
Definition done_exit:=2+(1+(28+revert_exit_flat)).
Definition finished_rounds price:=covered_starts(fun _ _ s0 k=>forall s t,
reached QG.entry_call(set_clock k s0)YV s ->
evaluate(YV,s)=(None,t) ->mapped s ->has_heap s ->Yfx lean_rate s YV price).
Theorem finished_dear:Yw3 YV(Yh guestFn_destroy_storage)Yn7 ->YsJ Yie ->finished_rounds done_exit.
Proof.
intros Sm Given;refine(YbZ _ _ _(YaA _ _(YaA _ _(YaA _ _ Given done_pairs_hold) (YaA _ _ Sm scratch_inside_rounds)) (YaA _ _ hot_environment(YaA _ _ Yl7D undo_inside_rounds)))).
intros input ctxt s0 k(((G&Pair) &Site&Union) &E&Logs&Undo)s t At Run M H.
specialize(G s At).
assert(Gm:List.Forall(YbV YV s)YoL).
{ constructor;[refine(Yg2 _ _ "destroy_storage" _ _ _(Site s At));vm_compute;reflexivity|exact(List.Forall_inv_tail G)]. }
assert(B:Yeh witness_rate YV s(Qld.Ycq hot_layers)).
{ intros f ps body rt n D Q;exact(YlA _ _ _ _ _ _ _ At(E f ps body rt n D Q)). }
assert(P:Yeh lean_rate YV s(Qld.Ycq[(dispatch_name,done_flat)])).
{ apply YHV.
- intros f ps body rt n D Q;discriminate Q.
- intros ps body rt D;rewrite Y2K in D;injection D as _<- _;exact(marked_dispatch _ _ YoL pre_new done_flat(Qdbf.pre_entry _ _ _(run_precompile_paid _ _ G(Pair s t At Run)))done_checked Gm B). }

pose proof(YLV _ _ _ Gm)as Env.
assert(GU:List.Forall(YbV YV s)scratch_given).
{ apply List.Forall_app;split;[exact G|constructor;[|constructor]].
refine(Yg2 _ _ "htab_union_into" _ _ _(Union s At));vm_compute;reflexivity. }
assert(G2:List.Forall(YbV YV s)new_given).
{ constructor;[|exact G].
refine(Yg2 _ _ "incorporate_child_on_success" YXC scratch_merge_flat _(scratch_merge_reached _ _ GU(Logs s At))).
vm_compute;reflexivity. }
assert(G3:List.Forall(YbV YV s)restore_given).
{ apply List.Forall_app;split;[exact G2|constructor;[|constructor]].
refine(Yg2 _ _ "state_restore" _ _ _(Undo s At));vm_compute;reflexivity. }
assert(G4:List.Forall(YbV YV s)lower_given).
{ apply List.Forall_app;split;[exact G3|constructor;[exact(List.Forall_inv Gm)|constructor]]. }
assert(Sq:reached YV s(Seq YfU Ybv) (Ya5 s)).
{ refine(reached_child _ _ _ _ _ _(reached_root _ _) (QJ.dec_run(strlit "done")One(panLang.Const(n2w 0)) (Seq YfU Ybv)s(ValWord(n2w 0))eq_refl eq_refl)). }
refine(dec_at lean_rate s(strlit "done")One(panLang.Const(n2w 0)) (ValWord(n2w 0)) (Seq YfU Ybv) (1+(28+revert_exit_flat))eq_refl _).
refine(Yl6o _ s done_select revert_exit_flat _(proj1 M)M H _(N.le_refl _)_ _).
- vm_compute;discriminate.
- exact(paid_quote_ok _ _ _ _ _ _ _ Env P done_select_ok _(reached_child _ _ _ _ _ _ Sq(seq_left_run _ _ _))M H).
- intros u L Hu.
exact(revert_exit_paid _ _ G4 u(reached_child _ _ _ _ _ _ Sq(seq_right_run _ _ _ _ L)) (YQ _ _ _ _ L(M:mapped(Ya5 s)))Hu).
Qed.
End Qdbg.

Module Qdbh.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG QjJ QjC Qis QyL QG1 QaE Qat Qqo QN QT QQ QJ Qaj Qei Qzl QsL Qob QIA QHq QGq Qb0 Qw8 Qmx QFi QHr Quc QhA QjQ QGA QsB QG0 Qod QmV Qbi Qbe QaL Qw9 QGl QG5 QHc QaX QnU QtR Qwc Qsj Qgq QcT QHw QcV QBB Qvv QHe Qcy Qof QGm Qba Qom Qi6 QGy Qam QjN Qn0 Qqf Qja Qav Qqs Qij QeM QeO Qlh Qo8 Qoq Qfm QJm QiJ QsD QLi Qa4 QsH QjS QeA Qc9 Qc7 Qaa.

Import QLp Qgk QNb QEA QMl QB5 QyV QJ Qaa QL5 QMr QJ0 QNz QNj QMR Qfm QkJ QFB QMZ QNn Qld QNX QL7 Qrp Qq1 QuZ QkL QaX QbS Qc2 QOp Qpb QtV QxZ Qfp QsZ.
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
Import Qbc QzH QT Qaw QU QZ Qay Qap QaD QN QQ Qdt Qak QaG QaK Qbf Qat QaE QhP QaZ QaH QY Qa6 Qqn QeV QEG QEL Qx0 Qc0 QhY Qbm QeX QmG Qc7 QaJ Qwj QcK Qdh Qac QbL Qb4 Qx4 Qa0.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG QjJ QjC Qis QyL QG1 QaE Qat Qqo QN QT QQ QJ Qaj Qei Qzl QsL Qob QIA QHq QGq Qb0 Qw8 Qmx QFi QHr Quc QhA QjQ QGA QsB QG0 Qod QmV Qbi Qbe QaL Qw9 QGl QG5 QHc QaX QnU QtR Qwc Qsj Qgq QcT QHw QcV QBB Qvv QHe Qcy Qof QGm Qba Qom Qi6 QGy Qam QjN Qn0 Qqf Qja Qav Qqs Qij QeM QeO Qlh Qo8 Qoq Qfm QJm QiJ QsD QLi Qa4 QsH QjS QeA Qc9 Qc7 Qaa.

Import QLp Qgk QNb QEA QMl QB5 QyV QJ Qaa QL5 QMr QJ0 QNz QNj QMR Qfm QkJ QFB QMZ QNn Qld QNX QL7 Qrp Qq1 QuZ QkL QaX QbS Qc2 QOp Qpb QtV QxZ Qfp QsZ QQp QU QaD Qb4 Qdh Qx4 Qa0 QDK Q2E QmM QEK Q2M Q2l QQW QFC QFH QTW QBZ QCP Q3C Q3v QCH Q1U QWu Q3D Q3E QdVh.
Open Scope N_scope.
Local Opaque walk known Ydo Yg4.
Lemma hot_rate_lift {F} root(start:state 64 F)p n:
floor_ok p=true ->Yb7 witness_rate root start p n ->
Yb7 lean_rate root start p n.
Proof.
intros B Pay u Site Mu H r t j Run Nt W.
destruct(Pay u Site Mu H _ _ _ Run Nt W)as(L&G).
split;[|exact G].
assert(Le:witness_rate<=lean_rate)by(vm_compute;discriminate).
unfold owed in*;destruct(resumes r)eqn:R;[|nia].
pose proof(proj1(YhK p u t r B Mu H Run R));nia.
Qed.
Lemma hot_valid {F} root(start:state 64 F):
Yeh witness_rate root start(Qld.Ycq hot_layers) ->
List.Forall(YdY lean_rate root start)hot_rows.
Proof.
intros Env;constructor;[|constructor;[|constructor]].
- intros ps body sh D s vs Site M H _ _ _.
change(FLOOKUP Yi(strlit "op_sstore")=Some(ps,(body,sh)))in D.
pose proof(Env _ _ _ _ _ D(proj1 hot_prices_checked))as P.
assert(B:floor_ok body=true)by(vm_compute in D;injection D as _<- _;vm_compute;reflexivity).
exact(hot_rate_lift root start body _ B P s Site M H).
- intros ps body sh D s vs Site M H _ _ _.
change(FLOOKUP Yi(strlit "op_sload")=Some(ps,(body,sh)))in D.
pose proof(Env _ _ _ _ _ D(proj2 hot_prices_checked))as P.
assert(B:floor_ok body=true)by(vm_compute in D;injection D as _<- _;vm_compute;reflexivity).
exact(hot_rate_lift root start body _ B P s Site M H).
Qed.

Import Qdbf QWi QDj Qdbg QSn QST.
Definition restore_given:=List.app QSn.new_given[(strlit "state_restore",YLU)].
Definition lower_given:=List.app restore_given[(strlit "destroy_storage",Yn7)].
Definition revert_exit_flat:N:=Eval vm_compute in match exit_cost(Ydo lower_given)with Some n=>n|None=>0 end.
Print revert_exit_flat.
Lemma revert_exit_checked:YfN(exit_cost(Ydo lower_given))revert_exit_flat=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque normal_quote_using Ydo YaX Ybv walk known Yg4.
Lemma revert_exit_paid {F} root(start:state 64 F):
List.Forall(YbV root start)lower_given ->
Yb7 lean_rate root start Ybv revert_exit_flat.
Proof.
intros G s At M H.
refine(walk_ok lean_rate _ Yg4 _ root start(Ylj _ _ _ G)
(YmB root start)_ 200%nat _[]_ s(Ygh _ _ revert_exit_checked)At M H _).
- unfold exit_rows;apply Ysb;[exact(Ylj _ _ _ G)|apply YmB|constructor].
- intros x a v A;discriminate A.
Qed.

Import QdW7.
Definition done_exit:=2+(1+(N.max(done_select+5) (28+revert_exit_flat))).
Definition finished_rounds price:=covered_starts(fun _ _ s0 k=>forall s t,
reached QG.entry_call(set_clock k s0)YV s ->
evaluate(YV,s)=(None,t) ->mapped s ->has_heap s ->Yfx lean_rate s YV price).
Theorem finished_dear:Yw3 YV(Yh guestFn_destroy_storage)Yn7 ->YsJ Yie ->finished_rounds done_exit.
Proof.
intros Sm Given;refine(YbZ _ _ _(YaA _ _(YaA _ _(YaA _ _ Given done_pairs_hold) (YaA _ _ Sm scratch_inside_rounds)) (YaA _ _ hot_environment(YaA _ _ Yl7D undo_inside_rounds)))).
intros input ctxt s0 k(((G&Pair) &Site&Union) &E&Logs&Undo)s t At Run M H.
specialize(G s At).
assert(Gm:List.Forall(YbV YV s)YoL).
{ constructor;[refine(Yg2 _ _ "destroy_storage" _ _ _(Site s At));vm_compute;reflexivity|exact(List.Forall_inv_tail G)]. }
assert(B:Yeh witness_rate YV s(Qld.Ycq hot_layers)).
{ intros f ps body rt n D Q;exact(YlA _ _ _ _ _ _ _ At(E f ps body rt n D Q)). }
assert(P:Yeh lean_rate YV s(Qld.Ycq[(dispatch_name,done_flat)])).
{ apply YHV.
- intros f ps body rt n D Q;discriminate Q.
- intros ps body rt D;rewrite Y2K in D;injection D as _<- _;exact(marked_dispatch _ _ YoL pre_new done_flat(Qdbf.pre_entry _ _ _(run_precompile_paid _ _ G(Pair s t At Run)))done_checked Gm B). }

pose proof(YLV _ _ _ Gm)as Env.
assert(GU:List.Forall(YbV YV s)scratch_given).
{ apply List.Forall_app;split;[exact G|constructor;[|constructor]].
refine(Yg2 _ _ "htab_union_into" _ _ _(Union s At));vm_compute;reflexivity. }
assert(G2:List.Forall(YbV YV s)new_given).
{ constructor;[|exact G].
refine(Yg2 _ _ "incorporate_child_on_success" YXC scratch_merge_flat _(scratch_merge_reached _ _ GU(Logs s At))).
vm_compute;reflexivity. }
assert(G3:List.Forall(YbV YV s)restore_given).
{ apply List.Forall_app;split;[exact G2|constructor;[|constructor]].
refine(Yg2 _ _ "state_restore" _ _ _(Undo s At));vm_compute;reflexivity. }
assert(G4:List.Forall(YbV YV s)lower_given).
{ apply List.Forall_app;split;[exact G3|constructor;[exact(List.Forall_inv Gm)|constructor]]. }
assert(Sq:reached YV s(Seq YfU Ybv) (Ya5 s)).
{ refine(reached_child _ _ _ _ _ _(reached_root _ _) (QJ.dec_run(strlit "done")One(panLang.Const(n2w 0)) (Seq YfU Ybv)s(ValWord(n2w 0))eq_refl eq_refl)). }
refine(dec_at lean_rate s(strlit "done")One(panLang.Const(n2w 0)) (ValWord(n2w 0)) (Seq YfU Ybv) (1+(N.max(done_select+5) (28+revert_exit_flat)))eq_refl _).
refine(Yl6o _ s done_select revert_exit_flat _(proj1 M)M H(N.le_max_l _ _) (N.le_max_r _ _)_ _).
- exact(paid_quote_ok _ _ _ _ _ _ _ Env P done_select_ok _(reached_child _ _ _ _ _ _ Sq(seq_left_run _ _ _))M H).
- intros u L Hu.
exact(revert_exit_paid _ _ G4 u(reached_child _ _ _ _ _ _ Sq(seq_right_run _ _ _ _ L)) (YQ _ _ _ _ L(M:mapped(Ya5 s)))Hu).
Qed.
End Qdbh.

Module Qdbi.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG QjJ QjC Qis QyL QG1 QaE Qat Qqo QN QT QQ QJ Qaj Qei Qzl QsL Qob QIA QHq QGq Qb0 Qw8 Qmx QFi QHr Quc QhA QjQ QGA QsB QG0 Qod QmV Qbi Qbe QaL Qw9 QGl QG5 QHc QaX QnU QtR Qwc Qsj Qgq QcT QHw QcV QBB Qvv QHe Qcy Qof QGm Qba Qom Qi6 QGy Qam QjN Qn0 Qqf Qja Qav Qqs Qij QeM QeO Qlh Qo8 Qoq Qfm QJm QiJ QsD QLi Qa4 QsH QjS QeA Qc9 Qc7 Qaa.

Open Scope N_scope.
Import QLp Qgk QNb QEA QMl QB5 QyV QJ Qaa QL5 QMr QJ0 QNz QNj QMR Qfm QkJ QFB QMZ QNn Qld QNX QL7 Qrp Qq1 QuZ QkL QaX QbS Qc2 QOp Qpb QtV QxZ QhI QQp QmM Qfp Qdh.
Import words.
Import QQW QWi QY5 Qyj QeM QeO QDj QdW7 QCH QEi QTW QdVh.
Local Opaque evaluate Yi guestAst evaluate_decls Yl9 Ydo walk.
Import Qdbf.



Import QAG.
 
Import Q4I.
Definition trie_given:=[(strlit "trie_lookup",trie_lookup_price)].
Definition leaf_map:=Ykdv trie_given(YQl trie_given)(strlit "ws_account_leaf").
Definition leaf_fee:=Eval vm_compute in match YaX leaf_map(strlit "ws_account_leaf")with Some n=>n|None=>0 end.
Print leaf_fee.
Lemma leaf_checked:YaX leaf_map(strlit "ws_account_leaf")=Some leaf_fee.
Proof. vm_compute;reflexivity. Qed.
Definition extras:=List.app YoL[(strlit "calculate_blob_gas_price",4500000000100);(strlit "ws_account_leaf",leaf_fee)].
Definition names:=List.map(fun f=>(strlit f,tops f)) ["get_pre_state_account_optional";"get_account_optional";"get_account";"is_account_alive";"op_selfbalance";"op_balance";"ext_code_of";"calculate_delegation_cost";"op_extcodecopy";"op_extcodehash";"op_extcodesize"].
Lemma fast_checked:grow lean_rate(known(Ydo extras)sharp_rows)Yg4 100%nat[] (Yh guestFn_ws_get_account_optional)=Some 66322741437990.
Proof. vm_compute;reflexivity. Qed.
Definition account_rates:=YiW lean_rate(known(Ydo extras)sharp_rows)Yg4 200 names[(strlit "ws_get_account_optional",([top],66322741437990));YhX pre_new].
End Qdbi.

Module Qdbj.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG QjJ QjC Qis QyL QG1 QaE Qat Qqo QN QT QQ QJ Qaj Qei Qzl QsL Qob QIA QHq QGq Qb0 Qw8 Qmx QFi QHr Quc QhA QjQ QGA QsB QG0 Qod QmV Qbi Qbe QaL Qw9 QGl QG5 QHc QaX QnU QtR Qwc Qsj Qgq QcT QHw QcV QBB Qvv QHe Qcy Qof QGm Qba Qom Qi6 QGy Qam QjN Qn0 Qqf Qja Qav Qqs Qij QeM QeO Qlh Qo8 Qoq Qfm QJm QiJ QsD QLi Qa4 QsH QjS QeA Qc9 Qc7 Qaa.

Import QLp Qgk QNb QEA QMl QB5 QyV QJ Qaa QL5 QMr QJ0 QNz QNj QMR Qfm QkJ QFB QMZ QNn Qld QNX QL7 Qrp Qq1 QuZ QkL QaX QbS Qc2 QOp Qpb QtV QxZ Qfp QsZ.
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
Import Qbc QzH QT Qaw QU QZ Qay Qap QaD QN QQ Qdt Qak QaG QaK Qbf Qat QaE QhP QaZ QaH QY Qa6 Qqn QeV QEG QEL Qx0 Qc0 QhY Qbm QeX QmG Qc7 QaJ Qwj QcK Qdh Qac QbL Qb4 Qx4 Qa0.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG QjJ QjC Qis QyL QG1 QaE Qat Qqo QN QT QQ QJ Qaj Qei Qzl QsL Qob QIA QHq QGq Qb0 Qw8 Qmx QFi QHr Quc QhA QjQ QGA QsB QG0 Qod QmV Qbi Qbe QaL Qw9 QGl QG5 QHc QaX QnU QtR Qwc Qsj Qgq QcT QHw QcV QBB Qvv QHe Qcy Qof QGm Qba Qom Qi6 QGy Qam QjN Qn0 Qqf Qja Qav Qqs Qij QeM QeO Qlh Qo8 Qoq Qfm QJm QiJ QsD QLi Qa4 QsH QjS QeA Qc9 Qc7 Qaa.

Import QLp Qgk QNb QEA QMl QB5 QyV QJ Qaa QL5 QMr QJ0 QNz QNj QMR Qfm QkJ QFB QMZ QNn Qld QNX QL7 Qrp Qq1 QuZ QkL QaX QbS Qc2 QOp Qpb QtV QxZ Qfp QsZ QQp QU QaD Qb4 Qdh Qx4 Qa0 QDK Q2E QmM QEK Q2M Q2l QQW QFC QFH QTW QBZ QCP Q3C Q3v QCH Q1U QWu Q3D Q3E QdVh.
Open Scope N_scope.
Local Opaque walk known Ydo Yg4.
Import Qdbf QWi QDj Qdbg QSn QST.

Import Qdbh Qc4 Qgk QdW7.


Definition cleanup_bound rate price:=covered_starts(fun _ _ s0 k=>forall s t j,
reached QG.entry_call(set_clock k s0)YV s ->
evaluate(YV,s)=(None,t) ->mapped s ->has_heap s ->YbS s t j ->
j+rate*room t<=price+rate*room s).
End Qdbj.

Module Qdbk.
Import Qyn Qhl Qk8 QY QwT Qj6 Qda Quj QCt QgA QjB Qcx QLS Qix QL0 QEX QHh Qm0 Qzj QcA QcZ QZ Qap QbY QaF QcO QaY QbB QbP Qcm Qqi Qd4 QkR QoM QMk Qpj QiP QwB QKE Qq9 Qji Qac QY2 QZu QyG QZj QZi QZv QZw QY3 Qbz QAY QL6 QmO Qa2 Qjv Qma Qad Qae.
Import Basic.
Import Qc2 Qau QjN Qam Qqs Qqf Qmx Qi6 Qja QuO QnM QhV Qo8 Qoq QGj QE1 QGZ QBx QCT QH1 QFx Qju Qxv Quc QcV QhA Qvv Q0a.
Import lemmas.
Import asm.
Import extra.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import QnY Qki Qne QJj QA9 Qi4 QlT Qdg QT QCC QBR Qkn QU QmC Qym QaJ Qep QiN Qbe Qx9 Qak Qaj QaO QH5 QCm QCp QaU Qpd QQ Qeg QUO QUZ QYZ QY0 QXj QYz QPC QUI QUP QPX QY1 QYK QWC QUQ Qw1 QJR QLB QiR Qab QjZ Qcu Qe4 QEz QjM Qi5 Qff Qln QTD QUY QUH Qm8 Qjj QPW QBK QTa QxV QVh QlB QOR.
Import Lia.
Import ffi.
Import pan_commonProps.
Import List.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory GasLimit.
Import Submission.
Import Qnh.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG QIS QMQ Qe7 QeC QfA QkN Qb5 QuT QvQ QjC QeA Qkx QjS Qai QjJ Qer Qew QdK Qik QdD QwL Qis Qcy QBQ Qxl Qwo QuP Qil Qjk QJl QjT QCV QAi QwO Qru Qvr Qt4 Qk0 QUN QaM Qny QIc QlU Qaa QN QWB QPI QSS QTI QWt Q0p QWL QvD QWS QCN QEe Qaz QNW Qga Qgn QjQ QaL QbS Qat QaE Qqo QJ Qbm Qgw QaD Qb4 QaX Qc4 QnH Qcf QWV QWU Qa4 QDf QZt Qlh Qij QeM QeO Qfm QiJ QE6 QSZ QXc QJu QTw Qcz QxX Qr7 QUg QJt QAk Qcn Qde Qav QEm Qi8 Qh7 Qba QXY Qh9 QYk QUR QXk QZW QSw Qrp Qq1 Qao QSv QXa QdW Qbg QCY Qxf QdP QhT Qbq Qgk Qfp Qld QZk Q1u QDK QxZ QuZ QCa QB6 QCO.






Import QCa QB6 QCO.
Open Scope N_scope.
Import ListNotations.
Import Qyj QsZ QBZ QCP QUS QYA Q3Y Q2D Q2L QH0 Qik Qam.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import Q1N QEK Qld QdY6 Q3e QdYZ QdYi QdYo Qdbj QdYn QdbW Q4s.
Theorem hot_frames_from rate cheap dear terminal middle high clean:
middle<=dear*32 ->high<=(cheap+dear)*98 ->clean<=dear*32 ->
covered_starts(fun _ _ s0 k=>YQS QG.entry_call(set_clock k s0)rate middle) ->
cleanup_bound rate clean ->139+storage_cheap<=cheap ->139+YVN<=cheap ->
covered_starts(fun _ _ s0 k=>YlGs QG.entry_call(set_clock k s0)rate cheap) ->YFT rate YV terminal ->
covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call(set_clock k s0)YV s ->evaluate(YV,s)=(None,t) ->mapped s ->has_heap s ->Yfx rate s YV high) ->
covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)Yal sys ->
Yb7 rate Yal sys(Yh guestFn_run_frames) (ledger_total cheap dear terminal YE7(YE7+130))).
Proof.
intros Lm Lh Lc Med Cl Cs Cc Split Dear Done.
refine(YbZ _ _ _(YaA _ _(YaA _ _ Yhr(YaA _ _ Split(YaA _ _ Med Cl)))(YaA _ _(YaA _ _(YaA _ _ Dear Done)Ykzr)
(YaA _ _ Yc3(YkjQ _ 3(YaA _ _ Yc3 YfK)))))).
intros input ctxt s0 k((D&Rounds&Medium&Clean) & ((Row&Fin) &Fund) &Facts&Late&Meter&_)sys Top.
unfold start_setup in D;unfold Yf2 in Facts,Late;cbv zeta in Facts,Late.
destruct Facts as(_&_&_&_&Pay&_);destruct Late as(_&Checked&_).
pose proof(YkjP input ctxt s0(k+3)D Meter Checked)as Prem.
refine(ledger_run_frames _ _ Y0E cheap dear terminal rate _ _
(YlA rate _ _ Yal sys YV terminal Top Row)_ _ _ _ _).
- intros s t n R;exact(Pay s t n(Yn _ _ _ _ _ _ Top R)).
- intros s u n p j R;refine(QdbW.priced_rounds input ctxt s0 k rate cheap dear D Prem Pay Rounds Cs Cc _ _ s u n p j(Yn _ _ _ _ _ _ Top R)).
+intros a b i Reach Map Has Run W;destruct(Medium a b i Reach Map Has Run W)as[H[K|K]];split;auto;left;lia.
+intros a b i Reach Run Map Has Step;pose proof(Clean a b i Reach Run Map Has Step);lia.
- intros s t R Run Map Has;specialize(Fin s t(Yn _ _ _ _ _ _ Top R)Run Map Has).
intros r u j Ev Nt W;destruct(Fin r u j Ev Nt W);split;[lia|assumption].
- intros s t q Me G;exact(YlGX s t q Me G).
- intros h At M;destruct(Fund sys h Top At M)as(n&q&G&B& (m&l&P&L& ->) &Cap).
exists n,(m+64*N.of_nat l+32);refine(conj G(conj B(conj(YGB _ _ _ P L)_)));lia.
Qed.
End Qdbk.

Module Qdbl.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG QjJ QjC Qis QyL QG1 QaE Qat Qqo QN QT QQ QJ Qaj Qei Qzl QsL Qob QIA QHq QGq Qb0 Qw8 Qmx QFi QHr Quc QhA QjQ QGA QsB QG0 Qod QmV Qbi Qbe QaL Qw9 QGl QG5 QHc QaX QnU QtR Qwc Qsj Qgq QcT QHw QcV QBB Qvv QHe Qcy Qof QGm Qba Qom Qi6 QGy Qam QjN Qn0 Qqf Qja Qav Qqs Qij QeM QeO Qlh Qo8 Qoq Qfm QJm QiJ QsD QLi Qa4 QsH QjS QeA Qc9 Qc7 Qaa.

Open Scope N_scope.
Import QLp Qgk QNb QEA QMl QB5 QyV QJ Qaa QL5 QMr QJ0 QNz QNj QMR Qfm QkJ QFB QMZ QNn Qld QNX QL7 Qrp Qq1 QuZ QkL QaX QbS Qc2 QOp Qpb QtV QxZ QhI QQp QmM Qfp Qdh.
Import words.
Import QQW QWi QY5 Qyj QeM QeO QDj QdW7 QCH QEi QTW QdVh.
Local Opaque evaluate Yi guestAst evaluate_decls Yl9 Ydo walk.
Import Qdbf.



Import QAG Qdbi.
Definition live_ranges:list rng:=[(0,31);(32,47);(48,48);(50,58);(61,62);(64,83);(86,95);(96,159);(160,164);(165,239);(243,243);(246,249);(251,253);(254,254);(256,2^64-1)].
Definition quick_price:N:=Eval vm_compute in match Yl9 account_rates lean_rate extras[84;85;240;245;241;242;244;250;255;49;63;59;60]live_ranges with Some n=>n|None=>0 end.
Print quick_price.
Lemma checked:YfN(Yl9 account_rates lean_rate extras[84;85;240;245;241;242;244;250;255;49;63;59;60]live_ranges)quick_price=true.
Proof. vm_compute;reflexivity. Qed.
End Qdbl.

Module Qdbm.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG QjJ QjC Qis QyL QG1 QaE Qat Qqo QN QT QQ QJ Qaj Qei Qzl QsL Qob QIA QHq QGq Qb0 Qw8 Qmx QFi QHr Quc QhA QjQ QGA QsB QG0 Qod QmV Qbi Qbe QaL Qw9 QGl QG5 QHc QaX QnU QtR Qwc Qsj Qgq QcT QHw QcV QBB Qvv QHe Qcy Qof QGm Qba Qom Qi6 QGy Qam QjN Qn0 Qqf Qja Qav Qqs Qij QeM QeO Qlh Qo8 Qoq Qfm QJm QiJ QsD QLi Qa4 QsH QjS QeA Qc9 Qc7 Qaa.

Open Scope N_scope.
Import QLp Qgk QNb QEA QMl QB5 QyV QJ Qaa QL5 QMr QJ0 QNz QNj QMR Qfm QkJ QFB QMZ QNn Qld QNX QL7 Qrp Qq1 QuZ QkL QaX QbS Qc2 QOp Qpb QtV QxZ QhI QQp QmM Qfp Qdh.
Import words.
Import QQW QWi QY5 Qyj QeM QeO QDj QdW7 QCH QEi QTW QdVh.
Local Opaque evaluate Yi guestAst evaluate_decls Yl9 Ydo walk.
Import Qdbf.



Import QAG Qdbi.


Local Opaque grow Yl9 Ydo known YiW.
Import Q4I.
Lemma leaf_given {F} root(start:state 64 F):
YbV root start(strlit "ws_account_leaf",leaf_fee).
Proof.
assert(G:List.Forall(YbV root start)trie_given).
{ constructor;[refine(Yg2 _ _ "trie_lookup" _ _ _(Yfi _ _ _ _(trie_lookup_work F)));vm_compute;reflexivity|constructor]. }
intros ps p sh D.
exact(Yke0 root start trie_given(YQl trie_given)(strlit "ws_account_leaf")
(Y5d root start trie_given G)_ ps p sh leaf_fee D leaf_checked).
Qed.
Lemma ws_decl:FLOOKUP Yi(strlit "ws_get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_ws_get_account_optional,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma ws_entry {F} root(start:state 64 F):
List.Forall(YbV root start)extras ->
YdY lean_rate root start(strlit "ws_get_account_optional",([top],66322741437990)).
Proof.
intros G ps body sh D s vs R M H _ _ _.
assert(E:body=Yh guestFn_ws_get_account_optional)by exact(f_equal body_of(eq_trans(eq_sym D)ws_decl)). subst body.
exact(grow_ok lean_rate _ _ root start(Ylj root start extras G) (YmB root start)100%nat _[]_ s fast_checked R M H(knows_none F s)).
Qed.
Import Qdbl QdYZ QdYi QdYo.
Theorem quick_given quick_price(checked:YfN(Yl9 account_rates lean_rate extras[84;85;240;245;241;242;244;250;255;49;63;59;60]live_ranges)quick_price=true):YsJ Yie ->covered_starts(fun _ _ s0 k=>YlGs QG.entry_call(set_clock k s0)lean_rate quick_price).
Proof.
intro G;refine(YbZ _ _ _(YaA _ _ G(YaA _ _ YL2 done_pairs_hold)));intros input ctxt s0 k(H&Site&Ready)s t j At M Heap E W.
assert(Gm:List.Forall(YbV YV s)extras).
{ unfold extras;apply List.Forall_app;split.
- constructor;[refine(Yg2 _ _ "destroy_storage" _ _ _(Site s At));vm_compute;reflexivity|exact(List.Forall_inv_tail(H s At))].
- constructor;[refine(Yg2 _ _ "calculate_blob_gas_price" _ _ _(Yfi _ _ _ _(QdbT.sharp_blob_price _)));vm_compute;reflexivity|constructor;[apply leaf_given|constructor]]. }
refine(proj2(YlC3 YV s account_rates lean_rate extras[84;85;240;245;241;242;244;250;255;49;63;59;60]live_ranges quick_price
Gm _(Ygh _ _ checked)s t j(reached_root _ _)M Heap E W)).
unfold account_rates;apply Ysb;[exact(Ylj _ _ _ Gm)|apply YmB|].
constructor;[exact(ws_entry _ _ Gm)|].
exact(List.Forall_cons _(pre_entry _ _ _(run_precompile_paid _ _(H s At) (Ready s t At E))) (List.Forall_nil _)).
Qed.
End Qdbm.

Module Qdbn.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG QjJ QjC Qis QyL QG1 QaE Qat Qqo QN QT QQ QJ Qaj Qei Qzl QsL Qob QIA QHq QGq Qb0 Qw8 Qmx QFi QHr Quc QhA QjQ QGA QsB QG0 Qod QmV Qbi Qbe QaL Qw9 QGl QG5 QHc QaX QnU QtR Qwc Qsj Qgq QcT QHw QcV QBB Qvv QHe Qcy Qof QGm Qba Qom Qi6 QGy Qam QjN Qn0 Qqf Qja Qav Qqs Qij QeM QeO Qlh Qo8 Qoq Qfm QJm QiJ QsD QLi Qa4 QsH QjS QeA Qc9 Qc7 Qaa.

Open Scope N_scope.
Import QLp Qgk QNb QEA QMl QB5 QyV QJ Qaa QL5 QMr QJ0 QNz QNj QMR Qfm QkJ QFB QMZ QNn Qld QNX QL7 Qrp Qq1 QuZ QkL QaX QbS Qc2 QOp Qpb QtV QxZ QhI QQp QmM Qfp Qdh.
Import words.
Import QQW QWi QY5 Qyj QeM QeO QDj QdW7 QCH QEi QTW QdVh.
Local Opaque evaluate Yi guestAst evaluate_decls Yl9 Ydo walk.
Import Qdbf.



Import QAG Qdbi.
Definition quick_price:N:=Eval vm_compute in match Yl9 account_rates lean_rate extras[84;85;240;245]YNG with Some n=>n|None=>0 end.
Print quick_price.
Lemma checked:YfN(Yl9 account_rates lean_rate extras[84;85;240;245]YNG)quick_price=true.
Proof. vm_compute;reflexivity. Qed.
End Qdbn.

Module Qdbo.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG QjJ QjC Qis QyL QG1 QaE Qat Qqo QN QT QQ QJ Qaj Qei Qzl QsL Qob QIA QHq QGq Qb0 Qw8 Qmx QFi QHr Quc QhA QjQ QGA QsB QG0 Qod QmV Qbi Qbe QaL Qw9 QGl QG5 QHc QaX QnU QtR Qwc Qsj Qgq QcT QHw QcV QBB Qvv QHe Qcy Qof QGm Qba Qom Qi6 QGy Qam QjN Qn0 Qqf Qja Qav Qqs Qij QeM QeO Qlh Qo8 Qoq Qfm QJm QiJ QsD QLi Qa4 QsH QjS QeA Qc9 Qc7 Qaa.

Open Scope N_scope.
Import QLp Qgk QNb QEA QMl QB5 QyV QJ Qaa QL5 QMr QJ0 QNz QNj QMR Qfm QkJ QFB QMZ QNn Qld QNX QL7 Qrp Qq1 QuZ QkL QaX QbS Qc2 QOp Qpb QtV QxZ QhI QQp QmM Qfp Qdh.
Import words.
Import QQW QWi QY5 Qyj QeM QeO QDj QdW7 QCH QEi QTW QdVh.
Local Opaque evaluate Yi guestAst evaluate_decls Yl9 Ydo walk.
Import Qdbf.



Import QAG Qdbi.


Local Opaque grow Yl9 Ydo known YiW.
Import Q4I.
Lemma leaf_given {F} root(start:state 64 F):
YbV root start(strlit "ws_account_leaf",leaf_fee).
Proof.
assert(G:List.Forall(YbV root start)trie_given).
{ constructor;[refine(Yg2 _ _ "trie_lookup" _ _ _(Yfi _ _ _ _(trie_lookup_work F)));vm_compute;reflexivity|constructor]. }
intros ps p sh D.
exact(Yke0 root start trie_given(YQl trie_given)(strlit "ws_account_leaf")
(Y5d root start trie_given G)_ ps p sh leaf_fee D leaf_checked).
Qed.
Lemma ws_decl:FLOOKUP Yi(strlit "ws_get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_ws_get_account_optional,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma ws_entry {F} root(start:state 64 F):
List.Forall(YbV root start)extras ->
YdY lean_rate root start(strlit "ws_get_account_optional",([top],66322741437990)).
Proof.
intros G ps body sh D s vs R M H _ _ _.
assert(E:body=Yh guestFn_ws_get_account_optional)by exact(f_equal body_of(eq_trans(eq_sym D)ws_decl)). subst body.
exact(grow_ok lean_rate _ _ root start(Ylj root start extras G) (YmB root start)100%nat _[]_ s fast_checked R M H(knows_none F s)).
Qed.
Theorem quick_given quick_price(checked:YfN(Yl9 account_rates lean_rate extras[84;85;240;245]YNG)quick_price=true):YsJ Yie ->covered_starts(fun _ _ s0 k=>YQS QG.entry_call(set_clock k s0)lean_rate quick_price).
Proof.
intro G;refine(YbZ _ _ _(YaA _ _ G(YaA _ _ YL2 done_pairs_hold)));intros input ctxt s0 k(H&Site&Ready)s t j At M Heap E W.
assert(Gm:List.Forall(YbV YV s)extras).
{ unfold extras;apply List.Forall_app;split.
- constructor;[refine(Yg2 _ _ "destroy_storage" _ _ _(Site s At));vm_compute;reflexivity|exact(List.Forall_inv_tail(H s At))].
- constructor;[refine(Yg2 _ _ "calculate_blob_gas_price" _ _ _(Yfi _ _ _ _(QdbT.sharp_blob_price _)));vm_compute;reflexivity|constructor;[apply leaf_given|constructor]]. }
refine(proj2(YlC3 YV s account_rates lean_rate extras[84;85;240;245]YNG quick_price
Gm _(Ygh _ _ checked)s t j(reached_root _ _)M Heap E W)).
unfold account_rates;apply Ysb;[exact(Ylj _ _ _ Gm)|apply YmB|].
constructor;[exact(ws_entry _ _ Gm)|].
exact(List.Forall_cons _(pre_entry _ _ _(run_precompile_paid _ _(H s At) (Ready s t At E))) (List.Forall_nil _)).
Qed.
End Qdbo.

Module Qdbp.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG QjJ QjC Qis QyL QG1 QaE Qat Qqo QN QT QQ QJ Qaj Qei Qzl QsL Qob QIA QHq QGq Qb0 Qw8 Qmx QFi QHr Quc QhA QjQ QGA QsB QG0 Qod QmV Qbi Qbe QaL Qw9 QGl QG5 QHc QaX QnU QtR Qwc Qsj Qgq QcT QHw QcV QBB Qvv QHe Qcy Qof QGm Qba Qom Qi6 QGy Qam QjN Qn0 Qqf Qja Qav Qqs Qij QeM QeO Qlh Qo8 Qoq Qfm QJm QiJ QsD QLi Qa4 QsH QjS QeA Qc9 Qc7 Qaa.

Import QLp Qgk QNb QEA QMl QB5 QyV QJ Qaa QL5 QMr QJ0 QNz QNj QMR Qfm QkJ QFB QMZ QNn Qld QNX QL7 Qrp Qq1 QuZ QkL QaX QbS Qc2 QOp Qpb QtV QxZ Qfp QsZ.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbc QzH QT Qaw Qay QN QQ Qdt Qak QaG QaK Qbf Qat QaE QhP QaZ QaH Qa6 Qqn QeV QEG QEL Qx0 Qc0 QhY Qbm QeX QmG Qc7 QaJ Qwj QcK QbL.

Import QsZ QU QaD Qb4 Qx4 Qa0 QDK Q2E QEK Q2M Q2l QFC QFH QBZ QCP Q3C Q3v Q1U QWu Q3D Q3E.



Import Qdbg QSn QST Qdbh Qc4 Qgk QhI QQp QmM Qfp Qdh QQW QWi QY5 Qyj QeM QeO QDj QdW7 QCH QEi QTW QdVh Qdbf QAG Qdbi Qyn Qhl Qk8 QY QwT Qj6 Qda Quj QCt QgA QjB Qcx QLS Qix QL0 QEX QHh Qm0 Qzj QcA QcZ QZ Qap QbY QaF QcO QaY QbB QbP Qcm Qqi Qd4 QkR QoM QMk Qpj QiP QwB QKE Qq9 Qji Qac QY2 QZu QyG QZj QZi QZv QZw QY3 Qbz QAY QL6 QmO Qa2 Qjv Qma Qad Qae.
Import Basic.
Import Qc2 Qau QjN Qam Qqs Qqf Qmx Qi6 Qja QuO QnM QhV Qo8 Qoq QGj QE1 QGZ QBx QCT QH1 QFx Qju Qxv Quc QcV QhA Qvv Q0a.
Import extra.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import QnY Qki Qne QJj QA9 Qi4 QlT Qdg QT QCC QBR Qkn QU QmC Qym QaJ Qep QiN Qbe Qx9 Qak Qaj QaO QH5 QCm QCp QaU Qpd QQ Qeg QUO QUZ QYZ QY0 QXj QYz QPC QUI QUP QPX QY1 QYK QWC QUQ Qw1 QJR QLB QiR Qab QjZ Qcu Qe4 QEz QjM Qi5 Qff Qln QTD QUY QUH Qm8 Qjj QPW QBK QTa QxV QVh QlB QOR.
Import Lia.
Import pan_commonProps.
Import List.
Import Ast HostMemory GasLimit.
Import Qnh.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG QIS QMQ Qe7 QeC QfA QkN Qb5 QuT QvQ QjC QeA Qkx QjS Qai QjJ Qer Qew QdK Qik QdD QwL Qis Qcy QBQ Qxl Qwo QuP Qil Qjk QJl QjT QCV QAi QwO Qru Qvr Qt4 Qk0 QUN QaM Qny QIc QlU Qaa QN QWB QPI QSS QTI QWt Q0p QWL QvD QWS QCN QEe Qaz QNW Qga Qgn QjQ QaL QbS Qat QaE Qqo QJ Qbm Qgw QaD Qb4 QaX Qc4 QnH Qcf QWV QWU Qa4 QDf QZt Qlh Qij QeM QeO Qfm QiJ QE6 QSZ QXc QJu QTw Qcz QxX Qr7 QUg QJt QAk Qcn Qde Qav QEm Qi8 Qh7 Qba QXY Qh9 QYk QUR QXk QZW QSw Qrp Qq1 Qao QSv QXa QdW Qbg QCY Qxf QdP QhT Qbq Qgk Qfp Qld QZk Q1u QDK QxZ QuZ QCa QB6 QCO.




Import QCa QB6 QCO Qyj QsZ QBZ QCP QUS QYA Q3Y Q2D Q2L QH0 Qik Qam Q1N QEK Qld Q6p QFC Q54 QFH QCH QEi QDj Q4f Q6q Q6C Q55 QXQ Q56 QNI QY4 QdVh QdWV Qdbf Qdbg Qdbk Q3e Qdbl Qdbm Qdbh Q4s Qdbj.

Import Qdbi Qdbn Qdbg Qdbj Q5b QF6 QxY QwV Qpw Qyc QxR QA6 Qzh.

Import Q6T.
Import Base.
Import list.
Import QbW Qat QN QT QU QQ QbS QcV QhI QkL QK9 QNi Qpw Qyf QmM QxR Qyc QwV QtV QxY Qc2 QZ3 QmH QxB QAp QAP.
Import Lia List.
Import words alignment.

Import SourceSemantics.
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ Qit Qp1 QhI QmH Qzh QnU QbS QbW QkJ Qul QtG QfG Qei Qa1 QK8 Qjm QPz QsO QxA QRf QAp QxB QAP QKP Q4t QF6.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst source_work.
 
Definition quick_low:Yox:=Yuj|+(strlit"u256_divmod",YlD9)|+(strlit"u256_div",YlDB)|+(strlit"u256_mod",YlDF)|+(strlit"u256_mulmod",YZK)|+(strlit"u256_addmod",YZK)|+(strlit"fn_mul",YlDL)|+(strlit"trie_lookup",Q4I.trie_lookup_price).
Lemma quick_low_env F:@Yds F(YaX quick_low).
Proof.
unfold quick_low.
refine(YIE _ _ _ _ _);[|refine(named "trie_lookup" (Yh guestFn_trie_lookup)_ _ _);[vm_compute;reflexivity|exact(Q4I.trie_lookup_work F)]].
refine(YIE _ _ _ _ _);[|refine(named "fn_mul" (Yh guestFn_fn_mul)_ _ _);[vm_compute;reflexivity|exact(YlDM F)]].
refine(YIE _ _ _ _ _);[|refine(named "u256_addmod" (Yh guestFn_u256_addmod)_ _ _);[vm_compute;reflexivity|exact(YlDK F)]].
refine(YIE _ _ _ _ _);[|refine(named "u256_mulmod" (Yh guestFn_u256_mulmod)_ _ _);[vm_compute;reflexivity|exact(YlDJ F)]].
refine(YIE _ _ _ _ _);[|refine(named "u256_mod" (Yh guestFn_u256_mod)_ _ _);[vm_compute;reflexivity|exact(YlDG F)]].
refine(YIE _ _ _ _ _);[|refine(named "u256_div" (Yh guestFn_u256_div)_ _ _);[vm_compute;reflexivity|exact(YlDC F)]].
refine(YIE _ _ _ _ _);[|refine(named "u256_divmod" (Yh guestFn_u256_divmod)_ _ _);[vm_compute;reflexivity|exact(YlDA F)]].
exact(@YOv F).
Qed.
Definition fix_plan:list order:=[Do(Sink 300 "htab_find_leaf");
Do(Row 400 "memeq" [top;top;(0,0)]);
Do(Row 400 "memeq" [top;top;(8,8)]);
Do(Row 400 "memeq" [top;top;(16,16)]);
Do(Row 400 "memeq" [top;top;(20,20)]);
Do(Row 400 "memeq" [top;top;(32,32)]);
Do(Row 400 "memeq" [top;top;(40,40)]);
Do(Row 400 "memeq" [top;top;(48,48)]);
Do(Row 400 "memeq" [top;top;(52,52)]);
Do(Row 400 "memeq" [top;top;(56,56)]);
Do(Sink 300 "memeq");
Do(Sink 300 "htab_has");
Do(Sink 300 "is_warm_address");
Do(Sink 300 "access_gas_cost");
Do(Sink 300 "trap_with");
Do(Sink 300 "alloc");
Do(Row 400 "memcpy" [top;top;(0,0)]);
Do(Row 400 "memcpy" [top;top;(1,1)]);
Do(Row 400 "memcpy" [top;top;(3,3)]);
Do(Row 400 "memcpy" [top;top;(8,8)]);
Do(Row 400 "memcpy" [top;top;(12,12)]);
Do(Row 400 "memcpy" [top;top;(20,20)]);
Do(Row 400 "memcpy" [top;top;(21,21)]);
Do(Row 400 "memcpy" [top;top;(24,24)]);
Do(Row 400 "memcpy" [top;top;(28,28)]);
Do(Row 400 "memcpy" [top;top;(32,32)]);
Do(Row 400 "memcpy" [top;top;(40,40)]);
Do(Row 400 "memcpy" [top;top;(44,44)]);
Do(Row 400 "memcpy" [top;top;(48,48)]);
Do(Row 400 "memcpy" [top;top;(52,52)]);
Do(Row 400 "memcpy" [top;top;(56,56)]);
Do(Row 400 "memcpy" [top;top;(64,64)]);
Do(Row 400 "memcpy" [top;top;(76,76)]);
Do(Row 400 "memcpy" [top;top;(80,80)]);
Do(Row 400 "memcpy" [top;top;(88,88)]);
Do(Row 400 "memcpy" [top;top;(96,96)]);
Do(Row 400 "memcpy" [top;top;(112,112)]);
Do(Row 400 "memcpy" [top;top;(144,144)]);
Do(Row 400 "memcpy" [top;top;(160,160)]);
Do(Row 400 "memcpy" [top;top;(184,184)]);
Do(Row 400 "memcpy" [top;top;(192,192)]);
Do(Sink 300 "memcpy");
Do(Sink 300 "htab_grow");
Do(Sink 300 "htab_new_node");
Do(Sink 300 "htab_new_leaf");
Do(Sink 300 "htab_first_diff");
Do(Sink 300 "htab_new_internal");
Do(Sink 300 "htab_set");
Do(Sink 300 "htab_get");
Do(Sink 300 "record_pre_state_read");
Do(Sink 300 "heap_mark");
Do(Row 400 "memzero" [top;(8,8)]);
Do(Row 400 "memzero" [top;(12,12)]);
Do(Row 400 "memzero" [top;(16,16)]);
Do(Row 400 "memzero" [top;(20,20)]);
Do(Row 400 "memzero" [top;(24,24)]);
Do(Row 400 "memzero" [top;(32,32)]);
Do(Row 400 "memzero" [top;(63,63)]);
Do(Row 400 "memzero" [top;(64,64)]);
Do(Row 400 "memzero" [top;(80,80)]);
Do(Row 400 "memzero" [top;(88,88)]);
Do(Row 400 "memzero" [top;(96,96)]);
Do(Row 400 "memzero" [top;(104,104)]);
Do(Row 400 "memzero" [top;(120,120)]);
Do(Row 400 "memzero" [top;(128,128)]);
Do(Row 400 "memzero" [top;(136,136)]);
Do(Row 400 "memzero" [top;(176,176)]);
Do(Row 400 "memzero" [top;(192,192)]);
Do(Row 400 "memzero" [top;(200,200)]);
Do(Row 400 "memzero" [top;(248,248)]);
Do(Row 400 "memzero" [top;(256,256)]);
Do(Row 400 "memzero" [top;(280,280)]);
Do(Sink 300 "memzero");
Do(Sink 300 "keccak_f1600");
Do(Sink 300 "keccak_absorb_block");
Do(Row 400 "keccak256" [top;(20,20);top]);
Do(Row 400 "keccak256" [top;(24,24);top]);
Do(Row 400 "keccak256" [top;(32,32);top]);
Do(Row 400 "keccak256" [top;(64,64);top]);
Do(Sink 300 "keccak256");
Do(Row 400 "key_to_nibbles" [top;(20,20);top]);
Do(Row 400 "key_to_nibbles" [top;(32,32);top]);
Do(Sink 300 "key_to_nibbles");
Do(Sink 300 "mpt_fail");
Do(Sink 300 "trie_walk");
Do(Sink 300 "trie_lookup");
Do(Sink 300 "heap_release");
Do(Sink 300 "ws_account_leaf");
Do(Sink 300 "rlp_fail");
Do(Sink 300 "rlp_read_length");
Do(Sink 300 "rlp_item_header");
Do(Sink 300 "scratch_mark");
Do(Sink 300 "scratch_release");
Do(Sink 300 "rlp_validate_items");
Do(Sink 300 "rlp_item_total");
Do(Sink 300 "rlp_list_count");
Do(Sink 300 "rlp_item");
Do(Sink 300 "rlp_decode_fully");
Do(Sink 300 "rlp_item_total_unchecked");
Do(Sink 300 "rlp_list_to_slices");
Do(Sink 300 "decode_account_from_leaf");
Do(Sink 300 "ws_get_account_optional");
Do(Sink 300 "get_pre_state_account_optional");
Do(Sink 300 "get_account_optional");
Do(Sink 300 "acct_new");
Do(Sink 300 "acct_empty");
Do(Sink 300 "get_account");
Do(Sink 300 "ws_storage_root_of");
Do(Sink 300 "ws_account_has_storage");
Do(Sink 300 "account_has_storage");
Do(Sink 300 "account_deployable");
Do(Sink 300 "acct_copy");
Do(Sink 300 "u256_is_zero");
Do(Sink 300 "acct_is_empty");
Do(Sink 300 "add_sat");
Do(Sink 300 "bswap64");
Do(Sink 300 "address_to_u256");
Do(Sink 300 "bit_length64");
Do(Sink 300 "be_top_bit");
Do(Sink 300 "block_env");
Do(Row 400 "buffer_read" [top;top;top;(32,32);top]);
Do(Row 400 "buffer_read" [top;top;top;(0,32);top]);
Do(Sink 300 "buffer_read");
Do(Sink 300 "calculate_blob_gas_price");
Do(Sink 300 "sk_make");
Do(Sink 300 "nodedb_lookup");
Do(Sink 300 "ws_get_code");
Do(Sink 300 "get_code");
Do(Sink 300 "ext_code_of");
Do(Sink 300 "is_valid_delegation");
Do(Sink 300 "calculate_delegation_cost");
Do(Sink 300 "calculate_message_call_gas");
Do(Sink 300 "ceil32");
Do(Sink 300 "charge_gas");
Do(Sink 300 "charge_state_gas");
Do(Sink 300 "sat_word");
Do(Sink 300 "words_of");
Do(Sink 300 "mul64x64");
Do(Sink 300 "memory_gas_cost");
Do(Sink 300 "extend_memory_cost1");
Do(Sink 300 "frame_mem_alloc");
Do(Sink 300 "extend_memory");
Do(Sink 300 "charge_with_memory");
Do(Sink 300 "check_gas");
Do(Sink 300 "scratch_alloc");
Do(Sink 300 "msg_new_scratch");
Do(Sink 300 "child_message");
Do(Sink 300 "code_imm");
Do(Sink 300 "compact_to_nibbles");
Do(Sink 300 "rlp_be_len");
Do(Sink 300 "rlp_put_be");
Do(Sink 300 "rlp_write_header");
Do(Sink 300 "rlp_encode_bytes");
Do(Sink 300 "rlp_encode_word");
Do(Sink 300 "rlp_header_len");
Do(Sink 300 "rlp_list_header_len");
Do(Sink 300 "rlp_encode_list_header");
Do(Sink 300 "compute_contract_address");
Do(Sink 300 "compute_create2_contract_address");
Do(Sink 300 "compute_jumpdests");
Do(Sink 300 "stack_pop");
Do(Sink 300 "pc_add");
Do(Sink 300 "copy_from_buffer");
Do(Sink 300 "jset");
Do(Sink 300 "set_account");
Do(Sink 300 "htab_item");
Do(Sink 300 "htab_del");
Do(Sink 300 "jdel");
Do(Sink 300 "destroy_storage");
Do(Sink 300 "destroy_account");
Do(Sink 300 "modify_state_commit");
Do(Sink 300 "set_code");
Do(Sink 300 "create_finish");
Do(Sink 300 "min");
Do(Sink 300 "credit_state_gas_refund");
Do(Sink 300 "decode_single");
Do(Sink 300 "decode_witness_to_mpt");
Do(Sink 300 "u256_to_digits");
Do(Sink 300 "digits_len");
Do(Sink 300 "digits_to_u256");
Do(Sink 300 "div64by32");
Do(Sink 300 "nlz32");
Do(Sink 300 "divmnu");
Do(Sink 300 "digits_divmod");
Do(Sink 300 "st_be32");
Do(Sink 300 "st_be64");
Do(Sink 300 "u256_to_be32");
Do(Sink 300 "lst_push");
Do(Sink 300 "log_append");
Do(Sink 300 "emit_transfer_log");
Do(Sink 300 "extend_memory_cost2");
Do(Sink 300 "state_restore");
Do(Sink 300 "refill_frame_state_gas");
Do(Sink 300 "frame_halt");
Do(Sink 300 "htab_truncate");
Do(Sink 300 "rollback_child_access");
Do(Sink 300 "incorporate_child_on_error");
Do(Sink 300 "set_retdata");
Do(Sink 300 "stack_push");
Do(Sink 300 "htab_union_into");
Do(Sink 300 "incorporate_child_on_success");
Do(Sink 300 "frame_mem_release");
Do(Sink 300 "frame_exception");
Do(Sink 300 "frame_mem_mark");
Do(Sink 300 "lst_new_scratch");
Do(Sink 300 "htab_new_scratch");
Do(Sink 300 "htab_count");
Do(Sink 300 "frame_new");
Do(Sink 300 "frame_open");
Do(Sink 300 "u256_lt");
Do(Sink 300 "u256_sub");
Do(Sink 300 "u256_add");
Do(Sink 300 "move_ether");
Do(Sink 300 "is_zero_bytes");
Do(Sink 300 "precompile_index");
Do(Sink 300 "state_snapshot");
Do(Sink 300 "mark_account_created");
Do(Sink 300 "increment_nonce");
Do(Sink 300 "warm_address");
Do(Sink 300 "is_account_alive");
Do(Sink 300 "stor_lookup");
Do(Sink 300 "ws_storage_trie");
Do(Sink 300 "ws_get_storage");
Do(Sink 300 "get_storage");
Do(Sink 300 "get_storage_original");
Do(Sink 300 "get_transient_storage");
Do(Sink 300 "htab_new");
Do(Sink 300 "is_valid_jumpdest");
Do(Sink 300 "is_warm_storage_key");
Do(Sink 300 "iso_horner_fp");
Do(Sink 300 "iso_horner_fp2");
Do(Sink 300 "iso_map_g1");
Do(Sink 300 "iso_map_g2");
Do(Sink 300 "swu_sqrt_division_fp2");
Do(Sink 300 "swu_g2");
Do(Sink 300 "map_fp2_to_g2");
Do(Sink 300 "swu_sqrt_division_fp");
Do(Sink 300 "swu_g1");
Do(Sink 300 "map_fp_to_g1");
Do(Sink 300 "max");
Do(Sink 300 "node_new_branch");
Do(Sink 300 "node_new_ext");
Do(Sink 300 "node_new_hashed");
Do(Sink 300 "node_new_leaf");
Do(Sink 300 "op_add");
Do(Sink 300 "u256_add_carry");
Do(Sink 300 "udivmod");
Do(Sink 300 "u256_divmod");
Do(Sink 300 "u256_mod");
Do(Sink 300 "u256_addmod");
Do(Sink 300 "op_addmod");
Do(Sink 300 "op_address");
Do(Sink 300 "op_and");
Do(Sink 300 "to_address_masked");
Do(Sink 300 "warm_after_charge");
Do(Sink 300 "op_balance");
Do(Sink 300 "op_basefee");
Do(Sink 300 "op_blobbasefee");
Do(Sink 300 "op_blobhash");
Do(Sink 300 "track_ancestor_access");
Do(Sink 300 "op_blockhash");
Do(Sink 300 "u256_limb");
Do(Sink 300 "u256_byte");
Do(Sink 300 "stack_push_word");
Do(Sink 300 "op_byte");
Do(Sink 300 "op_calldatacopy");
Do(Sink 300 "op_calldataload");
Do(Sink 300 "op_calldatasize");
Do(Sink 300 "op_caller");
Do(Sink 300 "op_callvalue");
Do(Sink 300 "op_chainid");
Do(Sink 300 "u256_bit_length");
Do(Sink 300 "op_clz");
Do(Sink 300 "op_codecopy");
Do(Sink 300 "op_codesize");
Do(Sink 300 "op_coinbase");
Do(Sink 300 "require_not_static");
Do(Sink 300 "op_stop");
Do(Sink 300 "u256_mul");
Do(Sink 300 "op_mul");
Do(Sink 300 "op_sub");
Do(Sink 300 "u256_div");
Do(Sink 300 "op_div");
Do(Sink 300 "u256_neg");
Do(Sink 300 "u256_abs");
Do(Sink 300 "u256_sdiv");
Do(Sink 300 "op_sdiv");
Do(Sink 300 "op_mod");
Do(Sink 300 "u256_smod");
Do(Sink 300 "op_smod");
Do(Sink 300 "u256_mul_full");
Do(Sink 300 "u256_mulmod");
Do(Sink 300 "op_mulmod");
Do(Sink 300 "u256_byte_length");
Do(Sink 300 "u256_bit");
Do(Sink 300 "u256_exp");
Do(Sink 300 "op_exp");
Do(Sink 300 "u256_shl");
Do(Sink 300 "u256_or");
Do(Sink 300 "u256_not");
Do(Sink 300 "u256_and");
Do(Sink 300 "u256_signextend");
Do(Sink 300 "op_signextend");
Do(Sink 300 "stack_push_bool");
Do(Sink 300 "op_lt");
Do(Sink 300 "u256_gt");
Do(Sink 300 "op_gt");
Do(Sink 300 "u256_slt");
Do(Sink 300 "op_slt");
Do(Sink 300 "u256_sgt");
Do(Sink 300 "op_sgt");
Do(Sink 300 "u256_eq");
Do(Sink 300 "op_eq");
Do(Sink 300 "op_iszero");
Do(Sink 300 "op_or");
Do(Sink 300 "op_xor");
Do(Sink 300 "op_not");
Do(Sink 300 "op_shl");
Do(Sink 300 "u256_shr");
Do(Sink 300 "op_shr");
Do(Sink 300 "u256_sar");
Do(Sink 300 "op_sar");
Do(Sink 300 "op_keccak");
Do(Sink 300 "op_origin");
Do(Sink 300 "op_gasprice");
Do(Sink 300 "op_extcodesize");
Do(Sink 300 "op_extcodecopy");
Do(Sink 300 "op_returndatasize");
Do(Sink 300 "op_returndatacopy");
Do(Sink 300 "op_extcodehash");
Do(Sink 300 "op_timestamp");
Do(Sink 300 "op_number");
Do(Sink 300 "op_prevrandao");
Do(Sink 300 "op_gaslimit");
Do(Sink 300 "op_selfbalance");
Do(Sink 300 "op_slotnum");
Do(Sink 300 "op_pop");
Do(Sink 300 "op_mload");
Do(Sink 300 "op_mstore");
Do(Sink 300 "op_mstore8");
Do(Sink 300 "warm_storage_key");
Do(Sink 300 "op_sload");
Do(Sink 300 "set_storage");
Do(Sink 300 "op_sstore");
Do(Sink 300 "op_jump");
Do(Sink 300 "op_jumpi");
Do(Sink 300 "op_pc");
Do(Sink 300 "op_msize");
Do(Sink 300 "op_gas");
Do(Sink 300 "op_jumpdest");
Do(Sink 300 "op_tload");
Do(Sink 300 "set_transient_storage");
Do(Sink 300 "op_tstore");
Do(Sink 300 "op_mcopy");
Do(Sink 300 "op_push");
Do(Sink 300 "op_dup");
Do(Sink 300 "stack_swap_positions");
Do(Sink 300 "op_swap");
Do(Sink 300 "op_log");
Do(Sink 300 "op_dupn");
Do(Sink 300 "op_swapn");
Do(Sink 300 "op_exchange");
Do(Sink 300 "op_return");
Do(Sink 300 "op_revert");
Do(Sink 300 "op_selfdestruct");
Do(Sink 300 "rmd_f");
Do(Sink 300 "rmd_k");
Do(Sink 300 "rmd_kp");
Do(Sink 300 "st_le32");
Do(Sink 300 "st_le64");
Do(Sink 300 "u256_fits_word");
Do(Sink 300 "u256_from_word")].

Definition fixed:state2:=List.fold_left(Ykbk trial_text)fix_plan(quick_low,sharp_rows).
Definition fixed_rows:list row:=Eval vm_compute in snd fixed.
Lemma fixed_rows_eq:snd fixed=fixed_rows.
Proof. vm_cast_no_check(eq_refl fixed_rows). Qed.
Lemma fixed_good F:good F fixed.
Proof. unfold fixed;apply Ykbm;[exact(trial_text_ok F)|split;[exact(quick_low_env F)|exact(YYo F)]]. Qed.
Local Opaque fixed fixed_rows sharp_rows known Ydo all_loops YlDT.
Lemma fixed_rows_ok F:List.Forall(row_fine F)fixed_rows.
Proof. rewrite<-fixed_rows_eq;destruct(fixed_good F)as[_ G];exact G. Qed.
Definition op_rows(P:list(mlstring*N)):rows_fun:=let x:=fst fixed in least(known(Ydo P)sharp_rows)(known x fixed_rows).
Definition op_loops:=let x:=fst fixed in YlDT(all_loops trial_text x fixed_rows 40).
Section Hold.
Context {F:Type} (root:prog 64) (start:state 64 F).
Lemma op_rows_hold P:List.Forall(YbV root start)P ->holds root start(op_rows P).
Proof.
intro G;exact(least_holds root start _ _(Ylj root start P G) (fine_rows root start _(known_ok F _ _(proj1(fixed_good F)) (fixed_rows_ok F)))).
Qed.
Lemma op_loops_hold:YJ2 root start op_loops.
Proof.
exact(Ykbb root start _(YlDU F _(all_loops_ok F trial_text 40 _ _(trial_text_ok F) (proj1(fixed_good F)) (fixed_rows_ok F)))).
Qed.
End Hold.
End Qdbp.

Module Qdbq.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH Q3N Qw9 Qqt QHD QkJ Qzh QoW Qwf QcV QbS QxA QdLB QdZM.
Open Scope N_scope.
Local Opaque evaluate Yi source_work affine_prices.

 
Definition slot_cost:N:=1000.
Definition slot_spec:spec:=fun vs w kx kr=>match vs with[panSem.Val(Word _)]=>(forall k,k<=slot_cost ->kx k) /\forall v w' k,k<=slot_cost ->kr v w' k|_=>True end.
Section Items.
Variable F:Type.
Local Abbreviation spec_ok:=(@spec_ok F).
Lemma slot_lookup:FLOOKUP Yi(strlit "rlp_item_total_unchecked")=Some([(strlit "p",One)],(Yh guestFn_rlp_item_total_unchecked,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem slot_ok:spec_ok(strlit "rlp_item_total_unchecked")slot_spec.
Proof.
apply(body_ok F header_table 30 _ _ _ _ _(header_table_ok F)slot_lookup eq_refl);intros vs w kx kr Sh H.
destruct vs as[|[[p]|?|? ?] [|? ?]];try discriminate Sh;destruct H as(Hx&Hr).
unfold guestFn_rlp_item_total_unchecked;open_step;unfold header_table,read_table;visit;unfold after,read_cost,slot_cost in*;try solve[apply Hx;lia];try solve[apply Hr;lia].
all:tests;numbers;lia.
Qed.
Definition room_cost:N:=200.
Example YiCJ:match YaX(affine_prices 0) (strlit "alloc")with Some n=>n<=?room_cost|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Lemma alloc_lookup:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma room_ok:spec_ok(strlit "alloc") (Ygo room_cost).
Proof.
apply(Yy1 F _ _ _ _ _ alloc_lookup);pose proof YiCJ as Q;destruct(YaX(affine_prices 0) (strlit "alloc"))as[n|]eqn:E;[|discriminate Q].
apply N.leb_le in Q;intros s r t k M Run Nt W;exact(N.le_trans _ _ _(Y8S 0 _ _ _ _ _ alloc_lookup E s r t k M Run Nt W)Q).
Qed.
Definition list_table:specs:=[(strlit "rlp_list_count",count_spec);(strlit "rlp_read_length",short_read);(strlit "rlp_fail",fails 10);(strlit "alloc",Ygo room_cost);(strlit "rlp_item_total_unchecked",slot_spec)].
Lemma list_table_ok:@specs_ok F list_table.
Proof. repeat(apply specs_cons;[first[exact(count_ok F)|exact(read_ok F)|exact(fail_ok F)|exact room_ok|exact slot_ok]|]);apply specs_nil. Qed.
Definition item_cost:N:=1000+count_steps Yi7.
Lemma count_all(p len:word 64)k:k<=count_steps(Ypl(w2n p)0(w2n len)) ->k<=count_steps Yi7.
Proof. pose proof(YkRM(w2n p) (w2n len) (Ymu p) (N.lt_le_incl _ _(Ymu len)));unfold count_steps,count_rate;lia. Qed.
Ltac look:=repeat first[progress visit|progress unfold count_spec,slot_spec,Ygo,priced].
Theorem item_price:@Ycm F YI(Yh guestFn_rlp_item)item_cost.
Proof.
refine(Ytw F list_table 60 _[strlit "p";strlit "len"]_ list_table_ok _).
intros vs w L;destruct vs as[|a[|b[|? ?]]];try discriminate L;clear L.
destruct a as[[a]|?|? ?];[destruct b as[[b]|?|? ?]| |].
all:unfold guestFn_rlp_item;open_step;unfold list_table;look;unfold after,read_cost,item_cost in*;
try match goal with K:_<=count_steps _|- _=>apply count_all in K end;try solve[unfold count_steps,count_base in*;lia].
all:tests;numbers;lia.
Qed.
Lemma count_price:@Ycm F YI(Yh guestFn_rlp_list_count) (count_steps Yi7).
Proof.
refine(Ytw F(count_table)20 _[strlit "p";strlit "len"]_(count_table_ok F)_).
intros vs w L;destruct vs as[|a[|b[|? ?]]];try discriminate L;clear L.
destruct a as[[a]|?|? ?];[destruct b as[[b]|?|? ?];[apply(count_goes a b w);split;intros;eapply count_all;eassumption| |]| |].
all:unfold guestFn_rlp_list_count;look;unfold after,count_steps,count_base,count_rate,Yi7 in*;try lia.
all:match goal with|- goes _ _(While _ _) ?l _ ?a0 _ _ _ _=>apply(Yfk(fun l' _ a'=>l'=l/\a'=a0));[split;reflexivity|intros ? ? ? [-> ->]]end;
repeat match goal with x:panSem.v 64|- _=>destruct x as[[?]|?|? ?]end;reduce;look;unfold after in*;lia.
Qed.
Definition decode_table:=affine_prices 0|+ (strlit "rlp_item",item_cost).
Lemma decode_table_ok:@Yds F(YaX decode_table).
Proof.
apply set_price;[exact(Y8S 0)|intros ps p sh D].
assert(Q:FLOOKUP Yi(strlit "rlp_item")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_item,Comb[One;One;One;One])))by(vm_compute;reflexivity).
rewrite Q in D;injection D as _<- _;exact item_price.
Qed.
Definition decode_cost:N:=item_cost+100.
Example decode_checked:match YdJ(YaX decode_table) (Yh guestFn_rlp_decode_fully)with Some n=>n<=?decode_cost|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Theorem decode_price:@Ycm F YI(Yh guestFn_rlp_decode_fully)decode_cost.
Proof.
pose proof decode_checked as Q;destruct(YdJ _ _)as[n|]eqn:E;[|discriminate Q].
apply N.leb_le in Q;intros s r t k M Run Nt W;exact(N.le_trans _ _ _(Ye6 _ decode_table_ok _ _ E s r t k M Run Nt W)Q).
Qed.
End Items.
Eval vm_compute in(count_steps Yi7,item_cost,decode_cost).
End Qdbq.

Module Qdbr.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qc9 Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QvA QaP QYq QbS QhI QmH QkL QyJ QcV Qqt Qit QZ8 QXu Qpw QZ9 Qdl QbW QQ Qyf QmM Qgk Qfp QLC QJ Qaa Qcv Qcs QbN Qax QbK Qah QaS.
Import alist.
Import Qpb.

Import QAG Qtl.

Import QdUv QdUw.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG QjJ QjC Qis QyL QG1 QaE Qat Qqo QN QT QQ QJ Qaj Qei Qzl QsL Qob QIA QHq QGq Qb0 Qw8 Qmx QFi QHr Quc QhA QjQ QGA QsB QG0 Qod QmV Qbi Qbe QaL Qw9 QGl QG5 QHc QaX QnU QtR Qwc Qsj Qgq QcT QHw QcV QBB Qvv QHe Qcy Qof QGm Qba Qom Qi6 QGy Qam QjN Qn0 Qqf Qja Qav Qqs Qij QeM QeO Qlh Qo8 Qoq Qfm QJm QiJ QsD QLi Qa4 QsH QjS QeA Qc9 Qc7 Qaa.

Import QLp Qgk QNb QEA QMl QB5 QyV QJ Qaa QL5 QMr QJ0 QNz QNj QMR Qfm QkJ QFB QMZ QNn Qld QNX QL7 Qrp Qq1 QuZ QkL QaX QbS Qc2 QOp Qpb QtV QxZ Qfp QsZ.
Import words.
Import Qbc QzH QT Qaw Qay QN QQ Qdt Qak QaG QaK Qbf Qat QaE QhP QaZ QaH Qa6 Qqn QeV QEG QEL Qx0 Qc0 QhY Qbm QeX QmG Qc7 QaJ Qwj QcK QbL.

Import QsZ QU QaD Qb4 Qx4 Qa0 QDK Q2E QEK Q2M Q2l QFC QFH QBZ QCP Q3C Q3v Q1U QWu Q3D Q3E.



Import Qdbg QSn QST Qdbh Qc4 Qgk QhI QQp QmM Qfp Qdh QQW QWi QY5 Qyj QeM QeO QDj QdW7 QCH QEi QTW QdVh Qdbf QAG Qdbi Qyn Qhl Qk8 QY QwT Qj6 Qda Quj QCt QgA QjB Qcx QLS Qix QL0 QEX QHh Qm0 Qzj QcA QcZ QZ Qap QbY QaF QcO QaY QbB QbP Qcm Qqi Qd4 QkR QoM QMk Qpj QiP QwB QKE Qq9 Qji Qac QY2 QZu QyG QZj QZi QZv QZw QY3 Qbz QAY QL6 QmO Qa2 Qjv Qma Qad Qae.
Import Basic.
Import Qc2 Qau QjN Qam Qqs Qqf Qmx Qi6 Qja QuO QnM QhV Qo8 Qoq QGj QE1 QGZ QBx QCT QH1 QFx Qju Qxv Quc QcV QhA Qvv Q0a.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import QnY Qki Qne QJj QA9 Qi4 QlT Qdg QT QCC QBR Qkn QU QmC Qym QaJ Qep QiN Qbe Qx9 Qak Qaj QaO QH5 QCm QCp QaU Qpd QQ Qeg QUO QUZ QYZ QY0 QXj QYz QPC QUI QUP QPX QY1 QYK QWC QUQ Qw1 QJR QLB QiR Qab QjZ Qcu Qe4 QEz QjM Qi5 Qff Qln QTD QUY QUH Qm8 Qjj QPW QBK QTa QxV QVh QlB QOR.
Import Lia.
Import pan_commonProps.
Import List.
Import Ast HostMemory GasLimit.
Import Qnh.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG QIS QMQ Qe7 QeC QfA QkN Qb5 QuT QvQ QjC QeA Qkx QjS Qai QjJ Qer Qew QdK Qik QdD QwL Qis Qcy QBQ Qxl Qwo QuP Qil Qjk QJl QjT QCV QAi QwO Qru Qvr Qt4 Qk0 QUN QaM Qny QIc QlU Qaa QN QWB QPI QSS QTI QWt Q0p QWL QvD QWS QCN QEe Qaz QNW Qga Qgn QjQ QaL QbS Qat QaE Qqo QJ Qbm Qgw QaD Qb4 QaX Qc4 QnH Qcf QWV QWU Qa4 QDf QZt Qlh Qij QeM QeO Qfm QiJ QE6 QSZ QXc QJu QTw Qcz QxX Qr7 QUg QJt QAk Qcn Qde Qav QEm Qi8 Qh7 Qba QXY Qh9 QYk QUR QXk QZW QSw Qrp Qq1 Qao QSv QXa QdW Qbg QCY Qxf QdP QhT Qbq Qgk Qfp Qld QZk Q1u QDK QxZ QuZ QCa QB6 QCO.




Import QCa QB6 QCO Qyj QsZ QBZ QCP QUS QYA Q3Y Q2D Q2L QH0 Qik Qam Q1N QEK Qld Q6p QFC Q54 QFH QCH QEi QDj Q4f Q6q Q6C Q55 QXQ Q56 QNI QY4 QdVh QdWV Qdbf Qdbg Qdbk Q3e Qdbl Qdbm Qdbh Q4s Qdbj.

Import Qdbi Qdbn Qdbg Qdbj Q5b QF6 QxY QwV Qpw Qyc QxR QA6 Qzh.

Import Q6T.
Import Base.
Import QbW Qat QN QT QU QQ QbS QcV QhI QkL QK9 QNi Qpw Qyf QmM QxR Qyc QwV QtV QxY Qc2 QZ3 QmH QxB QAp QAP.
Import Lia List.

Import Qit Qp1 QhI QmH Qzh QnU QbS QbW QkJ Qul QtG QfG Qei Qa1 QK8 Qjm QPz QsO QxA QRf QAp QxB QAP QKP Q4t QF6 Qdbp QdUv QdUw Qdbe.

Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
 
Definition Yhoc(ps:list(varname*shape)):zenv:=List.map(fun p=>((fst p,None),Wd))ps.
Definition all_words(ps:list(varname*shape)):bool:=List.forallb(fun p=>match snd p with One=>true|_=>false end)ps.
Definition fully_new:N:=Eval vm_compute in Qdbq.decode_cost.
Definition YlKH:mlstring ->spec:=let m:=fst fixed in fun f=>(if YgZ f(strlit "rlp_decode_fully")then Some fully_new else YaX m f,None).
Definition put_spec f z(G:mlstring ->spec):mlstring ->spec:=fun g=>if YgZ g f then(None,Some z)else G g.
Definition walked G J B f:bool:=match FLOOKUP Yi f with Some(ps,(b,_))=>andb(all_words ps) (match zw G J B 100(Yhoc ps) (Some 0)b with Some _=>true|None=>false end)|None=>false end.
Definition zstep:N:=51200000000000.
Definition zbody:N:=51200000100000.
Definition zmpt:N:=51200000200000.
Definition znode:N:=51200000300000.
Definition G1:=put_spec(strlit "_decode_step")zstep YlKH.
Definition G2:=put_spec(strlit "_decode_witness_node_body")zbody G1.
Definition G3:=put_spec(strlit "_decode_witness_node_mpt")zmpt G2.
Definition YlKI c:key*fact:=((strlit "mode",None),K(n2w c)).
Definition YlKJ:list zenv:=List.app(List.map(fun c=>[((strlit "top",None),NZ);((strlit "go",None),NZ);YlKI c]) [0;1;2]) [[((strlit "result",None),NZ);YlKI 0]].
Eval vm_compute in(YaX(fst fixed) (strlit "rlp_decode_fully"),YaX(fst fixed) (strlit "scratch_release"),YaX(fst fixed) (strlit "mpt_fail"),YaX(fst fixed) (strlit "scratch_mark")).
Lemma YlKK:walked YlKH[]zstep(strlit "_decode_step")=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma YlKL:walked G1 YlKJ zbody(strlit "_decode_witness_node_body")=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma YlKM:walked G2[]zmpt(strlit "_decode_witness_node_mpt")=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma YlKN:walked G3[]znode(strlit "_decode_witness_node")=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque evaluate Yi source_work fixed zw.
Section Specs.
Context {F:Type}.
Implicit Types s t u:state 64 F.
Lemma YlKO ns:forall(vs:list(panSem.v 64)) (m:finite_map.fmap mlstring(panSem.v 64))x v,FLOOKUP(m|++ZIP(ns,vs))x=Some v ->List.In v vs \/FLOOKUP m x=Some v.
Proof.
induction ns as[|n ns IH];intros vs m x v Q;[destruct vs;right;exact Q|].
destruct vs as[|w vs];[right;exact Q|].
change(FLOOKUP((m|+ (n,w)) |++ZIP(ns,vs))x=Some v)in Q.
destruct(IH _ _ _ _ Q)as[I0|L];[left;right;exact I0|rewrite FLOOKUP_UPDATE in L;destruct(decide _);[injection L as ->;left;left;reflexivity|right;exact L]].
Qed.
Lemma YlKP ps(vs:list(panSem.v 64))s:locals s=FEMPTY|++ZIP(List.map fst ps,vs) ->List.Forall2(fun p v=>snd p=shape_of v)ps vs ->all_words ps=true ->holds(Yhoc ps)s.
Proof.
intros L Sh W k f v I0 E;unfold Yhoc in I0;apply List.in_map_iff in I0 as([x sh] & [= <- <-] &_).
cbn[kexp eval]in E;rewrite L in E.
destruct(YlKO _ _ _ _ _ E)as[Iv|Bad];[|rewrite FLOOKUP_EMPTY in Bad;discriminate Bad].
assert(One0:shape_of v=One).
{ clear -Sh W Iv;unfold all_words in W;induction Sh as[|p w ps vs P _ IH];[destruct Iv|].
cbn[List.forallb]in W;apply andb_true_iff in W as[W1 W2];destruct Iv as[->|Iv];[rewrite<-P;destruct(snd p);[reflexivity|discriminate W1..]|exact(IH W2 Iv)]. }
destruct v as[[w]| |];try discriminate One0;exists w;reflexivity.
Qed.
Lemma flat_ok f:@spec_ok F f(YlKH f).
Proof.
intros ps body rt D vs s r t k M _ _ E Nt W;split;[|intros z v Q;discriminate Q].
intros n Q;unfold YlKH in Q;cbn[fst]in Q;destruct(YeO f(strlit "rlp_decode_fully"))as[->|_].
- injection Q as<-.
assert(Dc:FLOOKUP Yi(strlit "rlp_decode_fully")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_decode_fully,Comb[One;One;One;One])))by(vm_compute;reflexivity).
rewrite Dc in D;injection D as _<- _;exact(Qdbq.decode_price F s r t k M E Nt W).
- exact(proj1(fixed_good F)f _ _ _ _ D Q s r t k M E Nt W).
Qed.
Lemma YlKQ G J B f:(forall g,@spec_ok F g(G g)) ->walked G J B f=true ->@spec_ok F f(None,Some B).
Proof.
intros Gs Q ps body rt D vs s r t k M L Sh E Nt W;split;[intros n X;discriminate X|].
intros z v[= <-] ->Z;unfold walked in Q;rewrite D in Q;apply andb_true_iff in Q as[Wo Q].
destruct(zw _ _ _ _ _ _ body)as[out|]eqn:Zw;[|discriminate Q].
destruct(zw_ok G J B Gs 100%nat body _ _ _ s _ t k Zw M(YlKP ps vs s L Sh Wo)E Nt W Z)as(x& [= <-] &Le);exact Le.
Qed.
Lemma put_ok f z G:(forall g,@spec_ok F g(G g)) ->@spec_ok F f(None,Some z) ->forall g,@spec_ok F g(put_spec f z G g).
Proof. intros Gs S0 g;unfold put_spec;destruct(YeO g f)as[->|_];[exact S0|exact(Gs g)]. Qed.
Lemma G1_ok:forall g,@spec_ok F g(G1 g).
Proof. exact(put_ok _ _ _ flat_ok(YlKQ _ _ _ _ flat_ok YlKK)). Qed.
Lemma G2_ok:forall g,@spec_ok F g(G2 g).
Proof. exact(put_ok _ _ _ G1_ok(YlKQ _ _ _ _ G1_ok YlKL)). Qed.
Lemma G3_ok:forall g,@spec_ok F g(G3 g).
Proof. exact(put_ok _ _ _ G2_ok(YlKQ _ _ _ _ G2_ok YlKM)). Qed.
Theorem YlKR:@spec_ok F(strlit "_decode_witness_node") (None,Some znode).
Proof. exact(YlKQ _ _ _ _ G3_ok YlKN). Qed.
End Specs.
End Qdbr.
